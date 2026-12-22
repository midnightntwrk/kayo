//! Iterative strictly-symbolic term simplifier with batched poll budget tracking,
//! lazy path-condition knowledge, pure builtin hook dispatch, and short-circuit tail-call loops.

use std::collections::BTreeMap;
use std::hash::{Hash, Hasher};
use std::ops::ControlFlow;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use kayo_hooks::{HookError, HookId, descriptor};
use kayo_telemetry::MonotonicClock;
use rustc_hash::{FxHashMap, FxHashSet, FxHasher};

use crate::external_hooks::{ExternalHookEval, ExternalHookRegistry, eval_external_hook};
use crate::native::definedness::{
    Apartness, DefinednessResult, check_term_definedness_with_table, check_terms_apart_with_table,
    contains_held_invalid_domain_value, infer_float_class,
};
use crate::native::hooks_eval::{
    HookEval, eval_pure_hook, eval_pure_hook_with_budget, hook_work_cost, strict_arguments_guard,
};
use crate::native::index::{CompiledRule, EXHAUSTED_PRIORITY, RuleId, RuleIndex, RulePriority};
use crate::native::matcher::{
    MatchOutcome, Substitution, apply_substitution, apply_substitution_predicate,
    conjoin_predicates, match_term_candidates_tracked,
};
use crate::native::predicate::{PatternState, Predicate, PredicateKind};
use crate::native::smt::{GuardDecision, ValidityDecider};
use crate::native::symbol::{SortId, Symbol, SymbolId, SymbolTable};
use crate::native::term::{Term, TermKind};
use crate::native::vm::VmExec;
use crate::request::{
    ConsultedBucket, CoverageConfig, ExecutionBudget, PollProfile, ReadingPolicy, RulePollProfile,
    StopReason, SymbolPollProfile, SymbolicError, TheoryKind,
};

/// Number of polls between observational wall-clock deadline checks.
pub const POLL_CHECK_STRIDE: u64 = 64;

const MAX_SIDE_CONDITION_DEPTH: u8 = 8;

/// Deterministic poll counter with batched wall-clock deadline checking.
///
/// Exact `max_polls` limits are checked on every poll via a single integer comparison, while
/// [`MonotonicClock::elapsed`] is queried at most once every [`POLL_CHECK_STRIDE`] polls (and never
/// when `wall_deadline` is `None`).
#[derive(Clone, Debug)]
pub struct PollTracker {
    polls: u64,
    max_polls: Option<u64>,
    allocated_bytes: u64,
    max_memory_bytes: Option<u64>,
    wall_deadline: Option<Duration>,
    started: Option<MonotonicClock>,
    next_deadline_check: u64,
    stop_reason: Option<StopReason>,
    stop_detail: Option<String>,
}

impl PollTracker {
    /// Creates a new poll tracker governed by `budget`.
    #[must_use]
    pub fn new(budget: ExecutionBudget) -> Self {
        let started = budget.wall_deadline.map(|_| MonotonicClock::now());
        Self {
            polls: 0,
            max_polls: budget.max_polls,
            allocated_bytes: 0,
            max_memory_bytes: budget.max_memory_bytes,
            wall_deadline: budget.wall_deadline,
            started,
            next_deadline_check: POLL_CHECK_STRIDE,
            stop_reason: None,
            stop_detail: None,
        }
    }

    /// Charges one matching or simplification poll, returning `Err(StopReason)` if a budget limit
    /// has been reached.
    ///
    /// # Errors
    /// Returns [`StopReason::PollLimit`] when `max_polls` is reached or
    /// [`StopReason::DeadlineExceeded`] when `wall_deadline` has elapsed.
    pub fn poll(&mut self) -> Result<(), StopReason> {
        self.charge_polls(1)
    }

    /// Charges `count` polls atomically, returning `Err(StopReason)` if charging `count` would
    /// exceed `max_polls` or if `wall_deadline` has elapsed.
    ///
    /// # Errors
    /// Returns [`StopReason::PollLimit`] when charging `count` exceeds `max_polls` or
    /// [`StopReason::DeadlineExceeded`] when `wall_deadline` has elapsed.
    pub fn charge_polls(&mut self, count: u64) -> Result<(), StopReason> {
        if count == 0 {
            return Ok(());
        }
        if let Some(limit) = self.max_polls
            && count > limit.saturating_sub(self.polls)
        {
            self.stop_reason = Some(StopReason::PollLimit);
            return Err(StopReason::PollLimit);
        }
        self.polls = self.polls.saturating_add(count);

        if self.polls >= self.next_deadline_check {
            self.next_deadline_check = self.polls.saturating_add(POLL_CHECK_STRIDE);
            if let (Some(deadline), Some(started)) = (self.wall_deadline, self.started)
                && started.elapsed() >= deadline
            {
                self.stop_reason = Some(StopReason::DeadlineExceeded);
                return Err(StopReason::DeadlineExceeded);
            }
        }
        Ok(())
    }

    /// Charges `bytes` of host heap allocation against `ExecutionBudget::max_memory_bytes`.
    ///
    /// # Errors
    /// Returns [`StopReason::MemoryLimit`] if charging `bytes` would exceed `max_memory_bytes`.
    pub fn charge_memory(&mut self, bytes: u64, context: &str) -> Result<(), StopReason> {
        if bytes == 0 {
            return Ok(());
        }
        let next = self.allocated_bytes.saturating_add(bytes);
        if let Some(limit) = self.max_memory_bytes
            && next > limit
        {
            self.stop_reason = Some(StopReason::MemoryLimit);
            self.stop_detail = Some(format!(
                "{context}: allocation of {bytes} bytes exceeds memory limit ({next} > {limit} bytes)"
            ));
            return Err(StopReason::MemoryLimit);
        }
        self.allocated_bytes = next;
        Ok(())
    }

    /// Returns the total number of polls charged so far.
    #[must_use]
    pub const fn polls(&self) -> u64 {
        self.polls
    }

    /// Returns the cumulative host heap bytes charged so far.
    #[must_use]
    pub const fn allocated_bytes(&self) -> u64 {
        self.allocated_bytes
    }

    /// Returns the remaining memory budget in bytes, or `None` when unbounded.
    #[must_use]
    pub const fn remaining_memory_bytes(&self) -> Option<u64> {
        match self.max_memory_bytes {
            Some(limit) => Some(limit.saturating_sub(self.allocated_bytes)),
            None => None,
        }
    }

    /// Returns the recorded budget stop reason, if any.
    #[must_use]
    pub const fn stop_reason(&self) -> Option<StopReason> {
        self.stop_reason
    }

    /// Returns the diagnostic detail attached to the recorded stop reason, if any.
    #[must_use]
    pub fn stop_detail(&self) -> Option<&str> {
        self.stop_detail.as_deref()
    }

    /// Records a terminal stop reason (for example [`StopReason::OpenReading`]).
    pub const fn record_stop_reason(&mut self, reason: StopReason) {
        self.stop_reason = Some(reason);
    }

    /// Records a terminal stop reason along with a human-readable diagnostic detail.
    pub fn record_stop_with_detail(&mut self, reason: StopReason, detail: String) {
        self.stop_reason = Some(reason);
        self.stop_detail = Some(detail);
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct SymbolProfileScope {
    sym_id: SymbolId,
    start_polls: u64,
    is_outermost: bool,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct RuleProfileScope {
    rule_id: RuleId,
    start_polls: u64,
    is_outermost: bool,
}

#[derive(Clone, Debug, Default)]
struct SymbolCounters {
    calls: u64,
    distinct_args: FxHashSet<u64>,
    inclusive_polls: u64,
    rule_polls: u64,
    hook_polls: u64,
    fired: u64,
}

#[derive(Clone, Debug, Default)]
struct RuleCounters {
    calls: u64,
    fired: u64,
    inclusive_polls: u64,
    exclusive_polls: u64,
}

#[derive(Clone, Debug, Default)]
struct PollProfiler {
    symbols: FxHashMap<SymbolId, SymbolCounters>,
    rules: FxHashMap<RuleId, RuleCounters>,
    overhead: BTreeMap<&'static str, u64>,
    active_sym_depth: FxHashMap<SymbolId, u32>,
    active_rule_depth: FxHashMap<RuleId, u32>,
}

fn hash_arg_tuple(args: &[Term]) -> u64 {
    let mut hasher = FxHasher::default();
    args.len().hash(&mut hasher);
    for arg in args {
        arg.cached_hash().hash(&mut hasher);
    }
    hasher.finish()
}

impl PollProfiler {
    fn enter_symbol(
        &mut self,
        sym_id: SymbolId,
        args: &[Term],
        current_polls: u64,
    ) -> SymbolProfileScope {
        let entry = self.symbols.entry(sym_id).or_default();
        entry.calls = entry.calls.saturating_add(1);
        entry.distinct_args.insert(hash_arg_tuple(args));
        let depth = self.active_sym_depth.entry(sym_id).or_insert(0);
        let is_outermost = *depth == 0;
        *depth = depth.saturating_add(1);
        SymbolProfileScope {
            sym_id,
            start_polls: current_polls,
            is_outermost,
        }
    }

    fn exit_symbol(&mut self, scope: SymbolProfileScope, current_polls: u64) {
        if let Some(depth) = self.active_sym_depth.get_mut(&scope.sym_id) {
            *depth = depth.saturating_sub(1);
        }
        if scope.is_outermost {
            let delta = current_polls.saturating_sub(scope.start_polls);
            let entry = self.symbols.entry(scope.sym_id).or_default();
            entry.inclusive_polls = entry.inclusive_polls.saturating_add(delta);
        }
    }

    fn enter_rule(&mut self, rule_id: RuleId, current_polls: u64) -> RuleProfileScope {
        let depth = self.active_rule_depth.entry(rule_id).or_insert(0);
        let is_outermost = *depth == 0;
        *depth = depth.saturating_add(1);
        RuleProfileScope {
            rule_id,
            start_polls: current_polls,
            is_outermost,
        }
    }

    fn exit_rule(&mut self, scope: RuleProfileScope, current_polls: u64) {
        if let Some(depth) = self.active_rule_depth.get_mut(&scope.rule_id) {
            *depth = depth.saturating_sub(1);
        }
        if scope.is_outermost {
            let delta = current_polls.saturating_sub(scope.start_polls);
            let entry = self.rules.entry(scope.rule_id).or_default();
            entry.inclusive_polls = entry.inclusive_polls.saturating_add(delta);
        }
    }

    fn record_hook_polls(&mut self, sym_id: SymbolId, polls: u64) {
        let entry = self.symbols.entry(sym_id).or_default();
        entry.hook_polls = entry.hook_polls.saturating_add(polls);
    }

    fn record_equation_try(&mut self, sym_id: SymbolId, rule_id: RuleId) {
        let sym = self.symbols.entry(sym_id).or_default();
        sym.rule_polls = sym.rule_polls.saturating_add(1);
        let rule = self.rules.entry(rule_id).or_default();
        rule.calls = rule.calls.saturating_add(1);
        rule.exclusive_polls = rule.exclusive_polls.saturating_add(1);
    }

    fn record_equation_fire(&mut self, sym_id: SymbolId, rule_id: RuleId) {
        let sym = self.symbols.entry(sym_id).or_default();
        sym.fired = sym.fired.saturating_add(1);
        let rule = self.rules.entry(rule_id).or_default();
        rule.fired = rule.fired.saturating_add(1);
    }

    fn record_rewrite_try(&mut self, rule_id: RuleId) {
        let bucket = self.overhead.entry("rewrite_try").or_insert(0);
        *bucket = bucket.saturating_add(1);
        let rule = self.rules.entry(rule_id).or_default();
        rule.calls = rule.calls.saturating_add(1);
        rule.exclusive_polls = rule.exclusive_polls.saturating_add(1);
    }

    fn record_rewrite_fire(&mut self, rule_id: RuleId) {
        let rule = self.rules.entry(rule_id).or_default();
        rule.fired = rule.fired.saturating_add(1);
    }

    fn record_overhead(&mut self, bucket_name: &'static str, count: u64) {
        let bucket = self.overhead.entry(bucket_name).or_insert(0);
        *bucket = bucket.saturating_add(count);
    }

    fn finish(self, total_polls: u64, table: &SymbolTable, rules: &[CompiledRule]) -> PollProfile {
        let mut symbols: Vec<SymbolPollProfile> = self
            .symbols
            .into_iter()
            .map(|(sym_id, c)| {
                let name = table
                    .symbol(sym_id)
                    .map_or_else(|| format!("SymbolId({})", sym_id.raw()), |s| s.name().to_owned());
                let exclusive_polls = c.rule_polls.saturating_add(c.hook_polls);
                let inclusive_polls = c.inclusive_polls.max(exclusive_polls);
                SymbolPollProfile {
                    symbol: name,
                    calls: c.calls,
                    distinct_args: u64::try_from(c.distinct_args.len()).unwrap_or(u64::MAX),
                    inclusive_polls,
                    exclusive_polls,
                    rule_polls: c.rule_polls,
                    hook_polls: c.hook_polls,
                    fired: c.fired,
                }
            })
            .collect();
        symbols.sort_by(|a, b| {
            b.exclusive_polls
                .cmp(&a.exclusive_polls)
                .then_with(|| b.inclusive_polls.cmp(&a.inclusive_polls))
                .then_with(|| a.symbol.cmp(&b.symbol))
        });

        let mut rule_entries: Vec<RulePollProfile> = self
            .rules
            .into_iter()
            .map(|(rule_id, c)| {
                let compiled = lookup_rule(rules, rule_id);
                let symbol = compiled
                    .and_then(|r| r.head_symbol)
                    .and_then(|sid| table.symbol(sid))
                    .map_or_else(|| "<wildcard>".to_owned(), |s| s.name().to_owned());
                let label = compiled.and_then(|r| r.label.as_deref().map(str::to_owned));
                let theory = compiled.map_or(TheoryKind::Function, |r| r.theory);
                let inclusive_polls = c.inclusive_polls.max(c.exclusive_polls);
                RulePollProfile {
                    rule_id: rule_id.raw(),
                    symbol,
                    label,
                    theory,
                    calls: c.calls,
                    fired: c.fired,
                    inclusive_polls,
                    exclusive_polls: c.exclusive_polls,
                }
            })
            .collect();
        rule_entries.sort_by(|a, b| {
            b.exclusive_polls
                .cmp(&a.exclusive_polls)
                .then_with(|| b.inclusive_polls.cmp(&a.inclusive_polls))
                .then_with(|| a.rule_id.cmp(&b.rule_id))
        });

        let overhead: BTreeMap<String, u64> = self
            .overhead
            .into_iter()
            .map(|(k, v)| (k.to_owned(), v))
            .collect();

        PollProfile {
            total_polls,
            symbols,
            rules: rule_entries,
            overhead,
        }
    }
}

/// Optional coverage, poll-profiling, and trace accumulator respecting [`CoverageConfig`] with
/// zero allocation when disabled.
#[derive(Clone, Debug)]
pub struct CoverageCollector {
    config: CoverageConfig,
    hit_rules: FxHashSet<u32>,
    consulted_buckets: FxHashSet<ConsultedBucket>,
    retained_states: Vec<PatternState>,
    profiler: Option<Box<PollProfiler>>,
}

impl CoverageCollector {
    /// Creates a new collector governed by `config`.
    #[must_use]
    pub fn new(config: CoverageConfig) -> Self {
        let profiler = if config.profile_polls {
            Some(Box::new(PollProfiler::default()))
        } else {
            None
        };
        Self {
            config,
            hit_rules: FxHashSet::default(),
            consulted_buckets: FxHashSet::default(),
            retained_states: Vec::new(),
            profiler,
        }
    }

    /// Returns the active [`CoverageConfig`].
    #[must_use]
    pub const fn config(&self) -> CoverageConfig {
        self.config
    }

    /// Returns `true` when per-symbol/per-rule poll profiling is active.
    #[must_use]
    pub const fn is_profiling(&self) -> bool {
        self.profiler.is_some()
    }

    /// Records a rule hit when `CoverageConfig::track_rule_hits` is enabled.
    pub fn record_hit(&mut self, rule_id: RuleId) {
        if self.config.track_rule_hits {
            self.hit_rules.insert(rule_id.raw());
        }
    }

    /// Records a consulted bucket when `CoverageConfig::track_consulted_buckets` is enabled.
    pub fn record_bucket(&mut self, bucket: ConsultedBucket) {
        if self.config.track_consulted_buckets {
            self.consulted_buckets.insert(bucket);
        }
    }

    /// Retains an intermediate state ONLY when `CoverageConfig::retain_trace` is `true`.
    pub fn record_state(&mut self, state: &PatternState) {
        if self.config.retain_trace {
            self.retained_states.push(state.clone());
        }
    }

    pub(crate) fn enter_symbol(
        &mut self,
        sym_id: SymbolId,
        args: &[Term],
        current_polls: u64,
    ) -> Option<SymbolProfileScope> {
        self.profiler
            .as_deref_mut()
            .map(|p| p.enter_symbol(sym_id, args, current_polls))
    }

    pub(crate) fn exit_symbol(&mut self, scope: Option<SymbolProfileScope>, current_polls: u64) {
        if let (Some(p), Some(s)) = (self.profiler.as_deref_mut(), scope) {
            p.exit_symbol(s, current_polls);
        }
    }

    pub(crate) fn enter_rule(
        &mut self,
        rule_id: RuleId,
        current_polls: u64,
    ) -> Option<RuleProfileScope> {
        self.profiler
            .as_deref_mut()
            .map(|p| p.enter_rule(rule_id, current_polls))
    }

    pub(crate) fn exit_rule(&mut self, scope: Option<RuleProfileScope>, current_polls: u64) {
        if let (Some(p), Some(s)) = (self.profiler.as_deref_mut(), scope) {
            p.exit_rule(s, current_polls);
        }
    }

    pub(crate) fn record_hook_polls(&mut self, sym_id: SymbolId, polls: u64) {
        if let Some(p) = self.profiler.as_deref_mut() {
            p.record_hook_polls(sym_id, polls);
        }
    }

    pub(crate) fn record_equation_try(&mut self, sym_id: SymbolId, rule_id: RuleId) {
        if let Some(p) = self.profiler.as_deref_mut() {
            p.record_equation_try(sym_id, rule_id);
        }
    }

    pub(crate) fn record_equation_fire(&mut self, sym_id: SymbolId, rule_id: RuleId) {
        if let Some(p) = self.profiler.as_deref_mut() {
            p.record_equation_fire(sym_id, rule_id);
        }
    }

    pub(crate) fn record_rewrite_try(&mut self, rule_id: RuleId) {
        if let Some(p) = self.profiler.as_deref_mut() {
            p.record_rewrite_try(rule_id);
        }
    }

    pub(crate) fn record_rewrite_fire(&mut self, rule_id: RuleId) {
        if let Some(p) = self.profiler.as_deref_mut() {
            p.record_rewrite_fire(rule_id);
        }
    }

    pub(crate) fn record_overhead(&mut self, bucket: &'static str, count: u64) {
        if let Some(p) = self.profiler.as_deref_mut() {
            p.record_overhead(bucket, count);
        }
    }

    /// Consumes this collector and returns deterministically sorted hits, buckets, and optional
    /// retained states.
    #[must_use]
    pub fn finish(self) -> (Vec<u32>, Vec<ConsultedBucket>, Vec<PatternState>) {
        let mut hits: Vec<u32> = self.hit_rules.into_iter().collect();
        hits.sort_unstable();
        let mut buckets: Vec<ConsultedBucket> = self.consulted_buckets.into_iter().collect();
        buckets.sort();
        (hits, buckets, self.retained_states)
    }

    /// Consumes this collector and materializes any collected [`PollProfile`] alongside hits,
    /// consulted buckets, and retained states.
    #[must_use]
    pub fn finish_with_profile(
        self,
        total_polls: u64,
        table: &SymbolTable,
        rules: &[CompiledRule],
    ) -> (Vec<u32>, Vec<ConsultedBucket>, Vec<PatternState>, Option<PollProfile>) {
        let mut hits: Vec<u32> = self.hit_rules.into_iter().collect();
        hits.sort_unstable();
        let mut buckets: Vec<ConsultedBucket> = self.consulted_buckets.into_iter().collect();
        buckets.sort();
        let profile = self
            .profiler
            .map(|p| p.finish(total_polls, table, rules));
        (hits, buckets, self.retained_states, profile)
    }
}

/// Decision produced by local symbolic path-condition knowledge checks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KnowledgeVerdict {
    /// Predicate is provably entailed under the active path condition.
    Entailed,
    /// Predicate is provably refuted under the active path condition.
    Refuted,
    /// Predicate cannot be decided locally without branching or SMT discharge.
    Unknown,
}

#[derive(Clone, Debug, Default)]
struct KnowledgeMap {
    known_true: FxHashSet<Predicate>,
    known_false: FxHashSet<Predicate>,
    equalities: Vec<(Term, Term)>,
    var_bindings: FxHashMap<u32, Term>,
    known_defined: FxHashSet<Term>,
}

impl KnowledgeMap {
    fn from_predicate(root: &Predicate) -> Self {
        let mut map = Self::default();
        let mut work = vec![root];
        while let Some(pred) = work.pop() {
            match pred.kind() {
                PredicateKind::True => {}
                PredicateKind::And(items) => {
                    for item in items.iter().rev() {
                        work.push(item);
                    }
                }
                PredicateKind::Not(inner) => {
                    map.known_true.insert(pred.clone());
                    map.known_false.insert(inner.clone());
                }
                PredicateKind::Equals(left, right) => {
                    map.known_true.insert(pred.clone());
                    map.equalities.push((left.clone(), right.clone()));
                    if let TermKind::Variable { id, .. } = left.kind() {
                        map.var_bindings.entry(*id).or_insert_with(|| right.clone());
                    } else if let TermKind::Variable { id, .. } = right.kind() {
                        map.var_bindings.entry(*id).or_insert_with(|| left.clone());
                    }
                }
                PredicateKind::Ceil(term) => {
                    map.known_true.insert(pred.clone());
                    map.known_defined.insert(term.clone());
                }
                PredicateKind::False
                | PredicateKind::NotTerm(_)
                | PredicateKind::NotExistsTerm(_)
                | PredicateKind::Meet(_)
                | PredicateKind::In(_, _)
                | PredicateKind::Or(_)
                | PredicateKind::Implies(_, _)
                | PredicateKind::Exists { .. } => {
                    map.known_true.insert(pred.clone());
                }
            }
        }
        map
    }

    fn resolve_term<'a>(&'a self, term: &'a Term) -> &'a Term {
        if let TermKind::Variable { id, .. } = term.kind()
            && let Some(bound) = self.var_bindings.get(id)
        {
            return bound;
        }
        term
    }

    fn check_atomic(&self, pred: &Predicate) -> KnowledgeVerdict {
        if self.known_true.contains(pred) {
            return KnowledgeVerdict::Entailed;
        }
        if self.known_false.contains(pred) {
            return KnowledgeVerdict::Refuted;
        }
        match pred.kind() {
            PredicateKind::True => KnowledgeVerdict::Entailed,
            PredicateKind::False => KnowledgeVerdict::Refuted,
            PredicateKind::Ceil(term) => {
                if term.is_ceil_free() || self.known_defined.contains(term) {
                    KnowledgeVerdict::Entailed
                } else if matches!(term.kind(), TermKind::Bottom { .. }) {
                    KnowledgeVerdict::Refuted
                } else {
                    KnowledgeVerdict::Unknown
                }
            }
            PredicateKind::Equals(left, right) => {
                let l = self.resolve_term(left);
                let r = self.resolve_term(right);
                if l.ptr_eq(r) || (l.cached_hash() == r.cached_hash() && l == r) {
                    return KnowledgeVerdict::Entailed;
                }
                if self
                    .equalities
                    .iter()
                    .any(|(a, b)| (a == l && b == r) || (a == r && b == l))
                {
                    return KnowledgeVerdict::Entailed;
                }
                if l.is_ground()
                    && r.is_ground()
                    && l.is_constructor_like()
                    && r.is_constructor_like()
                    && l != r
                {
                    return KnowledgeVerdict::Refuted;
                }
                KnowledgeVerdict::Unknown
            }
            PredicateKind::In(_, _)
            | PredicateKind::Not(_)
            | PredicateKind::NotTerm(_)
            | PredicateKind::NotExistsTerm(_)
            | PredicateKind::Meet(_)
            | PredicateKind::And(_)
            | PredicateKind::Or(_)
            | PredicateKind::Implies(_, _)
            | PredicateKind::Exists { .. } => KnowledgeVerdict::Unknown,
        }
    }
}

/// Lazily materialized symbolic path-condition knowledge.
///
/// Constructing [`LazyKnowledge`] performs zero heap map allocation when rules carry trivial
/// `requires` predicates (`Predicate::truth()`).
#[derive(Clone, Debug)]
pub struct LazyKnowledge {
    path_condition: Predicate,
    materialized: Option<KnowledgeMap>,
    epoch: u64,
    last_epoch: u64,
    conjoined: Vec<Predicate>,
    unknown_guard_events: u64,
}

/// Saved [`LazyKnowledge`] path condition that [`LazyKnowledge::restore`] rolls back to.
#[derive(Clone, Debug)]
#[must_use]
pub struct KnowledgeCheckpoint {
    path_condition: Predicate,
    epoch: u64,
    conjoined_len: usize,
}

impl LazyKnowledge {
    /// Wraps `path_condition` without allocating any lookup tables.
    #[must_use]
    pub const fn new(path_condition: Predicate) -> Self {
        Self {
            path_condition,
            materialized: None,
            epoch: 0,
            last_epoch: 0,
            conjoined: Vec::new(),
            unknown_guard_events: 0,
        }
    }

    /// Returns the epoch identifying the active path condition.
    ///
    /// Every [`Self::conjoin`] moves to an epoch never used before; [`Self::restore`] returns to
    /// the checkpointed epoch, whose path condition is restored with it.
    #[must_use]
    pub const fn epoch(&self) -> u64 {
        self.epoch
    }

    /// Captures the active path condition so that guards conjoined while evaluating a candidate
    /// that does not fire can be rolled back with [`Self::restore`].
    pub fn checkpoint(&self) -> KnowledgeCheckpoint {
        KnowledgeCheckpoint {
            path_condition: self.path_condition.clone(),
            epoch: self.epoch,
            conjoined_len: self.conjoined.len(),
        }
    }

    /// Rolls the path condition back to `checkpoint`, discarding every conjunct added since.
    pub fn restore(&mut self, checkpoint: &KnowledgeCheckpoint) {
        if self.epoch == checkpoint.epoch {
            return;
        }
        self.path_condition = checkpoint.path_condition.clone();
        self.conjoined.truncate(checkpoint.conjoined_len);
        self.materialized = None;
        self.epoch = checkpoint.epoch;
    }

    /// Returns the conjunction of every predicate conjoined since `checkpoint`.
    #[must_use]
    pub fn conjoined_since(&self, checkpoint: &KnowledgeCheckpoint) -> Predicate {
        if self.epoch == checkpoint.epoch {
            return Predicate::truth();
        }
        conjoin_predicates(
            self.conjoined
                .get(checkpoint.conjoined_len..)
                .unwrap_or_default()
                .to_vec(),
        )
    }

    /// Returns how many symbolic `Unknown` / blocked-guard events have been observed.
    #[must_use]
    pub const fn unknown_guard_events(&self) -> u64 {
        self.unknown_guard_events
    }

    /// Records that a symbolic guard or rule match returned `Unknown` (preventing unsound DAG
    /// memoization across blocked-guard boundaries).
    pub const fn record_unknown_guard(&mut self) {
        self.unknown_guard_events = self.unknown_guard_events.saturating_add(1);
    }

    /// Returns `true` when the internal knowledge map has been materialized.
    #[must_use]
    pub const fn is_materialized(&self) -> bool {
        self.materialized.is_some()
    }

    /// Borrows the underlying path-condition [`Predicate`].
    #[must_use]
    pub const fn path_condition(&self) -> &Predicate {
        &self.path_condition
    }

    /// Conjoins an additional post-condition or guard into the path condition.
    pub fn conjoin(&mut self, extra: Predicate) {
        if extra.is_true() {
            return;
        }
        self.conjoined.push(extra.clone());
        if self.path_condition.is_true() {
            self.path_condition = extra;
        } else if extra.is_false() {
            self.path_condition = Predicate::falsity();
        } else {
            self.path_condition = conjoin_predicates(vec![self.path_condition.clone(), extra]);
        }
        self.materialized = None;
        self.last_epoch = self.last_epoch.saturating_add(1);
        self.epoch = self.last_epoch;
    }

    /// Evaluates `predicate` against syntactic facts and lazily materialized path knowledge.
    #[must_use]
    pub fn check_predicate(&mut self, predicate: &Predicate) -> KnowledgeVerdict {
        if let Some(fast) = quick_check_predicate(predicate) {
            return fast;
        }
        if self.path_condition.is_true() {
            return eval_predicate_iterative(predicate, &|pred| {
                quick_check_predicate(pred).unwrap_or(KnowledgeVerdict::Unknown)
            });
        }
        let map = self
            .materialized
            .get_or_insert_with(|| KnowledgeMap::from_predicate(&self.path_condition));
        eval_predicate_iterative(predicate, &|pred| {
            quick_check_predicate(pred).unwrap_or_else(|| map.check_atomic(pred))
        })
    }
}

fn quick_check_predicate(predicate: &Predicate) -> Option<KnowledgeVerdict> {
    match predicate.kind() {
        PredicateKind::True => Some(KnowledgeVerdict::Entailed),
        PredicateKind::False => Some(KnowledgeVerdict::Refuted),
        PredicateKind::Ceil(term) => {
            if term.is_ceil_free() {
                Some(KnowledgeVerdict::Entailed)
            } else if matches!(term.kind(), TermKind::Bottom { .. }) {
                Some(KnowledgeVerdict::Refuted)
            } else {
                None
            }
        }
        PredicateKind::Equals(left, right) => {
            if left.ptr_eq(right) || (left.cached_hash() == right.cached_hash() && left == right) {
                Some(KnowledgeVerdict::Entailed)
            } else if left.is_ground()
                && right.is_ground()
                && left.is_constructor_like()
                && right.is_constructor_like()
            {
                Some(KnowledgeVerdict::Refuted)
            } else {
                None
            }
        }
        PredicateKind::In(_, _)
        | PredicateKind::Not(_)
        | PredicateKind::NotTerm(_)
        | PredicateKind::NotExistsTerm(_)
        | PredicateKind::Meet(_)
        | PredicateKind::And(_)
        | PredicateKind::Or(_)
        | PredicateKind::Implies(_, _)
        | PredicateKind::Exists { .. } => None,
    }
}

enum EvalPredFrame<'a> {
    Not,
    And {
        items: &'a [Predicate],
        next_idx: usize,
        any_unknown: bool,
    },
    Or {
        items: &'a [Predicate],
        next_idx: usize,
        any_unknown: bool,
    },
    Implies {
        right: &'a Predicate,
        checked_left: bool,
        left_verdict: KnowledgeVerdict,
    },
}

enum EvalPredStep<'a> {
    Next(&'a Predicate),
    Complete(KnowledgeVerdict),
}

fn advance_eval_pred_frame<'a>(
    frame: &mut EvalPredFrame<'a>,
    verdict: KnowledgeVerdict,
) -> EvalPredStep<'a> {
    match frame {
        EvalPredFrame::Not => EvalPredStep::Complete(match verdict {
            KnowledgeVerdict::Entailed => KnowledgeVerdict::Refuted,
            KnowledgeVerdict::Refuted => KnowledgeVerdict::Entailed,
            KnowledgeVerdict::Unknown => KnowledgeVerdict::Unknown,
        }),
        EvalPredFrame::And {
            items,
            next_idx,
            any_unknown,
        } => {
            let slice: &'a [Predicate] = items;
            if verdict == KnowledgeVerdict::Refuted {
                return EvalPredStep::Complete(KnowledgeVerdict::Refuted);
            }
            if verdict == KnowledgeVerdict::Unknown {
                *any_unknown = true;
            }
            if *next_idx < slice.len() {
                let next = &slice[*next_idx];
                *next_idx += 1;
                EvalPredStep::Next(next)
            } else if *any_unknown {
                EvalPredStep::Complete(KnowledgeVerdict::Unknown)
            } else {
                EvalPredStep::Complete(KnowledgeVerdict::Entailed)
            }
        }
        EvalPredFrame::Or {
            items,
            next_idx,
            any_unknown,
        } => {
            let slice: &'a [Predicate] = items;
            if verdict == KnowledgeVerdict::Entailed {
                return EvalPredStep::Complete(KnowledgeVerdict::Entailed);
            }
            if verdict == KnowledgeVerdict::Unknown {
                *any_unknown = true;
            }
            if *next_idx < slice.len() {
                let next = &slice[*next_idx];
                *next_idx += 1;
                EvalPredStep::Next(next)
            } else if *any_unknown {
                EvalPredStep::Complete(KnowledgeVerdict::Unknown)
            } else {
                EvalPredStep::Complete(KnowledgeVerdict::Refuted)
            }
        }
        EvalPredFrame::Implies {
            right,
            checked_left,
            left_verdict,
        } => {
            let right_ref: &'a Predicate = right;
            if !*checked_left {
                if verdict == KnowledgeVerdict::Refuted {
                    return EvalPredStep::Complete(KnowledgeVerdict::Entailed);
                }
                *checked_left = true;
                *left_verdict = verdict;
                return EvalPredStep::Next(right_ref);
            }
            if verdict == KnowledgeVerdict::Entailed {
                EvalPredStep::Complete(KnowledgeVerdict::Entailed)
            } else if *left_verdict == KnowledgeVerdict::Entailed
                && verdict == KnowledgeVerdict::Refuted
            {
                EvalPredStep::Complete(KnowledgeVerdict::Refuted)
            } else {
                EvalPredStep::Complete(KnowledgeVerdict::Unknown)
            }
        }
    }
}

fn eval_predicate_iterative(
    root: &Predicate,
    check_leaf: &dyn Fn(&Predicate) -> KnowledgeVerdict,
) -> KnowledgeVerdict {
    let mut stack: Vec<EvalPredFrame<'_>> = Vec::new();
    let mut current = root;

    loop {
        let mut verdict = 'descend: loop {
            match current.kind() {
                PredicateKind::Not(inner) => {
                    let direct = check_leaf(current);
                    if direct != KnowledgeVerdict::Unknown {
                        break 'descend direct;
                    }
                    stack.push(EvalPredFrame::Not);
                    current = inner;
                }
                PredicateKind::And(items) => {
                    if items.is_empty() {
                        break 'descend KnowledgeVerdict::Entailed;
                    }
                    stack.push(EvalPredFrame::And {
                        items,
                        next_idx: 1,
                        any_unknown: false,
                    });
                    current = &items[0];
                }
                PredicateKind::Or(items) => {
                    if items.is_empty() {
                        break 'descend KnowledgeVerdict::Refuted;
                    }
                    stack.push(EvalPredFrame::Or {
                        items,
                        next_idx: 1,
                        any_unknown: false,
                    });
                    current = &items[0];
                }
                PredicateKind::Implies(left, right) => {
                    stack.push(EvalPredFrame::Implies {
                        right,
                        checked_left: false,
                        left_verdict: KnowledgeVerdict::Unknown,
                    });
                    current = left;
                }
                PredicateKind::True
                | PredicateKind::False
                | PredicateKind::Equals(_, _)
                | PredicateKind::Ceil(_)
                | PredicateKind::In(_, _)
                | PredicateKind::NotTerm(_)
                | PredicateKind::NotExistsTerm(_)
                | PredicateKind::Meet(_)
                | PredicateKind::Exists { .. } => break 'descend check_leaf(current),
            }
        };

        loop {
            let Some(frame) = stack.last_mut() else {
                return verdict;
            };
            match advance_eval_pred_frame(frame, verdict) {
                EvalPredStep::Next(next) => {
                    current = next;
                    break;
                }
                EvalPredStep::Complete(done) => {
                    stack.pop();
                    verdict = done;
                }
            }
        }
    }
}

/// Control-flow halt during simplification: either a deterministic/observational [`StopReason`]
/// (budget, deadline, open reading) or a fatal [`SymbolicError`] (for example an external hook
/// failure).
#[derive(Debug)]
pub enum SimplifyHalt {
    /// Simplification stopped cleanly due to budget, deadline, or reading policy.
    Stop(StopReason),
    /// Simplification aborted with a fatal symbolic or external-hook error.
    Error(Box<SymbolicError>),
}

impl From<StopReason> for SimplifyHalt {
    fn from(reason: StopReason) -> Self {
        Self::Stop(reason)
    }
}

/// Outcome returned by [`Simplifier::simplify_term`] or [`Simplifier::simplify_state`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SimplifyOutcome {
    /// Simplified symbolic configuration state.
    pub state: PatternState,
    /// Why simplification terminated.
    pub stop_reason: StopReason,
    /// Optional diagnostic detail for non-`Finished` stop reasons.
    pub stop_detail: Option<String>,
    /// Total number of simplification and matching polls consumed.
    pub polls: u64,
    /// Deterministically sorted rule identifiers hit when `CoverageConfig::track_rule_hits` was set.
    pub hit_rules: Vec<u32>,
    /// Deterministically sorted consulted buckets when `CoverageConfig::track_consulted_buckets`
    /// was set.
    pub consulted_buckets: Vec<ConsultedBucket>,
    /// Optional per-symbol and per-rule poll profile when `CoverageConfig::profile_polls` was set.
    pub poll_profile: Option<PollProfile>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct DagMemoKey {
    node_addr: usize,
    knowledge_epoch: u64,
    side_depth: u8,
    policy: ReadingPolicy,
}

#[derive(Clone, Debug)]
struct DagMemoEntry {
    _keepalive: Term,
    result: Term,
    poll_delta: u64,
    memory_delta: u64,
}

fn is_dag_memo_leaf(term: &Term) -> bool {
    matches!(
        term.kind(),
        TermKind::Variable { .. }
            | TermKind::Bool(_)
            | TermKind::Int(_)
            | TermKind::String(_)
            | TermKind::Bytes(_)
            | TermKind::DomainValue { .. }
            | TermKind::Bottom { .. }
    )
}

enum SimplifyFrame {
    DagMemoCommit {
        key: DagMemoKey,
        keepalive: Term,
        start_polls: u64,
        start_bytes: u64,
        start_unknown: u64,
    },
    Application {
        original: Term,
        symbol: Symbol,
        args: Box<[Term]>,
        next_idx: usize,
        simplified: Vec<Term>,
        changed: bool,
    },
    ShortCircuitIte {
        original: Term,
        symbol: Symbol,
        then_branch: Term,
        else_branch: Term,
    },
    ShortCircuitBool {
        original: Term,
        symbol: Symbol,
        rhs: Term,
        short_on: bool,
    },
    BuiltinList {
        original: Term,
        sort: SortId,
        items: Box<[Term]>,
        next_idx: usize,
        simplified: Vec<Term>,
        changed: bool,
    },
    BuiltinSet {
        original: Term,
        sort: SortId,
        elements: Box<[Term]>,
        next_idx: usize,
        simplified: Vec<Term>,
        changed: bool,
    },
    BuiltinMap {
        original: Term,
        sort: SortId,
        entries: Box<[(Term, Term)]>,
        next_idx: usize,
        pending_key: Option<Term>,
        simplified: Vec<(Term, Term)>,
        changed: bool,
    },
    Injection {
        original: Term,
        from: SortId,
        to: SortId,
    },
    ProfileExit {
        sym_scope: Option<SymbolProfileScope>,
        rule_scope: Option<RuleProfileScope>,
    },
}

enum HeadReduction {
    Reduced {
        term: Term,
        sym_scope: Option<SymbolProfileScope>,
        rule_scope: Option<RuleProfileScope>,
    },
    Irreducible(Term),
}

enum TheoryApplyOutcome {
    Fired {
        term: Term,
        rule_scope: Option<RuleProfileScope>,
    },
    BlockedByUnknown,
    NoMatch,
}

fn collect_predicate_conjuncts_flat(pred: &Predicate, out: &mut Vec<Predicate>) {
    let mut stack = vec![pred];
    while let Some(cur) = stack.pop() {
        if let PredicateKind::And(items) = cur.kind() {
            for item in items.iter().rev() {
                stack.push(item);
            }
        } else if !cur.is_true() {
            out.push(cur.clone());
        }
    }
}

enum DescendAction {
    PushAndDescend { frame: SimplifyFrame, child: Term },
    TailCall(Term),
    Finished(Term),
}

enum PopAction {
    NextChild(Term),
    TailCall(Term),
    ReduceApplication { rebuilt: Term, symbol: Symbol },
    Completed(Term),
}

/// Shared mutable simplification context passed across iterative child simplification and
/// side-condition checks.
pub struct SimplifyContext<'a> {
    /// Lazily materialized symbolic path-condition knowledge.
    pub knowledge: &'a mut LazyKnowledge,
    /// Proof-safe reading policy.
    pub policy: ReadingPolicy,
    /// Deterministic poll tracker.
    pub polls: &'a mut PollTracker,
    /// Optional coverage collector.
    pub coverage: &'a mut CoverageCollector,
    /// Current nesting depth for evaluating rule `requires` guards.
    pub side_depth: u8,
}

/// Strictly-symbolic iterative term simplifier over a compiled [`RuleIndex`].
#[derive(Clone, Copy, Debug)]
pub struct Simplifier<'a> {
    symbol_table: &'a SymbolTable,
    rules: &'a [CompiledRule],
    equation_index: &'a RuleIndex,
    smt: Option<&'a Mutex<ValidityDecider>>,
    external_hooks: Option<&'a ExternalHookRegistry>,
    incomplete_heads: Option<&'a FxHashMap<Arc<str>, RulePriority>>,
}

impl<'a> Simplifier<'a> {
    /// Creates a simplifier borrowing `symbol_table`, `rules`, and `equation_index`.
    #[must_use]
    pub const fn new(
        symbol_table: &'a SymbolTable,
        rules: &'a [CompiledRule],
        equation_index: &'a RuleIndex,
    ) -> Self {
        Self {
            symbol_table,
            rules,
            equation_index,
            smt: None,
            external_hooks: None,
            incomplete_heads: None,
        }
    }

    /// Attaches the heads whose dropped equations make dispatch past the recorded priority
    /// undecidable; such dispatch halts with [`StopReason::Incomplete`].
    #[must_use]
    pub fn with_incomplete_heads(
        mut self,
        incomplete_heads: &'a FxHashMap<Arc<str>, RulePriority>,
    ) -> Self {
        self.incomplete_heads = (!incomplete_heads.is_empty()).then_some(incomplete_heads);
        self
    }

    fn incomplete_head_cutoff(&self, theory: TheoryKind, symbol: &Symbol) -> Option<RulePriority> {
        if !matches!(theory, TheoryKind::Function | TheoryKind::Anywhere) {
            return None;
        }
        self.incomplete_heads?.get(symbol.name()).copied()
    }

    /// Attaches an optional scoped SMT [`ValidityDecider`] for discharging symbolic guards.
    #[must_use]
    pub const fn with_smt(mut self, smt: Option<&'a Mutex<ValidityDecider>>) -> Self {
        self.smt = smt;
        self
    }

    /// Attaches an optional [`ExternalHookRegistry`] for custom Rust and guest hook dispatch.
    #[must_use]
    pub const fn with_external_hooks(
        mut self,
        external_hooks: Option<&'a ExternalHookRegistry>,
    ) -> Self {
        self.external_hooks = external_hooks;
        self
    }

    /// Simplifies a standalone [`Term`] under a proof-safe [`ReadingPolicy`].
    ///
    /// # Errors
    /// Returns [`SymbolicError::InvalidRequest`] if `policy` permits implementation-chosen
    /// readings.
    pub fn simplify_term(
        &self,
        term: &Term,
        policy: ReadingPolicy,
        budget: ExecutionBudget,
        coverage: CoverageConfig,
    ) -> Result<SimplifyOutcome, SymbolicError> {
        let state = PatternState::from_term(term.clone());
        self.simplify_state(&state, policy, budget, coverage)
    }

    /// Simplifies a symbolic [`PatternState`] under a proof-safe [`ReadingPolicy`].
    ///
    /// # Errors
    /// Returns [`SymbolicError::InvalidRequest`] if `policy` permits implementation-chosen
    /// readings.
    pub fn simplify_state(
        &self,
        state: &PatternState,
        policy: ReadingPolicy,
        budget: ExecutionBudget,
        coverage: CoverageConfig,
    ) -> Result<SimplifyOutcome, SymbolicError> {
        policy.require_proof_safe()?;
        let mut polls = PollTracker::new(budget);
        let mut collector = CoverageCollector::new(coverage);
        let mut knowledge = LazyKnowledge::new(state.predicate.clone());

        let mut ctx = SimplifyContext {
            knowledge: &mut knowledge,
            policy,
            polls: &mut polls,
            coverage: &mut collector,
            side_depth: 0,
        };
        let (simplified_term, simplified_pred, stop_reason) =
            match self.simplify_plain_children(&state.term, &mut ctx) {
                Ok(term) => {
                    let raw_pred = ctx.knowledge.path_condition().clone();
                    match self.simplify_path_condition(&raw_pred, &mut ctx) {
                        Ok(pred) => (term, pred, StopReason::Finished),
                        Err(SimplifyHalt::Stop(reason)) => (term, raw_pred, reason),
                        Err(SimplifyHalt::Error(err)) => return Err(*err),
                    }
                }
                Err(SimplifyHalt::Stop(reason)) => {
                    (state.term.clone(), ctx.knowledge.path_condition().clone(), reason)
                }
                Err(SimplifyHalt::Error(err)) => return Err(*err),
            };

        let (hit_rules, consulted_buckets, _, poll_profile) =
            collector.finish_with_profile(polls.polls(), self.symbol_table, self.rules);
        Ok(SimplifyOutcome {
            state: PatternState::new(
                simplified_term,
                simplified_pred,
                state.substitution.clone(),
            ),
            stop_reason,
            stop_detail: polls.stop_detail().map(str::to_owned),
            polls: polls.polls(),
            hit_rules,
            consulted_buckets,
            poll_profile,
        })
    }

    fn unwind_profile_frames(stack: &mut Vec<SimplifyFrame>, ctx: &mut SimplifyContext<'_>) {
        if !ctx.coverage.is_profiling() {
            return;
        }
        let now = ctx.polls.polls();
        while let Some(frame) = stack.pop() {
            if let SimplifyFrame::ProfileExit {
                sym_scope,
                rule_scope,
            } = frame
            {
                ctx.coverage.exit_rule(rule_scope, now);
                ctx.coverage.exit_symbol(sym_scope, now);
            }
        }
    }

    /// Iterative child simplification with short-circuit tail-call equation evaluation and
    /// per-pass DAG memoization over shared `Arc<TermData>` nodes.
    ///
    /// # Errors
    /// Returns [`SimplifyHalt`] if the poll budget, memory budget, wall deadline, strict
    /// open-reading policy, host refusal, or an external hook failure halts simplification.
    #[expect(
        clippy::too_many_lines,
        reason = "iterative simplifier main loop with DAG memoization, profile frames, and head reduction"
    )]
    pub fn simplify_plain_children(
        &self,
        root: &Term,
        ctx: &mut SimplifyContext<'_>,
    ) -> Result<Term, SimplifyHalt> {
        let mut stack: Vec<SimplifyFrame> = Vec::new();
        let mut dag_memo: FxHashMap<DagMemoKey, DagMemoEntry> = FxHashMap::default();
        let mut current = root.clone();

        'eval: loop {
            let mut finished = if !ctx.coverage.is_profiling()
                && !is_dag_memo_leaf(&current)
                && current.strong_count() >= 3
            {
                let key = DagMemoKey {
                    node_addr: current.ptr_addr(),
                    knowledge_epoch: ctx.knowledge.epoch(),
                    side_depth: ctx.side_depth,
                    policy: ctx.policy,
                };
                if let Some(entry) = dag_memo.get(&key) {
                    if let Err(reason) = ctx.polls.charge_polls(entry.poll_delta) {
                        Self::unwind_profile_frames(&mut stack, ctx);
                        return Err(SimplifyHalt::Stop(reason));
                    }
                    if let Err(reason) = ctx
                        .polls
                        .charge_memory(entry.memory_delta, "dag-memo-replay")
                    {
                        Self::unwind_profile_frames(&mut stack, ctx);
                        return Err(SimplifyHalt::Stop(reason));
                    }
                    entry.result.clone()
                } else {
                    stack.push(SimplifyFrame::DagMemoCommit {
                        key,
                        keepalive: current.clone(),
                        start_polls: ctx.polls.polls(),
                        start_bytes: ctx.polls.allocated_bytes(),
                        start_unknown: ctx.knowledge.unknown_guard_events(),
                    });
                    let descend = match self.descend_or_reduce(current, ctx) {
                        Ok(action) => action,
                        Err(halt) => {
                            Self::unwind_profile_frames(&mut stack, ctx);
                            return Err(halt);
                        }
                    };
                    match descend {
                        DescendAction::PushAndDescend { frame, child } => {
                            stack.push(frame);
                            current = child;
                            continue 'eval;
                        }
                        DescendAction::TailCall(next_term) => {
                            current = next_term;
                            continue 'eval;
                        }
                        DescendAction::Finished(normal) => normal,
                    }
                }
            } else {
                let descend = match self.descend_or_reduce(current, ctx) {
                    Ok(action) => action,
                    Err(halt) => {
                        Self::unwind_profile_frames(&mut stack, ctx);
                        return Err(halt);
                    }
                };
                match descend {
                    DescendAction::PushAndDescend { frame, child } => {
                        stack.push(frame);
                        current = child;
                        continue 'eval;
                    }
                    DescendAction::TailCall(next_term) => {
                        current = next_term;
                        continue 'eval;
                    }
                    DescendAction::Finished(normal) => normal,
                }
            };

            loop {
                let Some(frame) = stack.last_mut() else {
                    return Ok(finished);
                };
                if matches!(frame, SimplifyFrame::DagMemoCommit { .. }) {
                    let Some(SimplifyFrame::DagMemoCommit {
                        key,
                        keepalive,
                        start_polls,
                        start_bytes,
                        start_unknown,
                    }) = stack.pop()
                    else {
                        unreachable!("checked DagMemoCommit above");
                    };
                    if ctx.knowledge.epoch() == key.knowledge_epoch
                        && ctx.knowledge.unknown_guard_events() == start_unknown
                    {
                        dag_memo.insert(
                            key,
                            DagMemoEntry {
                                _keepalive: keepalive,
                                result: finished.clone(),
                                poll_delta: ctx.polls.polls().saturating_sub(start_polls),
                                memory_delta: ctx
                                    .polls
                                    .allocated_bytes()
                                    .saturating_sub(start_bytes),
                            },
                        );
                    }
                    continue;
                }
                if let SimplifyFrame::ProfileExit {
                    sym_scope,
                    rule_scope,
                } = frame
                {
                    let sym_s = *sym_scope;
                    let rule_s = *rule_scope;
                    stack.pop();
                    let now = ctx.polls.polls();
                    ctx.coverage.exit_rule(rule_s, now);
                    ctx.coverage.exit_symbol(sym_s, now);
                    continue;
                }
                let pop_action = match self.advance_simplify_frame(frame, finished, ctx) {
                    Ok(action) => action,
                    Err(halt) => {
                        Self::unwind_profile_frames(&mut stack, ctx);
                        return Err(halt);
                    }
                };
                match pop_action {
                    PopAction::NextChild(next_child) => {
                        current = next_child;
                        continue 'eval;
                    }
                    PopAction::TailCall(next_term) => {
                        stack.pop();
                        current = next_term;
                        continue 'eval;
                    }
                    PopAction::ReduceApplication { rebuilt, symbol } => {
                        stack.pop();
                        let reduction = if let TermKind::Application { args, .. } = rebuilt.kind() {
                            match self.reduce_application_head(&rebuilt, &symbol, args, ctx) {
                                Ok(r) => r,
                                Err(halt) => {
                                    Self::unwind_profile_frames(&mut stack, ctx);
                                    return Err(halt);
                                }
                            }
                        } else {
                            HeadReduction::Irreducible(rebuilt)
                        };
                        match reduction {
                            HeadReduction::Reduced {
                                term: next_term,
                                sym_scope,
                                rule_scope,
                            } => {
                                if sym_scope.is_some() || rule_scope.is_some() {
                                    stack.push(SimplifyFrame::ProfileExit {
                                        sym_scope,
                                        rule_scope,
                                    });
                                }
                                current = next_term;
                                continue 'eval;
                            }
                            HeadReduction::Irreducible(normal_form) => {
                                finished = normal_form;
                            }
                        }
                    }
                    PopAction::Completed(rebuilt) => {
                        stack.pop();
                        finished = rebuilt;
                    }
                }
            }
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "iterative bottom-up simplifier descent with short-circuit frames"
    )]
    fn descend_or_reduce(
        &self,
        current: Term,
        ctx: &mut SimplifyContext<'_>,
    ) -> Result<DescendAction, SimplifyHalt> {
        match current.kind() {
            TermKind::Variable { .. }
            | TermKind::Bool(_)
            | TermKind::Int(_)
            | TermKind::String(_)
            | TermKind::Bytes(_)
            | TermKind::DomainValue { .. }
            | TermKind::Bottom { .. } => Ok(DescendAction::Finished(current)),
            TermKind::Application { symbol, args } => {
                if current.is_evaluated() && !self.has_simplification_bucket(symbol, args) {
                    for theory in [TheoryKind::Anywhere, TheoryKind::Simplification] {
                        ctx.coverage.record_bucket(exhausted_head_bucket(theory, symbol));
                    }
                    return Ok(DescendAction::Finished(current));
                }
                if let Some(hook_id) = symbol.hook()
                    && let Some(desc) = descriptor(hook_id)
                {
                    match (desc.canonical_name, args.as_ref()) {
                        ("KEQUAL.ite", [cond, then_b, else_b]) => {
                            match cond.kind() {
                                TermKind::Bool(true) => {
                                    ctx.polls.poll()?;
                                    ctx.coverage.record_overhead("shortcircuit_or_exthook", 1);
                                    if is_directly_bottom(else_b, self.symbol_table, 0) {
                                        return Ok(DescendAction::Finished(Term::bottom(
                                            symbol.result_sort(),
                                        )));
                                    }
                                    if else_b.is_ceil_free()
                                        && !contains_held_invalid_domain_value(
                                            else_b,
                                            self.symbol_table,
                                        )
                                    {
                                        return Ok(DescendAction::TailCall(then_b.clone()));
                                    }
                                }
                                TermKind::Bool(false) => {
                                    ctx.polls.poll()?;
                                    ctx.coverage.record_overhead("shortcircuit_or_exthook", 1);
                                    if is_directly_bottom(then_b, self.symbol_table, 0) {
                                        return Ok(DescendAction::Finished(Term::bottom(
                                            symbol.result_sort(),
                                        )));
                                    }
                                    if then_b.is_ceil_free()
                                        && !contains_held_invalid_domain_value(
                                            then_b,
                                            self.symbol_table,
                                        )
                                    {
                                        return Ok(DescendAction::TailCall(else_b.clone()));
                                    }
                                }
                                TermKind::Bottom { .. } => {
                                    return Ok(DescendAction::Finished(Term::bottom(
                                        symbol.result_sort(),
                                    )));
                                }
                                _ if self.term_needs_simplification(cond) => {
                                    let frame = SimplifyFrame::ShortCircuitIte {
                                        symbol: symbol.clone(),
                                        then_branch: then_b.clone(),
                                        else_branch: else_b.clone(),
                                        original: current.clone(),
                                    };
                                    return Ok(DescendAction::PushAndDescend {
                                        frame,
                                        child: cond.clone(),
                                    });
                                }
                                _ => {}
                            }
                        }
                        ("BOOL.andThen", [lhs, rhs]) => match lhs.kind() {
                            TermKind::Bool(false) => {
                                ctx.polls.poll()?;
                                ctx.coverage.record_overhead("shortcircuit_or_exthook", 1);
                                if is_directly_bottom(rhs, self.symbol_table, 0) {
                                    return Ok(DescendAction::Finished(Term::bottom(
                                        symbol.result_sort(),
                                    )));
                                }
                                if !rhs.is_ceil_free() {
                                    return self.reduce_head_action(&current, symbol, args, ctx);
                                }
                                return Ok(DescendAction::Finished(Term::bool_literal(
                                    symbol.result_sort(),
                                    false,
                                )));
                            }
                            TermKind::Bool(true) => {
                                ctx.polls.poll()?;
                                ctx.coverage.record_overhead("shortcircuit_or_exthook", 1);
                                return Ok(DescendAction::TailCall(rhs.clone()));
                            }
                            TermKind::Bottom { .. } => {
                                return Ok(DescendAction::Finished(Term::bottom(
                                    symbol.result_sort(),
                                )));
                            }
                            _ if self.term_needs_simplification(lhs) => {
                                let frame = SimplifyFrame::ShortCircuitBool {
                                    symbol: symbol.clone(),
                                    rhs: rhs.clone(),
                                    short_on: false,
                                    original: current.clone(),
                                };
                                return Ok(DescendAction::PushAndDescend {
                                    frame,
                                    child: lhs.clone(),
                                });
                            }
                            _ => {}
                        },
                        ("BOOL.orElse", [lhs, rhs]) => match lhs.kind() {
                            TermKind::Bool(true) => {
                                ctx.polls.poll()?;
                                ctx.coverage.record_overhead("shortcircuit_or_exthook", 1);
                                if is_directly_bottom(rhs, self.symbol_table, 0) {
                                    return Ok(DescendAction::Finished(Term::bottom(
                                        symbol.result_sort(),
                                    )));
                                }
                                if !rhs.is_ceil_free() {
                                    return self.reduce_head_action(&current, symbol, args, ctx);
                                }
                                return Ok(DescendAction::Finished(Term::bool_literal(
                                    symbol.result_sort(),
                                    true,
                                )));
                            }
                            TermKind::Bool(false) => {
                                ctx.polls.poll()?;
                                ctx.coverage.record_overhead("shortcircuit_or_exthook", 1);
                                return Ok(DescendAction::TailCall(rhs.clone()));
                            }
                            TermKind::Bottom { .. } => {
                                return Ok(DescendAction::Finished(Term::bottom(
                                    symbol.result_sort(),
                                )));
                            }
                            _ if self.term_needs_simplification(lhs) => {
                                let frame = SimplifyFrame::ShortCircuitBool {
                                    symbol: symbol.clone(),
                                    rhs: rhs.clone(),
                                    short_on: true,
                                    original: current.clone(),
                                };
                                return Ok(DescendAction::PushAndDescend {
                                    frame,
                                    child: lhs.clone(),
                                });
                            }
                            _ => {}
                        },
                        _ => {}
                    }
                }
                if let Some(first_dirty) = self.first_dirty_index(args) {
                    let mut simplified = Vec::with_capacity(args.len());
                    simplified.extend(args[..first_dirty].iter().cloned());
                    let child = args[first_dirty].clone();
                    let sym = symbol.clone();
                    let owned_args = args.clone();
                    let frame = SimplifyFrame::Application {
                        symbol: sym,
                        args: owned_args,
                        original: current,
                        next_idx: first_dirty + 1,
                        simplified,
                        changed: false,
                    };
                    return Ok(DescendAction::PushAndDescend { frame, child });
                }
                self.reduce_head_action(&current, symbol, args, ctx)
            }
            TermKind::Injection { from, to, child } => {
                if current.is_evaluated() {
                    return Ok(DescendAction::Finished(current));
                }
                if self.term_needs_simplification(child) {
                    let next_child = child.clone();
                    let (from_s, to_s) = (*from, *to);
                    let frame = SimplifyFrame::Injection {
                        from: from_s,
                        to: to_s,
                        original: current,
                    };
                    return Ok(DescendAction::PushAndDescend {
                        frame,
                        child: next_child,
                    });
                }
                Ok(DescendAction::Finished(normalize_injection(
                    *from,
                    *to,
                    child,
                    &current,
                    self.symbol_table.inj_collapse_enabled(),
                )))
            }
            TermKind::As { pattern, .. } => Ok(DescendAction::TailCall(pattern.clone())),
            TermKind::BuiltinList { .. }
            | TermKind::BuiltinSet { .. }
            | TermKind::BuiltinMap { .. } => Ok(self.descend_collection(current)),
        }
    }

    fn reduce_head_action(
        &self,
        current: &Term,
        symbol: &Symbol,
        args: &[Term],
        ctx: &mut SimplifyContext<'_>,
    ) -> Result<DescendAction, SimplifyHalt> {
        Ok(match self.reduce_application_head(current, symbol, args, ctx)? {
            HeadReduction::Reduced {
                term,
                sym_scope,
                rule_scope,
            } => {
                if sym_scope.is_some() || rule_scope.is_some() {
                    DescendAction::PushAndDescend {
                        frame: SimplifyFrame::ProfileExit {
                            sym_scope,
                            rule_scope,
                        },
                        child: term,
                    }
                } else {
                    DescendAction::TailCall(term)
                }
            }
            HeadReduction::Irreducible(normal) => DescendAction::Finished(normal),
        })
    }

    fn descend_collection(&self, current: Term) -> DescendAction {
        if current.is_evaluated() {
            return DescendAction::Finished(current);
        }
        match current.kind() {
            TermKind::BuiltinList { sort, items } => {
                if items
                    .iter()
                    .any(|it| matches!(it.kind(), TermKind::Bottom { .. }))
                {
                    return DescendAction::Finished(Term::bottom(*sort));
                }
                let Some(first_dirty) = self.first_dirty_index(items) else {
                    return DescendAction::Finished(current.with_evaluated());
                };
                let mut simplified = Vec::with_capacity(items.len());
                simplified.extend(items[..first_dirty].iter().cloned());
                let child = items[first_dirty].clone();
                let list_sort = *sort;
                let owned_items = items.clone();
                let frame = SimplifyFrame::BuiltinList {
                    sort: list_sort,
                    items: owned_items,
                    original: current,
                    next_idx: first_dirty + 1,
                    simplified,
                    changed: false,
                };
                DescendAction::PushAndDescend { frame, child }
            }
            TermKind::BuiltinSet { sort, elements } => {
                if elements
                    .iter()
                    .any(|it| matches!(it.kind(), TermKind::Bottom { .. }))
                {
                    return DescendAction::Finished(Term::bottom(*sort));
                }
                let Some(first_dirty) = elements
                    .iter()
                    .position(|child| self.term_needs_simplification(child))
                else {
                    return DescendAction::Finished(current.with_evaluated());
                };
                let owned_elements: Box<[Term]> = elements.to_vec().into_boxed_slice();
                let mut simplified = Vec::with_capacity(owned_elements.len());
                simplified.extend(owned_elements[..first_dirty].iter().cloned());
                let child = owned_elements[first_dirty].clone();
                let set_sort = *sort;
                let frame = SimplifyFrame::BuiltinSet {
                    sort: set_sort,
                    elements: owned_elements,
                    original: current,
                    next_idx: first_dirty + 1,
                    simplified,
                    changed: false,
                };
                DescendAction::PushAndDescend { frame, child }
            }
            TermKind::BuiltinMap { sort, entries } => {
                if entries.iter().any(|(k, v)| {
                    matches!(k.kind(), TermKind::Bottom { .. })
                        || matches!(v.kind(), TermKind::Bottom { .. })
                }) {
                    return DescendAction::Finished(Term::bottom(*sort));
                }
                let Some(first_dirty) = entries.iter().position(|(k, v)| {
                    self.term_needs_simplification(k) || self.term_needs_simplification(v)
                }) else {
                    return DescendAction::Finished(current.with_evaluated());
                };
                let owned_entries: Box<[(Term, Term)]> = entries.to_vec().into_boxed_slice();
                let mut simplified = Vec::with_capacity(owned_entries.len());
                simplified.extend(owned_entries[..first_dirty].iter().cloned());
                let child = owned_entries[first_dirty].0.clone();
                let map_sort = *sort;
                let frame = SimplifyFrame::BuiltinMap {
                    sort: map_sort,
                    entries: owned_entries,
                    original: current,
                    next_idx: first_dirty,
                    pending_key: None,
                    simplified,
                    changed: false,
                };
                DescendAction::PushAndDescend { frame, child }
            }
            _ => DescendAction::Finished(current),
        }
    }

    /// Simplifies a state's path condition without assuming any conjunct against itself.
    ///
    /// Each conjunct `c_i` is simplified under a fresh knowledge context built strictly from the
    /// *other* conjuncts, preventing self-entailment from deleting path constraints while still
    /// detecting cross-conjunct contradictions and redundant implied facts.
    ///
    /// # Errors
    /// Returns [`SimplifyHalt`] if simplifying terms inside the path condition exhausts the
    /// execution budget or encounters a fatal hook error.
    pub fn simplify_path_condition(
        &self,
        raw_pred: &Predicate,
        ctx: &mut SimplifyContext<'_>,
    ) -> Result<Predicate, SimplifyHalt> {
        if raw_pred.is_true() || raw_pred.is_false() {
            return Ok(raw_pred.clone());
        }
        let mut conjuncts = Vec::new();
        collect_predicate_conjuncts_flat(raw_pred, &mut conjuncts);
        let mut simplified_parts: Vec<Predicate> = Vec::with_capacity(conjuncts.len());
        for idx in 0..conjuncts.len() {
            let mut others = Vec::with_capacity(conjuncts.len().saturating_sub(1));
            others.extend(simplified_parts.iter().cloned());
            others.extend(conjuncts[idx + 1..].iter().cloned());
            let mut other_knowledge = LazyKnowledge::new(conjoin_predicates(others));
            let mut sub_ctx = SimplifyContext {
                knowledge: &mut other_knowledge,
                policy: ctx.policy,
                polls: ctx.polls,
                coverage: ctx.coverage,
                side_depth: ctx.side_depth,
            };
            let simp = self.simplify_predicate_in_context(&conjuncts[idx], &mut sub_ctx)?;
            if simp.is_false() {
                return Ok(Predicate::falsity());
            }
            if !simp.is_true() {
                simplified_parts.push(simp);
            }
        }
        Ok(conjoin_predicates(simplified_parts))
    }

    fn has_simplification_bucket(&self, symbol: &Symbol, args: &[Term]) -> bool {
        for theory in [TheoryKind::Anywhere, TheoryKind::Simplification] {
            if self.equation_index.bucket(theory, None).is_some() {
                return true;
            }
            if let Some(bucket) = self.equation_index.bucket(theory, Some(symbol.id()))
                && !(bucket.all_require_non_ctor_arg0
                    && args.first().is_some_and(Term::is_constructor_like))
            {
                return true;
            }
        }
        false
    }

    fn term_needs_simplification(&self, term: &Term) -> bool {
        if !term.is_evaluated() {
            return true;
        }
        if let TermKind::Application { symbol, args } = term.kind() {
            return self.has_simplification_bucket(symbol, args);
        }
        false
    }

    fn first_dirty_index(&self, terms: &[Term]) -> Option<usize> {
        terms
            .iter()
            .position(|child| self.term_needs_simplification(child))
    }

    fn advance_slice_children(
        &self,
        source: &[Term],
        next_idx: &mut usize,
        simplified: &mut Vec<Term>,
        changed: &mut bool,
        child_result: Term,
    ) -> Option<Term> {
        *changed |= !child_result.ptr_eq(&source[*next_idx - 1]);
        simplified.push(child_result);
        while *next_idx < source.len() {
            let candidate = &source[*next_idx];
            *next_idx += 1;
            if self.term_needs_simplification(candidate) {
                return Some(candidate.clone());
            }
            simplified.push(candidate.clone());
        }
        None
    }

    #[expect(
        clippy::too_many_lines,
        reason = "iterative simplifier continuation state machine across all frame kinds"
    )]
    fn advance_simplify_frame(
        &self,
        frame: &mut SimplifyFrame,
        child_result: Term,
        ctx: &mut SimplifyContext<'_>,
    ) -> Result<PopAction, SimplifyHalt> {
        match frame {
            SimplifyFrame::Application {
                original,
                symbol,
                args,
                next_idx,
                simplified,
                changed,
            } => {
                if let Some(next) =
                    self.advance_slice_children(args, next_idx, simplified, changed, child_result)
                {
                    return Ok(PopAction::NextChild(next));
                }
                let rebuilt = if *changed {
                    Term::application(symbol.clone(), std::mem::take(simplified))
                } else {
                    original.clone()
                };
                Ok(PopAction::ReduceApplication {
                    rebuilt,
                    symbol: symbol.clone(),
                })
            }
            SimplifyFrame::ShortCircuitIte {
                original,
                symbol,
                then_branch,
                else_branch,
            } => Ok(match child_result.kind() {
                TermKind::Bool(condition) => {
                    let (selected, discarded) = if *condition {
                        (&*then_branch, &*else_branch)
                    } else {
                        (&*else_branch, &*then_branch)
                    };
                    if is_directly_bottom(discarded, self.symbol_table, 0) {
                        PopAction::Completed(Term::bottom(symbol.result_sort()))
                    } else if contains_held_invalid_domain_value(discarded, self.symbol_table) {
                        let rebuilt = Term::application(
                            symbol.clone(),
                            vec![child_result, then_branch.clone(), else_branch.clone()],
                        );
                        PopAction::Completed(rebuilt)
                    } else if discarded.is_ceil_free() {
                        PopAction::TailCall(selected.clone())
                    } else {
                        // `t30-hooks-strict`: head reduction through `KEQUAL.ite` selects the
                        // branch under `\ceil` of the discarded one.
                        let rebuilt = Term::application(
                            symbol.clone(),
                            vec![child_result, then_branch.clone(), else_branch.clone()],
                        );
                        PopAction::ReduceApplication {
                            rebuilt,
                            symbol: symbol.clone(),
                        }
                    }
                }
                TermKind::Bottom { .. } => PopAction::Completed(Term::bottom(symbol.result_sort())),
                _ => {
                    // Symbolic condition: both branches stay unevaluated, so no branch is
                    // discarded and no definedness side-condition is lost.
                    let changed = match original.kind() {
                        TermKind::Application { args, .. } if !args.is_empty() => {
                            !child_result.ptr_eq(&args[0])
                        }
                        _ => true,
                    };
                    let rebuilt = if changed {
                        Term::application(
                            symbol.clone(),
                            vec![child_result, then_branch.clone(), else_branch.clone()],
                        )
                    } else {
                        original.clone()
                    };
                    PopAction::Completed(rebuilt.into_evaluated())
                }
            }),
            SimplifyFrame::ShortCircuitBool {
                original,
                symbol,
                rhs,
                short_on,
            } => Ok(match child_result.kind() {
                TermKind::Bool(b) if *b == *short_on => {
                    if is_directly_bottom(rhs, self.symbol_table, 0) {
                        PopAction::Completed(Term::bottom(symbol.result_sort()))
                    } else if rhs.is_ceil_free() {
                        PopAction::Completed(Term::bool_literal(symbol.result_sort(), *short_on))
                    } else {
                        // `t30-hooks-strict`: the hook result keeps `\ceil` of the dropped operand.
                        let rebuilt =
                            Term::application(symbol.clone(), vec![child_result, rhs.clone()]);
                        PopAction::ReduceApplication {
                            rebuilt,
                            symbol: symbol.clone(),
                        }
                    }
                }
                TermKind::Bool(_) => PopAction::TailCall(rhs.clone()),
                TermKind::Bottom { .. } => PopAction::Completed(Term::bottom(symbol.result_sort())),
                _ => {
                    // Symbolic left operand: `rhs` stays unevaluated and is not discarded.
                    let changed = match original.kind() {
                        TermKind::Application { args, .. } if !args.is_empty() => {
                            !child_result.ptr_eq(&args[0])
                        }
                        _ => true,
                    };
                    let rebuilt = if changed {
                        Term::application(symbol.clone(), vec![child_result, rhs.clone()])
                    } else {
                        original.clone()
                    };
                    PopAction::Completed(rebuilt.into_evaluated())
                }
            }),
            SimplifyFrame::BuiltinList {
                original,
                sort,
                items,
                next_idx,
                simplified,
                changed,
            } => {
                if let Some(next) =
                    self.advance_slice_children(items, next_idx, simplified, changed, child_result)
                {
                    return Ok(PopAction::NextChild(next));
                }
                if simplified
                    .iter()
                    .any(|it| matches!(it.kind(), TermKind::Bottom { .. }))
                {
                    return Ok(PopAction::Completed(Term::bottom(*sort)));
                }
                let rebuilt = if *changed {
                    let bytes = u64::try_from(simplified.len())
                        .unwrap_or(u64::MAX)
                        .saturating_mul(std::mem::size_of::<Term>() as u64);
                    ctx.polls.charge_memory(bytes, "simplify BuiltinList")?;
                    Term::builtin_list(*sort, std::mem::take(simplified))
                } else {
                    original.clone()
                };
                Ok(PopAction::Completed(rebuilt.into_evaluated()))
            }
            SimplifyFrame::BuiltinSet {
                original,
                sort,
                elements,
                next_idx,
                simplified,
                changed,
            } => {
                if let Some(next) = self.advance_slice_children(
                    elements,
                    next_idx,
                    simplified,
                    changed,
                    child_result,
                ) {
                    return Ok(PopAction::NextChild(next));
                }
                if simplified
                    .iter()
                    .any(|it| matches!(it.kind(), TermKind::Bottom { .. }))
                {
                    return Ok(PopAction::Completed(Term::bottom(*sort)));
                }
                let rebuilt = if *changed {
                    let bytes = u64::try_from(simplified.len())
                        .unwrap_or(u64::MAX)
                        .saturating_mul(std::mem::size_of::<Term>() as u64);
                    ctx.polls.charge_memory(bytes, "simplify BuiltinSet")?;
                    let mut elems = std::mem::take(simplified);
                    if elems.iter().all(Term::is_canonical_key) {
                        elems.sort_by(crate::native::term::cmp_term);
                        if elems.windows(2).any(|w| w[0] == w[1]) {
                            return Ok(PopAction::Completed(Term::bottom(*sort)));
                        }
                        Term::builtin_set_persistent(
                            *sort,
                            crate::native::collections::PersistentSet::from_sorted_validated(
                                &elems,
                            ),
                        )
                    } else {
                        let mut sorted_refs: Vec<&Term> = elems.iter().collect();
                        sorted_refs.sort_by(|a, b| crate::native::term::cmp_term(a, b));
                        if sorted_refs
                            .windows(2)
                            .any(|w| w[0] == w[1] && w[0].is_ceil_free())
                        {
                            return Ok(PopAction::Completed(Term::bottom(*sort)));
                        }
                        Term::builtin_set(*sort, elems)
                    }
                } else {
                    original.clone()
                };
                Ok(PopAction::Completed(rebuilt.into_evaluated()))
            }
            SimplifyFrame::BuiltinMap {
                original,
                sort,
                entries,
                next_idx,
                pending_key,
                simplified,
                changed,
            } => self.advance_map_frame(
                original,
                *sort,
                entries,
                next_idx,
                pending_key,
                simplified,
                changed,
                child_result,
                ctx,
            ),
            SimplifyFrame::Injection { original, from, to } => Ok(PopAction::Completed(
                normalize_injection(
                    *from,
                    *to,
                    &child_result,
                    original,
                    self.symbol_table.inj_collapse_enabled(),
                ),
            )),
            SimplifyFrame::ProfileExit { .. } | SimplifyFrame::DagMemoCommit { .. } => {
                Ok(PopAction::Completed(child_result))
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "internal map-frame stepper destructuring SimplifyFrame::BuiltinMap"
    )]
    fn advance_map_frame(
        &self,
        original: &Term,
        sort: SortId,
        entries: &[(Term, Term)],
        next_idx: &mut usize,
        pending_key: &mut Option<Term>,
        simplified: &mut Vec<(Term, Term)>,
        changed: &mut bool,
        child_result: Term,
        ctx: &mut SimplifyContext<'_>,
    ) -> Result<PopAction, SimplifyHalt> {
        if let Some(key) = pending_key.take() {
            let (orig_k, orig_v) = &entries[*next_idx];
            *changed |= !key.ptr_eq(orig_k) || !child_result.ptr_eq(orig_v);
            simplified.push((key, child_result));
            *next_idx += 1;
            while *next_idx < entries.len() {
                let (k, v) = &entries[*next_idx];
                if self.term_needs_simplification(k) || self.term_needs_simplification(v) {
                    return Ok(PopAction::NextChild(k.clone()));
                }
                simplified.push((k.clone(), v.clone()));
                *next_idx += 1;
            }
            if simplified.iter().any(|(k, v)| {
                matches!(k.kind(), TermKind::Bottom { .. })
                    || matches!(v.kind(), TermKind::Bottom { .. })
            }) {
                return Ok(PopAction::Completed(Term::bottom(sort)));
            }
            let rebuilt = if *changed {
                let bytes = u64::try_from(simplified.len())
                    .unwrap_or(u64::MAX)
                    .saturating_mul(std::mem::size_of::<(Term, Term)>() as u64);
                ctx.polls.charge_memory(bytes, "simplify BuiltinMap")?;
                let mut entries_out = std::mem::take(simplified);
                if entries_out.iter().all(|(k, _)| k.is_canonical_key()) {
                    entries_out.sort_by(|(ka, _), (kb, _)| crate::native::term::cmp_term(ka, kb));
                    if entries_out.windows(2).any(|w| w[0].0 == w[1].0) {
                        return Ok(PopAction::Completed(Term::bottom(sort)));
                    }
                    Term::builtin_map_persistent(
                        sort,
                        crate::native::collections::PersistentMap::from_sorted_validated(
                            &entries_out,
                        ),
                    )
                } else {
                    let mut key_refs: Vec<&Term> = entries_out.iter().map(|(k, _)| k).collect();
                    key_refs.sort_by(|a, b| crate::native::term::cmp_term(a, b));
                    if key_refs
                        .windows(2)
                        .any(|w| w[0] == w[1] && w[0].is_ceil_free())
                    {
                        return Ok(PopAction::Completed(Term::bottom(sort)));
                    }
                    Term::builtin_map(sort, entries_out)
                }
            } else {
                original.clone()
            };
            Ok(PopAction::Completed(rebuilt.into_evaluated()))
        } else {
            *pending_key = Some(child_result);
            Ok(PopAction::NextChild(entries[*next_idx].1.clone()))
        }
    }

    fn reduce_under_hook_guard(
        &self,
        app_term: &Term,
        reduced: Term,
        guard: Predicate,
        sym_scope: Option<SymbolProfileScope>,
        ctx: &mut SimplifyContext<'_>,
    ) -> Result<HeadReduction, SimplifyHalt> {
        if guard.is_true() {
            return Ok(HeadReduction::Reduced {
                term: reduced,
                sym_scope,
                rule_scope: None,
            });
        }
        let simplified_guard = if ctx.side_depth < MAX_SIDE_CONDITION_DEPTH {
            let mut nested = SimplifyContext {
                knowledge: ctx.knowledge,
                policy: ctx.policy,
                polls: ctx.polls,
                coverage: ctx.coverage,
                side_depth: ctx.side_depth + 1,
            };
            match self.simplify_predicate_terms(&guard, &mut nested) {
                Ok(p) => p,
                Err(halt) => {
                    ctx.coverage.exit_symbol(sym_scope, ctx.polls.polls());
                    return Err(halt);
                }
            }
        } else {
            guard
        };
        if simplified_guard.is_false() {
            return Ok(HeadReduction::Reduced {
                term: Term::bottom(app_term.sort()),
                sym_scope,
                rule_scope: None,
            });
        }
        if !simplified_guard.is_true() {
            ctx.knowledge.conjoin(simplified_guard);
        }
        Ok(HeadReduction::Reduced {
            term: reduced,
            sym_scope,
            rule_scope: None,
        })
    }

    #[expect(
        clippy::too_many_lines,
        reason = "head reduction coordinates bottom strictness, external hooks, pure hooks, equations, and opt-in poll profiling"
    )]
    fn reduce_application_head(
        &self,
        app_term: &Term,
        symbol: &Symbol,
        args: &[Term],
        ctx: &mut SimplifyContext<'_>,
    ) -> Result<HeadReduction, SimplifyHalt> {
        if args
            .iter()
            .any(|arg| matches!(arg.kind(), TermKind::Bottom { .. }))
        {
            return Ok(HeadReduction::Reduced {
                term: Term::bottom(symbol.result_sort()),
                sym_scope: None,
                rule_scope: None,
            });
        }

        let sym_scope = ctx
            .coverage
            .enter_symbol(symbol.id(), args, ctx.polls.polls());

        if let Some(registry) = self.external_hooks
            && let Some(hook_name) = symbol.hook_name()
            && registry.contains(hook_name)
        {
            if let Err(reason) = ctx.polls.poll() {
                ctx.coverage.exit_symbol(sym_scope, ctx.polls.polls());
                return Err(SimplifyHalt::Stop(reason));
            }
            ctx.coverage.record_overhead("shortcircuit_or_exthook", 1);
            match eval_external_hook(registry, hook_name, symbol, args, self.symbol_table) {
                ExternalHookEval::Result(reduced) => {
                    let Some(guard) = strict_arguments_guard(
                        &reduced,
                        Predicate::truth(),
                        args,
                        self.symbol_table,
                    ) else {
                        return Ok(HeadReduction::Reduced {
                            term: Term::bottom(symbol.result_sort()),
                            sym_scope,
                            rule_scope: None,
                        });
                    };
                    return self.reduce_under_hook_guard(app_term, reduced, guard, sym_scope, ctx);
                }
                ExternalHookEval::Symbolic => {}
                ExternalHookEval::Error(msg) => {
                    ctx.coverage.exit_symbol(sym_scope, ctx.polls.polls());
                    return Err(SimplifyHalt::Error(Box::new(SymbolicError::Hook(
                        HookError::DomainError(msg),
                    ))));
                }
            }
        }

        if let Some(hook_id) = symbol.hook() {
            let extra_polls = descriptor(hook_id).map_or(0, |desc| {
                if desc.is_pure() && usize::from(desc.arity) == args.len() {
                    hook_work_cost(desc.canonical_name, args)
                } else {
                    0
                }
            });
            let charged = 1_u64.saturating_add(extra_polls);
            if let Err(reason) = ctx.polls.charge_polls(charged) {
                ctx.coverage.exit_symbol(sym_scope, ctx.polls.polls());
                return Err(SimplifyHalt::Stop(reason));
            }
            ctx.coverage.record_hook_polls(symbol.id(), charged);
            match eval_pure_hook_with_budget(
                hook_id,
                symbol,
                args,
                self.symbol_table,
                Some(&mut *ctx.polls),
            ) {
                HookEval::Result(reduced) => {
                    return Ok(HeadReduction::Reduced {
                        term: reduced,
                        sym_scope,
                        rule_scope: None,
                    });
                }
                HookEval::Bottom(sort) => {
                    return Ok(HeadReduction::Reduced {
                        term: Term::bottom(sort),
                        sym_scope,
                        rule_scope: None,
                    });
                }
                HookEval::ResultWithGuard(reduced, guard) => {
                    return self.reduce_under_hook_guard(app_term, reduced, guard, sym_scope, ctx);
                }
                HookEval::HostRefused(detail) => {
                    ctx.polls.record_stop_with_detail(
                        StopReason::HostRefused,
                        format_hook_stop_detail(symbol, hook_id, &detail),
                    );
                    ctx.coverage.exit_symbol(sym_scope, ctx.polls.polls());
                    return Err(SimplifyHalt::Stop(StopReason::HostRefused));
                }
                HookEval::MemoryLimit(detail) => {
                    ctx.polls.record_stop_with_detail(
                        StopReason::MemoryLimit,
                        format_hook_stop_detail(symbol, hook_id, &detail),
                    );
                    ctx.coverage.exit_symbol(sym_scope, ctx.polls.polls());
                    return Err(SimplifyHalt::Stop(StopReason::MemoryLimit));
                }
                HookEval::Symbolic => {}
            }
        }

        let mut any_blocked_by_unknown = false;
        for theory in [
            TheoryKind::Function,
            TheoryKind::Anywhere,
            TheoryKind::Simplification,
        ] {
            let cutoff = self.incomplete_head_cutoff(theory, symbol);
            if self.equation_index.bucket(theory, Some(symbol.id())).is_none()
                && self.equation_index.bucket(theory, None).is_none()
            {
                ctx.coverage.record_bucket(exhausted_head_bucket(theory, symbol));
                if cutoff.is_some() {
                    ctx.coverage.exit_symbol(sym_scope, ctx.polls.polls());
                    return Err(halt_incomplete_head(symbol, ctx));
                }
                continue;
            }
            match self.try_apply_theory_equations(theory, app_term, symbol, args, cutoff, ctx) {
                Ok(TheoryApplyOutcome::Fired {
                    term: reduced,
                    rule_scope,
                }) => {
                    return Ok(HeadReduction::Reduced {
                        term: reduced,
                        sym_scope,
                        rule_scope,
                    });
                }
                Ok(TheoryApplyOutcome::BlockedByUnknown) => {
                    any_blocked_by_unknown = true;
                    ctx.knowledge.record_unknown_guard();
                }
                Ok(TheoryApplyOutcome::NoMatch) => {}
                Err(halt) => {
                    ctx.coverage.exit_symbol(sym_scope, ctx.polls.polls());
                    return Err(halt);
                }
            }
        }

        ctx.coverage.exit_symbol(sym_scope, ctx.polls.polls());
        let normal = if any_blocked_by_unknown {
            app_term.clone()
        } else {
            app_term.with_evaluated()
        };
        Ok(HeadReduction::Irreducible(normal))
    }

    #[expect(
        clippy::too_many_lines,
        reason = "theory equation dispatch handles priority tiers, self-equation guards, symbolic blocking, and poll profiling"
    )]
    fn try_apply_theory_equations(
        &self,
        theory: TheoryKind,
        app_term: &Term,
        symbol: &Symbol,
        args: &[Term],
        incomplete_cutoff: Option<RulePriority>,
        ctx: &mut SimplifyContext<'_>,
    ) -> Result<TheoryApplyOutcome, SimplifyHalt> {
        let mut fired: Option<(Term, Option<RuleProfileScope>)> = None;
        let mut stopped: Option<SimplifyHalt> = None;
        let mut any_unknown_guard = false;

        let _ = self.equation_index.for_each_candidate_group_args(
            theory,
            Some(symbol.id()),
            args,
            |buckets, group| {
                for bucket in buckets.iter() {
                    ctx.coverage.record_bucket(bucket);
                }
                if incomplete_cutoff.is_some_and(|cutoff| group.priority > cutoff) {
                    return ControlFlow::Break(());
                }
                if group.is_empty() {
                    return ControlFlow::Continue(());
                }
                let mut blocked_by_symbolic = false;
                for rule_id in group.rules() {
                    let rule_scope = ctx.coverage.enter_rule(rule_id, ctx.polls.polls());
                    if let Err(reason) = ctx.polls.poll() {
                        ctx.coverage.exit_rule(rule_scope, ctx.polls.polls());
                        stopped = Some(SimplifyHalt::Stop(reason));
                        return ControlFlow::Break(());
                    }
                    ctx.coverage.record_equation_try(symbol.id(), rule_id);
                    let Some(rule) = lookup_rule(self.rules, rule_id) else {
                        ctx.coverage.exit_rule(rule_scope, ctx.polls.polls());
                        continue;
                    };
                    if let Some(prog) = &rule.bytecode {
                        match prog.try_execute(
                            app_term,
                            true,
                            self.symbol_table,
                            self.external_hooks,
                            ctx.polls,
                            ctx.coverage,
                        ) {
                            VmExec::NoMatch => {
                                ctx.coverage.exit_rule(rule_scope, ctx.polls.polls());
                                continue;
                            }
                            VmExec::Bottom(sort) => {
                                ctx.coverage.record_hit(rule.id);
                                ctx.coverage.record_equation_fire(symbol.id(), rule.id);
                                fired = Some((Term::bottom(sort), rule_scope));
                                return ControlFlow::Break(());
                            }
                            VmExec::Matched { term: rhs, guards } => {
                                ctx.coverage.record_hit(rule.id);
                                ctx.coverage.record_equation_fire(symbol.id(), rule.id);
                                for guard in guards {
                                    let simplified_guard =
                                        if ctx.side_depth < MAX_SIDE_CONDITION_DEPTH {
                                            let mut nested = SimplifyContext {
                                                knowledge: ctx.knowledge,
                                                policy: ctx.policy,
                                                polls: ctx.polls,
                                                coverage: ctx.coverage,
                                                side_depth: ctx.side_depth + 1,
                                            };
                                            match self.simplify_predicate_terms(&guard, &mut nested)
                                            {
                                                Ok(p) => p,
                                                Err(halt) => {
                                                    ctx.coverage
                                                        .exit_rule(rule_scope, ctx.polls.polls());
                                                    stopped = Some(halt);
                                                    return ControlFlow::Break(());
                                                }
                                            }
                                        } else {
                                            guard
                                        };
                                    if simplified_guard.is_false() {
                                        fired = Some((Term::bottom(app_term.sort()), rule_scope));
                                        return ControlFlow::Break(());
                                    }
                                    if !simplified_guard.is_true() {
                                        ctx.knowledge.conjoin(simplified_guard);
                                    }
                                }
                                fired = Some((rhs, rule_scope));
                                return ControlFlow::Break(());
                            }
                            VmExec::Halt(halt) => {
                                ctx.coverage.exit_rule(rule_scope, ctx.polls.polls());
                                stopped = Some(halt);
                                return ControlFlow::Break(());
                            }
                            VmExec::Fallback => {}
                        }
                    }
                    let candidates = match match_term_candidates_tracked(
                        &rule.lhs,
                        app_term,
                        self.symbol_table,
                        ctx.polls,
                    ) {
                        Ok(outcomes) => outcomes,
                        Err(reason) => {
                            ctx.coverage.exit_rule(rule_scope, ctx.polls.polls());
                            stopped = Some(SimplifyHalt::Stop(reason));
                            return ControlFlow::Break(());
                        }
                    };
                    let mut entailed: Option<Substitution> = None;
                    for outcome in candidates {
                        match outcome {
                            MatchOutcome::NoMatch => {}
                            MatchOutcome::SymbolicBranch { .. } => blocked_by_symbolic = true,
                            MatchOutcome::Matched {
                                substitution,
                                side_condition,
                            } => {
                                let checkpoint = ctx.knowledge.checkpoint();
                                let verdict = self.check_rule_guards(
                                    rule,
                                    &substitution,
                                    &side_condition,
                                    ctx,
                                );
                                if !matches!(verdict, Ok(KnowledgeVerdict::Entailed)) {
                                    ctx.knowledge.restore(&checkpoint);
                                }
                                match verdict {
                                    Ok(KnowledgeVerdict::Entailed) => {
                                        entailed = Some(substitution);
                                        break;
                                    }
                                    Ok(KnowledgeVerdict::Refuted) => {}
                                    Ok(KnowledgeVerdict::Unknown) => blocked_by_symbolic = true,
                                    Err(reason) => {
                                        ctx.coverage.exit_rule(rule_scope, ctx.polls.polls());
                                        stopped = Some(reason);
                                        return ControlFlow::Break(());
                                    }
                                }
                            }
                        }
                    }
                    let Some(substitution) = entailed else {
                        ctx.coverage.exit_rule(rule_scope, ctx.polls.polls());
                        continue;
                    };
                    ctx.coverage.record_hit(rule.id);
                    ctx.coverage.record_equation_fire(symbol.id(), rule.id);
                    if rule.is_self_equation {
                        ctx.coverage.exit_rule(rule_scope, ctx.polls.polls());
                        return ControlFlow::Break(());
                    }
                    let rhs = apply_substitution(&rule.rhs, &substitution, self.symbol_table);
                    if !rule.ensures.is_true() {
                        let ens = apply_substitution_predicate(
                            &rule.ensures,
                            &substitution,
                            self.symbol_table,
                        );
                        let simplified_ens = if ctx.side_depth < MAX_SIDE_CONDITION_DEPTH {
                            let mut nested = SimplifyContext {
                                knowledge: ctx.knowledge,
                                policy: ctx.policy,
                                polls: ctx.polls,
                                coverage: ctx.coverage,
                                side_depth: ctx.side_depth + 1,
                            };
                            match self.simplify_predicate_terms(&ens, &mut nested) {
                                Ok(p) => p,
                                Err(reason) => {
                                    ctx.coverage.exit_rule(rule_scope, ctx.polls.polls());
                                    stopped = Some(reason);
                                    return ControlFlow::Break(());
                                }
                            }
                        } else {
                            ens
                        };
                        if simplified_ens.is_false() {
                            fired = Some((Term::bottom(app_term.sort()), rule_scope));
                            return ControlFlow::Break(());
                        }
                        if !simplified_ens.is_true() {
                            ctx.knowledge.conjoin(simplified_ens);
                        }
                    }
                    fired = Some((rhs, rule_scope));
                    return ControlFlow::Break(());
                }
                if blocked_by_symbolic {
                    any_unknown_guard = true;
                    if theory != TheoryKind::Simplification {
                        if ctx.policy.fail_on_open_reading {
                            ctx.polls.record_stop_reason(StopReason::OpenReading);
                            stopped = Some(SimplifyHalt::Stop(StopReason::OpenReading));
                        }
                        return ControlFlow::Break(());
                    }
                }
                ControlFlow::Continue(())
            },
        );

        if let Some(reason) = stopped {
            return Err(reason);
        }
        if let Some((term, rule_scope)) = fired {
            Ok(TheoryApplyOutcome::Fired { term, rule_scope })
        } else if any_unknown_guard {
            Ok(TheoryApplyOutcome::BlockedByUnknown)
        } else if incomplete_cutoff.is_some() {
            Err(halt_incomplete_head(symbol, ctx))
        } else {
            Ok(TheoryApplyOutcome::NoMatch)
        }
    }

    /// Evaluates a rule's matching `side_condition` and `requires` guard under `ctx`.
    ///
    /// # Errors
    /// Returns [`SimplifyHalt`] if simplifying terms inside `requires` exhausts the poll budget
    /// or encounters a fatal external hook error.
    pub fn check_rule_guards(
        &self,
        rule: &CompiledRule,
        substitution: &Substitution,
        side_condition: &Predicate,
        ctx: &mut SimplifyContext<'_>,
    ) -> Result<KnowledgeVerdict, SimplifyHalt> {
        if !side_condition.is_true() {
            let simplified_side = if ctx.side_depth < MAX_SIDE_CONDITION_DEPTH {
                let mut nested = SimplifyContext {
                    knowledge: ctx.knowledge,
                    policy: ctx.policy,
                    polls: ctx.polls,
                    coverage: ctx.coverage,
                    side_depth: ctx.side_depth + 1,
                };
                self.simplify_predicate_terms(side_condition, &mut nested)?
            } else {
                side_condition.clone()
            };
            match ctx.knowledge.check_predicate(&simplified_side) {
                KnowledgeVerdict::Entailed => {}
                KnowledgeVerdict::Refuted => return Ok(KnowledgeVerdict::Refuted),
                KnowledgeVerdict::Unknown => {
                    if let Some(smt_lock) = self.smt {
                        let premise = ctx.knowledge.path_condition();
                        match ValidityDecider::decide_guard_shared(
                            smt_lock,
                            premise,
                            &simplified_side,
                        ) {
                            Ok(GuardDecision::Entailed) => {
                                // Entailed by SMT; continue to check `rule.requires`.
                            }
                            Ok(GuardDecision::Refuted) => return Ok(KnowledgeVerdict::Refuted),
                            Ok(GuardDecision::Unknown) | Err(_) => {
                                return Ok(KnowledgeVerdict::Unknown);
                            }
                        }
                    } else {
                        return Ok(KnowledgeVerdict::Unknown);
                    }
                }
            }
        }
        if rule.requires.is_true() {
            return Ok(KnowledgeVerdict::Entailed);
        }
        let instantiated =
            apply_substitution_predicate(&rule.requires, substitution, self.symbol_table);
        let simplified = if ctx.side_depth < MAX_SIDE_CONDITION_DEPTH {
            let mut nested = SimplifyContext {
                knowledge: ctx.knowledge,
                policy: ctx.policy,
                polls: ctx.polls,
                coverage: ctx.coverage,
                side_depth: ctx.side_depth + 1,
            };
            self.simplify_predicate_terms(&instantiated, &mut nested)?
        } else {
            instantiated
        };
        let verdict = ctx.knowledge.check_predicate(&simplified);
        if verdict != KnowledgeVerdict::Unknown {
            return Ok(verdict);
        }
        if let Some(smt_lock) = self.smt {
            let premise = ctx.knowledge.path_condition();
            match ValidityDecider::decide_guard_shared(smt_lock, premise, &simplified) {
                Ok(GuardDecision::Entailed) => return Ok(KnowledgeVerdict::Entailed),
                Ok(GuardDecision::Refuted) => return Ok(KnowledgeVerdict::Refuted),
                Ok(GuardDecision::Unknown) | Err(_) => {}
            }
        }
        Ok(KnowledgeVerdict::Unknown)
    }

    /// Simplifies terms and definedness/apartness atoms inside `predicate` under `ctx`.
    ///
    /// # Errors
    /// Returns [`SimplifyHalt`] if poll budget or external hooks halt term simplification.
    pub fn simplify_predicate_in_context(
        &self,
        predicate: &Predicate,
        ctx: &mut SimplifyContext<'_>,
    ) -> Result<Predicate, SimplifyHalt> {
        if predicate.is_true() || predicate.is_false() {
            return Ok(predicate.clone());
        }
        self.simplify_predicate_terms(predicate, ctx)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "structural equality simplification with occurs check and injective decomposition"
    )]
    fn simplify_equals_pair(
        &self,
        sl: &Term,
        sr: &Term,
        orig_left: &Term,
        orig_right: &Term,
        orig_pred: &Predicate,
        ctx: &mut SimplifyContext<'_>,
    ) -> Result<Predicate, SimplifyHalt> {
        match (
            matches!(sl.kind(), TermKind::Bottom { .. }),
            matches!(sr.kind(), TermKind::Bottom { .. }),
        ) {
            (true, true) => return Ok(Predicate::truth()),
            (true, false) => {
                return if sr.is_ceil_free() {
                    Ok(Predicate::falsity())
                } else {
                    Ok(Predicate::not(Predicate::ceil(sr.clone())))
                };
            }
            (false, true) => {
                return if sl.is_ceil_free() {
                    Ok(Predicate::falsity())
                } else {
                    Ok(Predicate::not(Predicate::ceil(sl.clone())))
                };
            }
            (false, false) => {}
        }
        if sl.ptr_eq(sr) || sl == sr {
            return Ok(Predicate::truth());
        }
        if let TermKind::Variable {
            id, is_set: false, ..
        } = sl.kind()
            && contains_var_in_strict_constructor(*id, sr, false, self.symbol_table)
        {
            return Ok(Predicate::falsity());
        }
        if let TermKind::Variable {
            id, is_set: false, ..
        } = sr.kind()
            && contains_var_in_strict_constructor(*id, sl, false, self.symbol_table)
        {
            return Ok(Predicate::falsity());
        }
        match (sl.kind(), sr.kind()) {
            (
                TermKind::Application {
                    symbol: sa,
                    args: aa,
                },
                TermKind::Application {
                    symbol: sb,
                    args: ab,
                },
            ) => {
                if sa == sb
                    && aa.len() == ab.len()
                    && (sa.is_injective()
                        || (sa.is_constructor() && !sa.is_function() && !sa.is_overloaded()))
                {
                    let mut parts = Vec::with_capacity(aa.len());
                    for (a, b) in aa.iter().zip(ab.iter()) {
                        let eq = Predicate::equals(a.clone(), b.clone());
                        let s = self.simplify_predicate_terms(&eq, ctx)?;
                        if s.is_false() {
                            return Ok(Predicate::falsity());
                        }
                        if !s.is_true() {
                            parts.push(s);
                        }
                    }
                    return Ok(conjoin_predicates(parts));
                }
                let both_pure_ctors = sa.is_constructor()
                    && !sa.is_function()
                    && !sa.is_overloaded()
                    && sb.is_constructor()
                    && !sb.is_function()
                    && !sb.is_overloaded();
                if sa != sb && (self.symbol_table.are_symbols_apart(sa.id(), sb.id()) || both_pure_ctors)
                {
                    return Ok(Predicate::falsity());
                }
            }
            (
                TermKind::Injection {
                    from: fa,
                    to: ta,
                    child: ca,
                },
                TermKind::Injection {
                    from: fb,
                    to: tb,
                    child: cb,
                },
            ) if ta == tb => {
                if fa == fb {
                    let eq = Predicate::equals(ca.clone(), cb.clone());
                    return self.simplify_predicate_terms(&eq, ctx);
                }
                if !self.symbol_table.have_common_subsort(*fa, *fb)
                {
                    return Ok(Predicate::falsity());
                }
            }
            _ => {}
        }
        if let (Some((cls_l, fmt_l)), Some((cls_r, fmt_r))) =
            (infer_float_class(sl), infer_float_class(sr))
            && (cls_l != cls_r || fmt_l != fmt_r)
        {
            return Ok(Predicate::falsity());
        }
        match check_terms_apart_with_table(sl, sr, self.symbol_table, ctx.policy) {
            Apartness::Apart => Ok(Predicate::falsity()),
            Apartness::Equal => Ok(Predicate::truth()),
            Apartness::Unknown => {
                if sl.ptr_eq(orig_left) && sr.ptr_eq(orig_right) {
                    Ok(orig_pred.clone())
                } else {
                    Ok(Predicate::equals(sl.clone(), sr.clone()))
                }
            }
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "structural predicate simplification across all logical connectives"
    )]
    fn simplify_predicate_terms(
        &self,
        predicate: &Predicate,
        ctx: &mut SimplifyContext<'_>,
    ) -> Result<Predicate, SimplifyHalt> {
        match predicate.kind() {
            PredicateKind::Equals(left, right) => {
                let sl = self.simplify_plain_children(left, ctx)?;
                let sr = self.simplify_plain_children(right, ctx)?;
                self.simplify_equals_pair(&sl, &sr, left, right, predicate, ctx)
            }
            PredicateKind::Ceil(term) => {
                if term.is_ceil_free() {
                    return Ok(Predicate::truth());
                }
                match check_term_definedness_with_table(term, self.symbol_table, ctx.policy) {
                    DefinednessResult::Defined => return Ok(Predicate::truth()),
                    DefinednessResult::Bottom => return Ok(Predicate::falsity()),
                    DefinednessResult::Unknown(_) => {}
                }
                let st = self.simplify_plain_children(term, ctx)?;
                match check_term_definedness_with_table(&st, self.symbol_table, ctx.policy) {
                    DefinednessResult::Defined => Ok(Predicate::truth()),
                    DefinednessResult::Bottom => Ok(Predicate::falsity()),
                    DefinednessResult::Unknown(_) => {
                        if st.ptr_eq(term) {
                            Ok(predicate.clone())
                        } else {
                            Ok(Predicate::ceil(st))
                        }
                    }
                }
            }
            PredicateKind::Not(inner) => {
                let si = self.simplify_predicate_terms(inner, ctx)?;
                if si.is_true() {
                    Ok(Predicate::falsity())
                } else if si.is_false() {
                    Ok(Predicate::truth())
                } else if si.ptr_eq(inner) {
                    Ok(predicate.clone())
                } else {
                    Ok(Predicate::not(si))
                }
            }
            PredicateKind::NotTerm(term) => {
                let st = self.simplify_plain_children(term, ctx)?;
                if matches!(st.kind(), TermKind::Bottom { .. }) {
                    Ok(Predicate::truth())
                } else if st.ptr_eq(term) {
                    Ok(predicate.clone())
                } else {
                    Ok(Predicate::not_term(st))
                }
            }
            PredicateKind::NotExistsTerm(payload) => {
                let st = self.simplify_plain_children(&payload.term, ctx)?;
                if matches!(st.kind(), TermKind::Bottom { .. }) {
                    Ok(Predicate::truth())
                } else if st.ptr_eq(&payload.term) {
                    Ok(predicate.clone())
                } else {
                    Ok(Predicate::not_exists_term(payload.vars.clone(), st))
                }
            }
            PredicateKind::Meet(payload) => {
                let ss = self.simplify_plain_children(&payload.subject, ctx)?;
                if matches!(ss.kind(), TermKind::Bottom { .. }) {
                    return Ok(Predicate::falsity());
                }
                if payload.lhs_vars.is_empty()
                    && check_terms_apart_with_table(&payload.lhs, &ss, self.symbol_table, ctx.policy)
                        == Apartness::Apart
                {
                    return Ok(Predicate::falsity());
                }
                if ss.ptr_eq(&payload.subject) {
                    Ok(predicate.clone())
                } else {
                    Ok(Predicate::meet(
                        payload.lhs_vars.clone(),
                        payload.lhs.clone(),
                        ss,
                    ))
                }
            }
            PredicateKind::And(items) => {
                let mut out = Vec::with_capacity(items.len());
                for item in items.as_ref() {
                    let s = self.simplify_predicate_terms(item, ctx)?;
                    if s.is_false() {
                        return Ok(Predicate::falsity());
                    }
                    if !s.is_true() {
                        out.push(s);
                    }
                }
                Ok(conjoin_predicates(out))
            }
            PredicateKind::Or(items) => {
                let mut out = Vec::with_capacity(items.len());
                for item in items.as_ref() {
                    let s = self.simplify_predicate_terms(item, ctx)?;
                    if s.is_true() {
                        return Ok(Predicate::truth());
                    }
                    if !s.is_false() {
                        out.push(s);
                    }
                }
                if out.is_empty() {
                    Ok(Predicate::falsity())
                } else if out.len() == 1 {
                    Ok(out.pop().unwrap_or_else(Predicate::falsity))
                } else {
                    Ok(Predicate::or(out))
                }
            }
            PredicateKind::Implies(left, right) => {
                let sl = self.simplify_predicate_terms(left, ctx)?;
                if sl.is_false() {
                    return Ok(Predicate::truth());
                }
                let sr = self.simplify_predicate_terms(right, ctx)?;
                if sr.is_true() {
                    return Ok(Predicate::truth());
                }
                if sl.is_true() {
                    return Ok(sr);
                }
                Ok(Predicate::implies(sl, sr))
            }
            PredicateKind::In(left, right) => {
                let sl = self.simplify_plain_children(left, ctx)?;
                let sr = self.simplify_plain_children(right, ctx)?;
                if matches!(sl.kind(), TermKind::Bottom { .. })
                    || matches!(sr.kind(), TermKind::Bottom { .. })
                {
                    return Ok(Predicate::falsity());
                }
                if sl.is_ceil_free() && (sl.ptr_eq(&sr) || sl == sr) {
                    return Ok(Predicate::truth());
                }
                match check_terms_apart_with_table(&sl, &sr, self.symbol_table, ctx.policy) {
                    Apartness::Apart => Ok(Predicate::falsity()),
                    Apartness::Equal if sl.is_ceil_free() => Ok(Predicate::truth()),
                    _ => {
                        if sl.ptr_eq(left) && sr.ptr_eq(right) {
                            Ok(predicate.clone())
                        } else {
                            Ok(Predicate::new(PredicateKind::In(sl, sr)))
                        }
                    }
                }
            }
            PredicateKind::Exists { var_id, sort, body } => {
                if let Some((witness, rest)) = extract_exists_witness(*var_id, body) {
                    let mut subst = Substitution::new();
                    subst.insert(*var_id, witness.clone());
                    let inst = apply_substitution_predicate(&rest, &subst, self.symbol_table);
                    let guarded = conjoin_predicates(vec![Predicate::ceil(witness), inst]);
                    return self.simplify_predicate_terms(&guarded, ctx);
                }
                let sb = self.simplify_predicate_terms(body, ctx)?;
                if sb.is_true() {
                    Ok(Predicate::truth())
                } else if sb.is_false() {
                    Ok(Predicate::falsity())
                } else if let Some((witness, rest)) = extract_exists_witness(*var_id, &sb) {
                    let mut subst = Substitution::new();
                    subst.insert(*var_id, witness.clone());
                    let inst = apply_substitution_predicate(&rest, &subst, self.symbol_table);
                    let guarded = conjoin_predicates(vec![Predicate::ceil(witness), inst]);
                    self.simplify_predicate_terms(&guarded, ctx)
                } else if sb.ptr_eq(body) {
                    Ok(predicate.clone())
                } else {
                    Ok(Predicate::exists(*var_id, *sort, sb))
                }
            }
            PredicateKind::True | PredicateKind::False => Ok(predicate.clone()),
        }
    }
}

fn term_contains_var(term: &Term, target_id: u32) -> bool {
    if term.is_ground() {
        return false;
    }
    let mut stack = vec![term];
    while let Some(node) = stack.pop() {
        if node.is_ground() {
            continue;
        }
        match node.kind() {
            TermKind::Variable { id, .. } => {
                if *id == target_id {
                    return true;
                }
            }
            TermKind::Application { args, .. } => {
                for a in args {
                    stack.push(a);
                }
            }
            TermKind::Injection { child, .. } => stack.push(child),
            TermKind::As {
                var_id, pattern, ..
            } => {
                if *var_id == target_id {
                    return true;
                }
                stack.push(pattern);
            }
            TermKind::BuiltinList { items, .. } => {
                for i in items {
                    stack.push(i);
                }
            }
            TermKind::BuiltinSet { elements, .. } => {
                for e in elements {
                    stack.push(e);
                }
            }
            TermKind::BuiltinMap { entries, .. } => {
                for (k, v) in entries {
                    stack.push(k);
                    stack.push(v);
                }
            }
            _ => {}
        }
    }
    false
}

fn extract_exists_witness(var_id: u32, body: &Predicate) -> Option<(Term, Predicate)> {
    let mut conjuncts: Vec<&Predicate> = Vec::new();
    let mut stack = vec![body];
    while let Some(p) = stack.pop() {
        match p.kind() {
            PredicateKind::And(items) => {
                for item in items.iter().rev() {
                    stack.push(item);
                }
            }
            PredicateKind::True => {}
            _ => conjuncts.push(p),
        }
    }
    for (idx, pred) in conjuncts.iter().enumerate() {
        let candidate = match pred.kind() {
            PredicateKind::In(l, r) | PredicateKind::Equals(l, r) => match (l.kind(), r.kind()) {
                (TermKind::Variable { id, is_set: false, .. }, _)
                    if *id == var_id && !term_contains_var(r, var_id) =>
                {
                    Some(r.clone())
                }
                (_, TermKind::Variable { id, is_set: false, .. })
                    if *id == var_id && !term_contains_var(l, var_id) =>
                {
                    Some(l.clone())
                }
                _ => None,
            },
            _ => None,
        };
        if let Some(witness) = candidate {
            let mut rest = Vec::with_capacity(conjuncts.len().saturating_sub(1));
            for (j, other) in conjuncts.iter().enumerate() {
                if j != idx {
                    rest.push((*other).clone());
                }
            }
            return Some((witness, conjoin_predicates(rest)));
        }
    }
    None
}

fn normalize_injection(
    from: SortId,
    to: SortId,
    child: &Term,
    original: &Term,
    collapse_enabled: bool,
) -> Term {
    if matches!(child.kind(), TermKind::Bottom { .. }) {
        return Term::bottom(to);
    }
    if collapse_enabled {
        if from == to {
            return child.clone();
        }
        if let TermKind::Injection {
            from: inner_from,
            child: inner_child,
            ..
        } = child.kind()
        {
            if *inner_from == to {
                return inner_child.clone();
            }
            return Term::injection(*inner_from, to, inner_child.clone()).into_evaluated();
        }
    }
    let unchanged = matches!(
        original.kind(),
        TermKind::Injection { child: orig_child, .. } if child.ptr_eq(orig_child)
    );
    if unchanged {
        original.with_evaluated()
    } else {
        Term::injection(from, to, child.clone()).into_evaluated()
    }
}

/// Sentinel dependency recorded when `symbol` was consulted for `theory` but had no candidate
/// equation: adding any equation for that head at any priority must invalidate the baseline.
fn exhausted_head_bucket(theory: TheoryKind, symbol: &Symbol) -> ConsultedBucket {
    ConsultedBucket::new(theory, symbol.id().raw(), EXHAUSTED_PRIORITY)
}

/// Fail-closed stop for equation dispatch that reached a dropped equation of `symbol` without
/// an applicable higher-priority equation.
fn halt_incomplete_head(symbol: &Symbol, ctx: &mut SimplifyContext<'_>) -> SimplifyHalt {
    ctx.polls.record_stop_with_detail(
        StopReason::Incomplete,
        format!(
            "equation dispatch on `{}` reached an unsupported axiom for this head",
            symbol.name()
        ),
    );
    SimplifyHalt::Stop(StopReason::Incomplete)
}

pub(crate) fn is_directly_bottom(term: &Term, table: &SymbolTable, depth: u8) -> bool {
    if depth > 12 || !term.is_ground() {
        return false;
    }
    match term.kind() {
        TermKind::Bottom { .. } => true,
        TermKind::Injection { child, .. } => is_directly_bottom(child, table, depth + 1),
        TermKind::Application { symbol, args } => {
            if args
                .iter()
                .any(|a| is_directly_bottom(a, table, depth + 1))
            {
                return true;
            }
            let Some(hook_id) = symbol.hook() else {
                return false;
            };
            match eval_pure_hook(hook_id, symbol, args, table) {
                HookEval::Result(res) => matches!(res.kind(), TermKind::Bottom { .. }),
                HookEval::Bottom(_) => true,
                _ => false,
            }
        }
        _ => false,
    }
}

fn contains_var_in_strict_constructor(
    var_id: u32,
    term: &Term,
    inside_ctor: bool,
    table: &SymbolTable,
) -> bool {
    if table.sort_hook_name(term.sort()).is_some() {
        return false;
    }
    match term.kind() {
        TermKind::Variable {
            id, is_set: false, ..
        } => inside_ctor && *id == var_id,
        TermKind::Application { symbol, args }
            if symbol.is_constructor() && !symbol.is_function() =>
        {
            args.iter()
                .any(|arg| contains_var_in_strict_constructor(var_id, arg, true, table))
        }
        TermKind::Injection { to, child, .. } if table.sort_hook_name(*to).is_none() => {
            contains_var_in_strict_constructor(var_id, child, inside_ctor, table)
        }
        TermKind::BuiltinList { items, .. } => items
            .iter()
            .any(|item| contains_var_in_strict_constructor(var_id, item, true, table)),
        _ => false,
    }
}

pub(crate) fn lookup_rule(rules: &[CompiledRule], id: RuleId) -> Option<&CompiledRule> {
    if let Some(rule) = rules.get(id.index())
        && rule.id == id
    {
        return Some(rule);
    }
    rules.iter().find(|rule| rule.id == id)
}

fn format_hook_stop_detail(symbol: &Symbol, hook_id: HookId, detail: &str) -> String {
    let sym_name = symbol.name();
    if let Some(desc) = descriptor(hook_id) {
        let hook_name = desc.canonical_name;
        let reason = detail
            .strip_prefix(hook_name)
            .map(|rest| rest.trim_start_matches([':', ' ']))
            .filter(|rest| !rest.is_empty())
            .unwrap_or(detail);
        format!("{sym_name} ({hook_name}): {reason}")
    } else {
        format!("{sym_name}: {detail}")
    }
}

#[cfg(test)]
mod tests {
    use kayo_hooks::lookup_hook;

    use super::{LazyKnowledge, PollTracker, Simplifier};
    use crate::native::index::{CompiledRule, RuleId, RuleIndex, RulePriority};
    use crate::native::predicate::Predicate;
    use crate::native::symbol::{DefinitionEpoch, SymbolFlags, SymbolTable};
    use crate::native::term::Term;
    use crate::request::{
        CoverageConfig, ExecutionBudget, ReadingPolicy, StopReason, SymbolicError, TheoryKind,
    };

    #[test]
    fn iterative_nested_simplification_handles_1000_deep_spine_without_stack_overflow() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(1));
        let sort_int = table.intern_sort("SortInt").id();
        let add_hook = lookup_hook("INT.add").expect("INT.add hook").id;
        let add_sym = table.intern_symbol(
            "addInt",
            &[sort_int, sort_int],
            sort_int,
            SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
            Some(add_hook),
        );
        let succ = table.intern_symbol(
            "succ",
            &[sort_int],
            sort_int,
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let zero = table.intern_symbol("zero", &[], sort_int, SymbolFlags::CONSTRUCTOR, None);
        let to_int = table.intern_symbol(
            "peanoToInt",
            &[sort_int],
            sort_int,
            SymbolFlags::FUNCTION,
            None,
        );

        let x = Term::element_variable(0, sort_int);
        let rules = [
            CompiledRule::new(
                RuleId::new(0),
                TheoryKind::Function,
                Term::application(to_int.clone(), [Term::application(zero.clone(), [])]),
                Term::int_literal(sort_int, 0_i64),
            ),
            CompiledRule::new(
                RuleId::new(1),
                TheoryKind::Function,
                Term::application(
                    to_int.clone(),
                    [Term::application(succ.clone(), [x.clone()])],
                ),
                Term::application(
                    add_sym,
                    [
                        Term::int_literal(sort_int, 1_i64),
                        Term::application(to_int.clone(), [x]),
                    ],
                ),
            ),
        ];

        let index = RuleIndex::build(&rules);
        let simplifier = Simplifier::new(&table, &rules, &index);

        let mut peano = Term::application(zero, []);
        for _ in 0..1_000 {
            peano = Term::application(succ.clone(), [peano]);
        }
        let outcome = simplifier
            .simplify_term(
                &Term::application(to_int, [peano]),
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                CoverageConfig::rule_hits_only(),
            )
            .expect("simplification succeeds");

        assert_eq!(outcome.stop_reason, StopReason::Finished);
        assert_eq!(outcome.state.term, Term::int_literal(sort_int, 1_000_i64));
        assert_eq!(outcome.hit_rules, vec![0, 1]);
    }

    #[test]
    fn pure_hooks_evaluate_ground_terms_and_preserve_symbolic_terms() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(2));
        let sort_int = table.intern_sort("SortInt").id();
        let sort_bool = table.intern_sort("SortBool").id();
        let sort_string = table.intern_sort("SortString").id();

        let int_add = table.intern_symbol(
            "addInt",
            &[sort_int, sort_int],
            sort_int,
            SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
            Some(lookup_hook("INT.add").expect("INT.add").id),
        );
        let bool_and_sym = table.intern_symbol(
            "andBool",
            &[sort_bool, sort_bool],
            sort_bool,
            SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
            Some(lookup_hook("BOOL.and").expect("BOOL.and").id),
        );
        let str_concat = table.intern_symbol(
            "concatString",
            &[sort_string, sort_string],
            sort_string,
            SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
            Some(lookup_hook("STRING.concat").expect("STRING.concat").id),
        );

        let index = RuleIndex::empty();
        let simplifier = Simplifier::new(&table, &[], &index);
        let run = |term: &Term| {
            simplifier
                .simplify_term(
                    term,
                    ReadingPolicy::strict(),
                    ExecutionBudget::unbounded(),
                    CoverageConfig::default(),
                )
                .expect("strict simplification succeeds")
                .state
                .term
        };

        let sum = Term::application(
            int_add.clone(),
            [
                Term::int_literal(sort_int, 19_i64),
                Term::int_literal(sort_int, 23_i64),
            ],
        );
        assert_eq!(run(&sum), Term::int_literal(sort_int, 42_i64));

        let conj = Term::application(
            bool_and_sym.clone(),
            [
                Term::bool_literal(sort_bool, true),
                Term::bool_literal(sort_bool, false),
            ],
        );
        assert_eq!(run(&conj), Term::bool_literal(sort_bool, false));

        let joined = Term::application(
            str_concat,
            [
                Term::string_literal(sort_string, "kayo-"),
                Term::string_literal(sort_string, "native"),
            ],
        );
        assert_eq!(run(&joined), Term::string_literal(sort_string, "kayo-native"));

        let sym_add = Term::application(
            int_add,
            [
                Term::element_variable(0, sort_int),
                Term::int_literal(sort_int, 23_i64),
            ],
        );
        let sym_add_res = run(&sym_add);
        assert!(!sym_add_res.is_ground());
        assert!(sym_add_res.is_evaluated());
        assert_eq!(sym_add_res, sym_add);

        let sym_conj = Term::application(
            bool_and_sym,
            [
                Term::element_variable(1, sort_bool),
                Term::bool_literal(sort_bool, false),
            ],
        );
        assert_eq!(run(&sym_conj), sym_conj);

        let rejected = simplifier.simplify_term(
            &sum,
            ReadingPolicy::permissive(),
            ExecutionBudget::unbounded(),
            CoverageConfig::default(),
        );
        assert!(matches!(rejected, Err(SymbolicError::InvalidRequest(_))));
    }

    #[test]
    fn priority_owise_ordering_symbolic_soundness_and_exact_poll_limit() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(3));
        let sort_int = table.intern_sort("SortInt").id();
        let classify = table.intern_symbol(
            "classify",
            &[sort_int],
            sort_int,
            SymbolFlags::FUNCTION,
            None,
        );
        let loop_fn = table.intern_symbol(
            "spin",
            &[sort_int],
            sort_int,
            SymbolFlags::FUNCTION,
            None,
        );

        let x = Term::element_variable(0, sort_int);
        let rules = [
            CompiledRule::new(
                RuleId::new(0),
                TheoryKind::Function,
                Term::application(classify.clone(), [Term::int_literal(sort_int, 0_i64)]),
                Term::int_literal(sort_int, 100_i64),
            )
            .with_priority(RulePriority::new(10)),
            CompiledRule::new(
                RuleId::new(1),
                TheoryKind::Function,
                Term::application(classify.clone(), [x.clone()]),
                Term::int_literal(sort_int, 200_i64),
            )
            .with_otherwise(true),
            CompiledRule::new(
                RuleId::new(2),
                TheoryKind::Function,
                Term::application(loop_fn.clone(), [x.clone()]),
                Term::application(loop_fn.clone(), [x.clone()]),
            ),
        ];
        let index = RuleIndex::build(&rules);
        let simplifier = Simplifier::new(&table, &rules, &index);

        let out0 = simplifier
            .simplify_term(
                &Term::application(classify.clone(), [Term::int_literal(sort_int, 0_i64)]),
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                CoverageConfig::pruning_summary(),
            )
            .expect("classify(0)");
        assert_eq!(out0.state.term, Term::int_literal(sort_int, 100_i64));
        assert_eq!(out0.hit_rules, vec![0]);

        let out5 = simplifier
            .simplify_term(
                &Term::application(classify.clone(), [Term::int_literal(sort_int, 5_i64)]),
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                CoverageConfig::pruning_summary(),
            )
            .expect("classify(5)");
        assert_eq!(out5.state.term, Term::int_literal(sort_int, 200_i64));
        assert_eq!(out5.hit_rules, vec![1]);

        let c_sym = Term::application(classify, [x]);
        let out_sym = simplifier
            .simplify_term(
                &c_sym,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                CoverageConfig::default(),
            )
            .expect("classify(X)");
        assert_eq!(out_sym.state.term, c_sym);

        let spin0 = Term::application(loop_fn, [Term::int_literal(sort_int, 0_i64)]);
        let out_limit = simplifier
            .simplify_term(
                &spin0,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded().with_max_polls(17),
                CoverageConfig::default(),
            )
            .expect("spin(0) stops at poll limit");
        assert_eq!(out_limit.stop_reason, StopReason::PollLimit);
        assert_eq!(out_limit.polls, 17);

        let mut lazy = LazyKnowledge::new(Predicate::equals(
            Term::element_variable(0, sort_int),
            Term::int_literal(sort_int, 1_i64),
        ));
        assert!(!lazy.is_materialized());
        let _ = lazy.check_predicate(&Predicate::truth());
        assert!(!lazy.is_materialized());

        let mut tracker = PollTracker::new(ExecutionBudget::unbounded().with_max_polls(3));
        assert!(tracker.poll().is_ok());
        assert!(tracker.poll().is_ok());
        assert!(tracker.poll().is_ok());
        assert_eq!(tracker.poll(), Err(StopReason::PollLimit));
        assert_eq!(tracker.polls(), 3);
        assert!(tracker.charge_polls(0).is_ok());

        let mut bulk = PollTracker::new(ExecutionBudget::unbounded().with_max_polls(50));
        assert_eq!(bulk.charge_polls(101), Err(StopReason::PollLimit));
        assert_eq!(bulk.polls(), 0);
        assert_eq!(bulk.stop_reason(), Some(StopReason::PollLimit));
    }

    #[test]
    fn proportional_hook_polls_bound_large_set_work_and_skip_small_sets() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(4));
        let sort_int = table.intern_sort("SortInt").id();
        let sort_kitem = table.intern_sort("SortKItem").id();
        let sort_set = table.intern_sort("SortSet").id();
        let set_concat = table.intern_symbol(
            "concatSet",
            &[sort_set, sort_set],
            sort_set,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("SET.concat").expect("SET.concat").id),
        );

        let index = RuleIndex::empty();
        let simplifier = Simplifier::new(&table, &[], &index);
        let inj_int = |n: i64| Term::injection(sort_int, sort_kitem, Term::int_literal(sort_int, n));

        let large_set = Term::builtin_set(sort_set, (0_i64..1_600).map(inj_int).collect::<Vec<_>>());
        let singleton = Term::builtin_set(sort_set, [inj_int(1_600)]);
        let large_concat = Term::application(set_concat.clone(), [large_set, singleton]);

        let unbounded = simplifier
            .simplify_term(
                &large_concat,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                CoverageConfig::default(),
            )
            .expect("large SET.concat succeeds when unbounded");
        assert_eq!(unbounded.stop_reason, StopReason::Finished);
        assert!(unbounded.polls >= 100);
        assert_eq!(unbounded.polls, 101);

        let tight = simplifier
            .simplify_term(
                &large_concat,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded().with_max_polls(50),
                CoverageConfig::default(),
            )
            .expect("tight budget returns PollLimit outcome");
        assert_eq!(tight.stop_reason, StopReason::PollLimit);

        let small_a = Term::builtin_set(sort_set, (0_i64..10).map(inj_int).collect::<Vec<_>>());
        let small_b = Term::builtin_set(sort_set, (10_i64..15).map(inj_int).collect::<Vec<_>>());
        let small_out = simplifier
            .simplify_term(
                &Term::application(set_concat, [small_a, small_b]),
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                CoverageConfig::default(),
            )
            .expect("small SET.concat succeeds");
        assert_eq!(small_out.stop_reason, StopReason::Finished);
        assert_eq!(small_out.polls, 1);
    }

    #[test]
    fn proportional_hook_polls_bound_large_string_work_and_skip_short_strings() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(5));
        let sort_string = table.intern_sort("SortString").id();
        let str_concat = table.intern_symbol(
            "concatString",
            &[sort_string, sort_string],
            sort_string,
            SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
            Some(lookup_hook("STRING.concat").expect("STRING.concat").id),
        );

        let index = RuleIndex::empty();
        let simplifier = Simplifier::new(&table, &[], &index);

        let large_concat = Term::application(
            str_concat.clone(),
            [
                Term::string_literal(sort_string, "a".repeat(3_200)),
                Term::string_literal(sort_string, "b".repeat(3_200)),
            ],
        );
        let unbounded = simplifier
            .simplify_term(
                &large_concat,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                CoverageConfig::default(),
            )
            .expect("large STRING.concat succeeds when unbounded");
        assert_eq!(unbounded.stop_reason, StopReason::Finished);
        assert!(unbounded.polls >= 100);
        assert_eq!(unbounded.polls, 101);

        let tight = simplifier
            .simplify_term(
                &large_concat,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded().with_max_polls(50),
                CoverageConfig::default(),
            )
            .expect("tight budget stops large STRING.concat");
        assert_eq!(tight.stop_reason, StopReason::PollLimit);

        let short_out = simplifier
            .simplify_term(
                &Term::application(
                    str_concat,
                    [
                        Term::string_literal(sort_string, "a".repeat(31)),
                        Term::string_literal(sort_string, "b".repeat(32)),
                    ],
                ),
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                CoverageConfig::default(),
            )
            .expect("short STRING.concat succeeds");
        assert_eq!(short_out.stop_reason, StopReason::Finished);
        assert_eq!(short_out.polls, 1);
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "end-to-end poll profile verification across hooks, equations, short-circuit, rewrites, and truncation"
    )]
    fn poll_profile_attributes_exact_total_distinct_args_inclusive_and_zero_drift() {
        use std::sync::Arc;

        use kayo_kore::digest_bytes;

        use crate::native::predicate::PatternState;
        use crate::native::rewrite::{NativeTheory, RewriteEngine};

        let mut table = SymbolTable::new(DefinitionEpoch::new(10));
        let sort_int = table.intern_sort("SortInt").id();
        let sort_bool = table.intern_sort("SortBool").id();
        let sort_cfg = table.intern_sort("SortCfg").id();

        let add_sym = table.intern_symbol(
            "addInt",
            &[sort_int, sort_int],
            sort_int,
            SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
            Some(lookup_hook("INT.add").expect("INT.add").id),
        );
        let and_then = table.intern_symbol(
            "andThenBool",
            &[sort_bool, sort_bool],
            sort_bool,
            SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
            Some(lookup_hook("BOOL.andThen").expect("BOOL.andThen").id),
        );
        let helper = table.intern_symbol(
            "doubleVal",
            &[sort_int],
            sort_int,
            SymbolFlags::FUNCTION,
            None,
        );
        let sum_four = table.intern_symbol(
            "sumFour",
            &[sort_int, sort_int],
            sort_int,
            SymbolFlags::FUNCTION,
            None,
        );
        let state_ctor = table.intern_symbol(
            "cfg",
            &[sort_int, sort_bool],
            sort_cfg,
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let done_ctor = table.intern_symbol(
            "done",
            &[sort_int],
            sort_cfg,
            SymbolFlags::CONSTRUCTOR,
            None,
        );

        let x = Term::element_variable(0, sort_int);
        let y = Term::element_variable(1, sort_int);

        let rules = vec![
            CompiledRule::new(
                RuleId::new(0),
                TheoryKind::Function,
                Term::application(helper.clone(), [x.clone()]),
                Term::application(add_sym.clone(), [x.clone(), x.clone()]),
            )
            .with_label(Some(Arc::from("rule-double-val"))),
            CompiledRule::new(
                RuleId::new(1),
                TheoryKind::Function,
                Term::application(sum_four.clone(), [x.clone(), y.clone()]),
                Term::application(
                    add_sym.clone(),
                    [
                        Term::application(
                            add_sym.clone(),
                            [
                                Term::application(helper.clone(), [x.clone()]),
                                Term::application(helper.clone(), [x.clone()]),
                            ],
                        ),
                        Term::application(
                            add_sym.clone(),
                            [
                                Term::application(helper.clone(), [x.clone()]),
                                Term::application(helper.clone(), [y.clone()]),
                            ],
                        ),
                    ],
                ),
            )
            .with_label(Some(Arc::from("rule-sum-four"))),
            CompiledRule::new(
                RuleId::new(2),
                TheoryKind::Rewrite,
                Term::application(state_ctor.clone(), [x.clone(), Term::bool_literal(sort_bool, false)]),
                Term::application(done_ctor.clone(), [x.clone()]),
            )
            .with_label(Some(Arc::from("rule-finish-cfg"))),
        ];

        let theory = Arc::new(NativeTheory::new(
            Arc::new(table),
            rules,
            digest_bytes(b"poll-profile-test"),
        ));
        let engine = RewriteEngine::new(theory);

        let init = PatternState::from_term(Term::application(
            state_ctor,
            [
                Term::application(
                    sum_four,
                    [Term::int_literal(sort_int, 3_i64), Term::int_literal(sort_int, 5_i64)],
                ),
                Term::application(
                    and_then,
                    [
                        Term::bool_literal(sort_bool, false),
                        Term::bool_literal(sort_bool, true),
                    ],
                ),
            ],
        ));

        let unprofiled = engine
            .execute_single_path(
                init.clone(),
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                CoverageConfig::rule_hits_only(),
            )
            .expect("unprofiled run succeeds");
        let profiled = engine
            .execute_single_path(
                init.clone(),
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                CoverageConfig::rule_hits_only().with_profile_polls(true),
            )
            .expect("profiled run succeeds");

        assert_eq!(unprofiled.stop_reason, StopReason::Finished);
        assert_eq!(profiled.stop_reason, unprofiled.stop_reason);
        assert_eq!(profiled.states, unprofiled.states);
        assert_eq!(profiled.steps, unprofiled.steps);
        assert_eq!(profiled.polls, unprofiled.polls);
        assert_eq!(
            profiled.states[0].term,
            Term::application(done_ctor, [Term::int_literal(sort_int, 28_i64)])
        );

        let profile = profiled
            .trace
            .expect("trace present")
            .poll_profile
            .expect("poll_profile present");
        assert_eq!(profile.total_polls, profiled.polls);

        let excl_sum: u64 = profile.symbols.iter().map(|s| s.exclusive_polls).sum();
        let overhead_sum: u64 = profile.overhead.values().sum();
        assert_eq!(
            excl_sum + overhead_sum,
            profile.total_polls,
            "exclusive + overhead must equal total_polls exactly"
        );
        assert_eq!(profile.overhead.get("rewrite_try").copied(), Some(1));
        assert_eq!(
            profile.overhead.get("shortcircuit_or_exthook").copied(),
            Some(1)
        );

        let helper_row = profile
            .symbols
            .iter()
            .find(|s| s.symbol == "doubleVal")
            .expect("doubleVal present");
        assert_eq!(helper_row.calls, 4);
        assert_eq!(helper_row.distinct_args, 2);
        assert_eq!(helper_row.rule_polls, 4);
        assert_eq!(helper_row.hook_polls, 0);
        assert_eq!(helper_row.fired, 4);
        assert_eq!(helper_row.exclusive_polls, 4);
        assert_eq!(helper_row.inclusive_polls, 8);

        let sum_row = profile
            .symbols
            .iter()
            .find(|s| s.symbol == "sumFour")
            .expect("sumFour present");
        assert_eq!(sum_row.calls, 1);
        assert_eq!(sum_row.distinct_args, 1);
        assert_eq!(sum_row.exclusive_polls, 1);
        assert_eq!(sum_row.inclusive_polls, 12);

        let r0 = profile
            .rules
            .iter()
            .find(|r| r.rule_id == 0)
            .expect("rule 0 present");
        assert_eq!(r0.label.as_deref(), Some("rule-double-val"));
        assert_eq!(r0.calls, 4);
        assert_eq!(r0.fired, 4);
        assert_eq!(r0.exclusive_polls, 4);
        assert_eq!(r0.inclusive_polls, 8);

        // Truncated run (PollLimit) must still satisfy exact sum invariant.
        let truncated = engine
            .execute_single_path(
                init,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded().with_max_polls(5),
                CoverageConfig::default().with_profile_polls(true),
            )
            .expect("truncated run succeeds");
        assert_eq!(truncated.stop_reason, StopReason::PollLimit);
        let tprof = truncated
            .trace
            .expect("truncated trace")
            .poll_profile
            .expect("truncated profile");
        let t_excl: u64 = tprof.symbols.iter().map(|s| s.exclusive_polls).sum();
        let t_over: u64 = tprof.overhead.values().sum();
        assert_eq!(t_excl + t_over, tprof.total_polls);
        assert_eq!(tprof.total_polls, truncated.polls);
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "verifies HostRefused, MemoryLimit, symbolic preservation, and domain errors across hooks and matcher"
    )]
    fn host_refused_and_memory_limit_halt_cleanly_while_preserving_symbolic_and_domain_errors() {
        use crate::native::symbol::CollectionRole;

        let mut table = SymbolTable::new(DefinitionEpoch::new(11));
        let sort_int = table.intern_sort("SortInt").id();
        let sort_kitem = table.intern_sort("SortKItem").id();
        let sort_list = table.intern_sort("SortList").id();
        let sort_bytes = table.intern_sort("SortBytes").id();
        let sort_endian = table.intern_sort("SortEndianness").id();

        let list_unit = table.intern_symbol(
            "Lbl'Stop'List",
            &[],
            sort_list,
            SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
            Some(lookup_hook("LIST.unit").expect("LIST.unit").id),
        );
        let list_elem = table.intern_symbol(
            "LblListItem",
            &[sort_kitem],
            sort_list,
            SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
            Some(lookup_hook("LIST.element").expect("LIST.element").id),
        );
        let list_concat = table.intern_symbol(
            "Lbl'Unds'List'Unds'",
            &[sort_list, sort_list],
            sort_list,
            SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
            Some(lookup_hook("LIST.concat").expect("LIST.concat").id),
        );
        table.register_collection_role(list_unit.id(), CollectionRole::ListUnit(sort_list));
        table.register_collection_role(list_elem.id(), CollectionRole::ListElement(sort_list));
        table.register_collection_role(list_concat.id(), CollectionRole::ListConcat(sort_list));
        let list_make = table.intern_symbol(
            "LblmakeList",
            &[sort_int, sort_kitem],
            sort_list,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("LIST.make").expect("LIST.make").id),
        );
        let int_pow = table.intern_symbol(
            "LblpowInt",
            &[sort_int, sort_int],
            sort_int,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("INT.pow").expect("INT.pow").id),
        );
        let bytes_pad = table.intern_symbol(
            "LblpadLeftBytes",
            &[sort_bytes, sort_int, sort_int],
            sort_bytes,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("BYTES.padLeft").expect("BYTES.padLeft").id),
        );
        let bytes_int2bytes = table.intern_symbol(
            "Lblint2bytes",
            &[sort_int, sort_int, sort_endian],
            sort_bytes,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("BYTES.int2bytes").expect("BYTES.int2bytes").id),
        );
        let big_endian = table.intern_symbol(
            "LblbigEndianBytes",
            &[],
            sort_endian,
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let consume = table.intern_symbol(
            "LblconsumeList",
            &[sort_list],
            sort_int,
            SymbolFlags::FUNCTION,
            None,
        );

        let x_item = Term::element_variable(0, sort_kitem);
        let rest_list = Term::element_variable(1, sort_list);
        let rules = [
            CompiledRule::new(
                RuleId::new(0),
                TheoryKind::Function,
                Term::application(consume.clone(), [Term::application(list_unit, [])]),
                Term::int_literal(sort_int, 0_i64),
            ),
            CompiledRule::new(
                RuleId::new(1),
                TheoryKind::Function,
                Term::application(
                    consume.clone(),
                    [Term::application(
                        list_concat,
                        [Term::application(list_elem, [x_item]), rest_list.clone()],
                    )],
                ),
                Term::application(consume.clone(), [rest_list]),
            ),
        ];
        let index = RuleIndex::build(&rules);
        let simplifier = Simplifier::new(&table, &rules, &index);
        let elem = Term::injection(sort_int, sort_kitem, Term::int_literal(sort_int, 7_i64));

        // 1. Concrete count exceeding MAX_LIST_MAKE_LEN -> StopReason::HostRefused.
        let huge_make = Term::application(
            list_make.clone(),
            [Term::int_literal(sort_int, 2_147_483_648_i64), elem.clone()],
        );
        let huge_out = simplifier
            .simplify_term(
                &huge_make,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                CoverageConfig::default(),
            )
            .expect("host refused returns clean outcome");
        assert_eq!(huge_out.stop_reason, StopReason::HostRefused);
        assert!(
            huge_out
                .stop_detail
                .as_deref()
                .is_some_and(|d| d.contains("LblmakeList") && d.contains("LIST.make")),
            "unexpected detail: {:?}",
            huge_out.stop_detail
        );

        // 2. Concrete INT.pow / BYTES.padLeft / BYTES.int2bytes overflow -> StopReason::HostRefused.
        let huge_pow = Term::application(
            int_pow,
            [
                Term::int_literal(sort_int, 2_i64),
                Term::int_literal(sort_int, 100_000_000_i64),
            ],
        );
        let pow_out = simplifier
            .simplify_term(
                &huge_pow,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                CoverageConfig::default(),
            )
            .expect("pow host refused");
        assert_eq!(pow_out.stop_reason, StopReason::HostRefused);
        assert!(
            pow_out
                .stop_detail
                .as_deref()
                .is_some_and(|d| d.contains("LblpowInt") && d.contains("INT.pow")),
            "unexpected detail: {:?}",
            pow_out.stop_detail
        );

        let huge_pad = Term::application(
            bytes_pad,
            [
                Term::bytes_literal(sort_bytes, Vec::new()),
                Term::int_literal(sort_int, 100_000_000_i64),
                Term::int_literal(sort_int, 0_i64),
            ],
        );
        let pad_out = simplifier
            .simplify_term(
                &huge_pad,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                CoverageConfig::default(),
            )
            .expect("padLeft host refused");
        assert_eq!(pad_out.stop_reason, StopReason::HostRefused);
        assert!(
            pad_out
                .stop_detail
                .as_deref()
                .is_some_and(|d| d.contains("LblpadLeftBytes") && d.contains("BYTES.padLeft")),
            "unexpected detail: {:?}",
            pad_out.stop_detail
        );

        let huge_i2b = Term::application(
            bytes_int2bytes,
            [
                Term::int_literal(sort_int, 100_000_000_i64),
                Term::int_literal(sort_int, 1_i64),
                Term::application(big_endian, []),
            ],
        );
        let i2b_out = simplifier
            .simplify_term(
                &huge_i2b,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                CoverageConfig::default(),
            )
            .expect("int2bytes host refused");
        assert_eq!(i2b_out.stop_reason, StopReason::HostRefused);
        assert!(
            i2b_out
                .stop_detail
                .as_deref()
                .is_some_and(|d| d.contains("Lblint2bytes") && d.contains("BYTES.int2bytes")),
            "unexpected detail: {:?}",
            i2b_out.stop_detail
        );

        // 3. Symbolic LIST.make(X, V) stays HookEval::Symbolic (Finishes, unreduced).
        let sym_make = Term::application(
            list_make.clone(),
            [Term::element_variable(9, sort_int), elem.clone()],
        );
        let sym_out = simplifier
            .simplify_term(
                &sym_make,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                CoverageConfig::default(),
            )
            .expect("symbolic LIST.make succeeds");
        assert_eq!(sym_out.stop_reason, StopReason::Finished);
        assert_eq!(sym_out.state.term, sym_make);

        // 4. Negative LIST.make(-1, V) still returns \bottom.
        let neg_make = Term::application(
            list_make.clone(),
            [Term::int_literal(sort_int, -1_i64), elem.clone()],
        );
        let neg_out = simplifier
            .simplify_term(
                &neg_make,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                CoverageConfig::default(),
            )
            .expect("negative LIST.make returns bottom");
        assert_eq!(neg_out.stop_reason, StopReason::Finished);
        assert_eq!(neg_out.state.term, Term::bottom(sort_list));

        // 5. LIST.make(50_000, V) exceeding tight max_memory_bytes -> StopReason::MemoryLimit.
        let big_make = Term::application(
            list_make.clone(),
            [Term::int_literal(sort_int, 50_000_i64), elem.clone()],
        );
        let mem_out = simplifier
            .simplify_term(
                &big_make,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded().with_max_memory_bytes(64 * 1024),
                CoverageConfig::default(),
            )
            .expect("memory-bounded LIST.make returns MemoryLimit");
        assert_eq!(mem_out.stop_reason, StopReason::MemoryLimit);
        assert!(
            mem_out
                .stop_detail
                .as_deref()
                .is_some_and(|d| d.contains("LblmakeList") && d.contains("LIST.make")),
            "unexpected detail: {:?}",
            mem_out.stop_detail
        );

        // 6. Quadratic list-slicing recursion hits MemoryLimit under tight max_memory_bytes.
        let slice_term = Term::application(
            consume,
            [Term::application(
                list_make,
                [Term::int_literal(sort_int, 2_000_i64), elem],
            )],
        );
        let slice_out = simplifier
            .simplify_term(
                &slice_term,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded().with_max_memory_bytes(256 * 1024),
                CoverageConfig::default(),
            )
            .expect("quadratic list slicing hits MemoryLimit cleanly");
        assert_eq!(slice_out.stop_reason, StopReason::MemoryLimit);
        assert!(slice_out.stop_detail.is_some());
    }

    #[test]
    fn point_query_collection_hooks_charge_constant_polls_at_n50_and_n400() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(12));
        let sort_int = table.intern_sort("SortInt").id();
        let sort_bool = table.intern_sort("SortBool").id();
        let sort_kitem = table.intern_sort("SortKItem").id();
        let sort_map = table.intern_sort("SortMap").id();
        let sort_set = table.intern_sort("SortSet").id();
        let sort_list = table.intern_sort("SortList").id();

        let map_lookup_default = table.intern_symbol(
            "LblMap'Coln'lookupOrDefault",
            &[sort_map, sort_kitem, sort_kitem],
            sort_kitem,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("MAP.lookupOrDefault").expect("MAP.lookupOrDefault").id),
        );
        let map_lookup = table.intern_symbol(
            "LblMap'Coln'lookup",
            &[sort_map, sort_kitem],
            sort_kitem,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("MAP.lookup").expect("MAP.lookup").id),
        );
        let map_in_keys = table.intern_symbol(
            "Lbl'Unds'in'Unds'keys'LParUndsRPar'_MAP_Bool_KItem_Map",
            &[sort_kitem, sort_map],
            sort_bool,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("MAP.in_keys").expect("MAP.in_keys").id),
        );
        let set_in = table.intern_symbol(
            "LblSet'Coln'in",
            &[sort_kitem, sort_set],
            sort_bool,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("SET.in").expect("SET.in").id),
        );
        let list_get = table.intern_symbol(
            "LblList'Coln'get",
            &[sort_list, sort_int],
            sort_kitem,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("LIST.get").expect("LIST.get").id),
        );

        let index = RuleIndex::empty();
        let simplifier = Simplifier::new(&table, &[], &index);
        let inj_int = |n: i64| Term::injection(sort_int, sort_kitem, Term::int_literal(sort_int, n));

        for size in [50_i64, 400_i64] {
            let map = Term::builtin_map(
                sort_map,
                (0..size).map(|i| (inj_int(i), inj_int(i + 1))).collect::<Vec<_>>(),
            );
            let set = Term::builtin_set(sort_set, (0..size).map(inj_int).collect::<Vec<_>>());
            let list = Term::builtin_list(sort_list, (0..size).map(inj_int).collect::<Vec<_>>());

            for term in [
                Term::application(
                    map_lookup_default.clone(),
                    [map.clone(), inj_int(size / 2), inj_int(-1)],
                ),
                Term::application(
                    map_lookup_default.clone(),
                    [map.clone(), inj_int(size + 99), inj_int(-1)],
                ),
                Term::application(map_lookup.clone(), [map.clone(), inj_int(size / 2)]),
                Term::application(map_in_keys.clone(), [inj_int(size / 2), map]),
                Term::application(set_in.clone(), [inj_int(size / 2), set]),
                Term::application(list_get.clone(), [list, Term::int_literal(sort_int, size / 2)]),
            ] {
                let out = simplifier
                    .simplify_term(
                        &term,
                        ReadingPolicy::strict(),
                        ExecutionBudget::unbounded(),
                        CoverageConfig::default(),
                    )
                    .expect("point query succeeds");
                assert_eq!(out.stop_reason, StopReason::Finished);
                assert_eq!(out.polls, 1, "expected 1 poll at N={size} for {term:?}");
            }
        }
    }

    #[test]
    fn shared_tree_16_dag_memo_avoids_exponential_blowup_and_replays_polls() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(77));
        let sort_s = table.intern_sort("SortS").id();
        let leaf = table.intern_symbol("leaf", &[], sort_s, SymbolFlags::FUNCTION, None);
        let done = table.intern_symbol("done", &[], sort_s, SymbolFlags::CONSTRUCTOR, None);
        let pair = table.intern_symbol(
            "pair",
            &[sort_s, sort_s],
            sort_s,
            SymbolFlags::CONSTRUCTOR,
            None,
        );

        let r_leaf = CompiledRule::new(
            RuleId::new(0),
            TheoryKind::Function,
            Term::application(leaf.clone(), []),
            Term::application(done.clone(), []),
        );
        let rules = [r_leaf];
        let index = RuleIndex::build(&rules);
        let simplifier = Simplifier::new(&table, &rules, &index);

        // Build a 16-deep shared DAG (2^16 = 65,536 leaves, only 17 distinct Arc nodes).
        let mut dag = Term::application(leaf, []);
        for _ in 0..16 {
            dag = Term::application(pair.clone(), [dag.clone(), dag]);
        }

        let started = std::time::Instant::now();
        let out = simplifier
            .simplify_term(
                &dag,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                CoverageConfig::default(),
            )
            .expect("shared-tree-16 simplifies cleanly");
        let elapsed = started.elapsed();

        assert_eq!(out.stop_reason, StopReason::Finished);
        assert!(
            elapsed.as_millis() < 50,
            "shared-tree-16 must simplify in < 50 ms (got {elapsed:?})"
        );
        // Exact poll replay: 2^16 = 65,536 logical leaf evaluations replayed in O(16) actual work!
        assert_eq!(out.polls, 65_536);

        // Tight poll budget must still halt deterministically with PollLimit.
        let capped = simplifier
            .simplify_term(
                &dag,
                ReadingPolicy::strict(),
                ExecutionBudget {
                    max_polls: Some(100),
                    ..ExecutionBudget::unbounded()
                },
                CoverageConfig::default(),
            )
            .expect("capped run succeeds");
        assert_eq!(capped.stop_reason, StopReason::PollLimit);
    }

    #[test]
    fn simplify_builtin_map_and_set_collapse_duplicates_and_preserve_persistent_btree() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(78));
        let sort_int = table.intern_sort("SortInt").id();
        let sort_kitem = table.intern_sort("SortKItem").id();
        let sort_bool = table.intern_sort("SortBool").id();
        let sort_map = table.intern_sort("SortMap").id();
        let sort_set = table.intern_sort("SortSet").id();

        let mk_one = table.intern_symbol("mkOne", &[], sort_int, SymbolFlags::FUNCTION, None);
        let mk_two = table.intern_symbol("mkTwo", &[], sort_int, SymbolFlags::FUNCTION, None);
        let map_in_keys = table.intern_symbol(
            "LblMapInKeys",
            &[sort_kitem, sort_map],
            sort_bool,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("MAP.in_keys").expect("MAP.in_keys").id),
        );

        let rules = [
            CompiledRule::new(
                RuleId::new(0),
                TheoryKind::Function,
                Term::application(mk_one.clone(), []),
                Term::int_literal(sort_int, 1),
            ),
            CompiledRule::new(
                RuleId::new(1),
                TheoryKind::Function,
                Term::application(mk_two.clone(), []),
                Term::int_literal(sort_int, 2),
            ),
        ];
        let index = RuleIndex::build(&rules);
        let simplifier = Simplifier::new(&table, &rules, &index);
        let inj = |t: Term| Term::injection(sort_int, sort_kitem, t);
        let k1_uneval = inj(Term::application(mk_one, []));
        let k2_uneval = inj(Term::application(mk_two, []));
        let k1_lit = inj(Term::int_literal(sort_int, 1));
        let val = inj(Term::int_literal(sort_int, 99));

        // 1. Duplicate keys after simplification collapse to Bottom for both BuiltinMap and BuiltinSet.
        let dup_map = Term::builtin_map(
            sort_map,
            vec![(k1_lit.clone(), val.clone()), (k1_uneval.clone(), val.clone())],
        );
        let out_dup_map = simplifier
            .simplify_term(
                &dup_map,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                CoverageConfig::default(),
            )
            .expect("dup map simplifies");
        assert!(
            matches!(out_dup_map.state.term.kind(), super::TermKind::Bottom { .. }),
            "duplicate keys after BuiltinMap simplification must collapse to Bottom, got {:?}",
            out_dup_map.state.term
        );

        let dup_set = Term::builtin_set(sort_set, vec![k1_lit.clone(), k1_uneval]);
        let out_dup_set = simplifier
            .simplify_term(
                &dup_set,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                CoverageConfig::default(),
            )
            .expect("dup set simplifies");
        assert!(
            matches!(out_dup_set.state.term.kind(), super::TermKind::Bottom { .. }),
            "duplicate elements after BuiltinSet simplification must collapse to Bottom, got {:?}",
            out_dup_set.state.term
        );

        // 2. Distinct canonical keys rebuild as validated PersistentMap preserving IS_CEIL_FREE so MAP.in_keys evaluates.
        let ok_map = Term::builtin_map(
            sort_map,
            vec![(k1_lit.clone(), val.clone()), (k2_uneval, val)],
        );
        let query = Term::application(map_in_keys, [k1_lit, ok_map]);
        let out_query = simplifier
            .simplify_term(
                &query,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                CoverageConfig::default(),
            )
            .expect("in_keys query simplifies");
        assert_eq!(out_query.state.term, Term::bool_literal(sort_bool, true));
    }

    #[test]
    fn knowledge_restore_discards_candidate_guards_and_never_reuses_an_epoch() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(40));
        let sort_int = table.intern_sort("SortInt").id();
        let fact = |id: u32, value: i64| {
            Predicate::equals(
                Term::element_variable(id, sort_int),
                Term::int_literal(sort_int, value),
            )
        };
        let base = fact(0, 1);
        let mut knowledge = LazyKnowledge::new(base.clone());
        let base_epoch = knowledge.epoch();

        let checkpoint = knowledge.checkpoint();
        assert!(knowledge.conjoined_since(&checkpoint).is_true());
        knowledge.conjoin(fact(1, 2));
        let candidate_epoch = knowledge.epoch();
        assert_ne!(candidate_epoch, base_epoch);
        assert_eq!(knowledge.conjoined_since(&checkpoint), fact(1, 2));

        knowledge.restore(&checkpoint);
        assert_eq!(knowledge.path_condition(), &base);
        assert_eq!(knowledge.epoch(), base_epoch);
        assert!(knowledge.conjoined_since(&checkpoint).is_true());

        knowledge.conjoin(fact(2, 3));
        assert_ne!(
            knowledge.epoch(),
            candidate_epoch,
            "a different path condition must not reuse the discarded candidate's memo epoch"
        );
        assert_ne!(knowledge.epoch(), base_epoch);
    }

    #[test]
    fn head_without_equation_bucket_records_exhausted_sentinel() {
        use crate::native::index::EXHAUSTED_PRIORITY;
        use crate::request::ConsultedBucket;

        let mut table = SymbolTable::new(DefinitionEpoch::new(41));
        let sort_int = table.intern_sort("SortInt").id();
        let f = table.intern_symbol("f", &[sort_int], sort_int, SymbolFlags::FUNCTION, None);
        let index = RuleIndex::build(&[]);
        let simplifier = Simplifier::new(&table, &[], &index);
        let coverage = CoverageConfig {
            track_rule_hits: true,
            track_consulted_buckets: true,
            retain_trace: false,
            profile_polls: false,
        };
        let outcome = simplifier
            .simplify_term(
                &Term::application(f.clone(), [Term::int_literal(sort_int, 1_i64)]),
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                coverage,
            )
            .expect("simplification succeeds");
        assert_eq!(outcome.stop_reason, StopReason::Finished);
        assert!(
            outcome.consulted_buckets.contains(&ConsultedBucket::new(
                TheoryKind::Function,
                f.id().raw(),
                EXHAUSTED_PRIORITY
            )),
            "a head with no function bucket must still record its exhausted dependency: {:?}",
            outcome.consulted_buckets
        );
    }

    #[test]
    fn incomplete_head_halts_instead_of_firing_owise_past_a_dropped_equation() {
        use std::sync::Arc;

        use rustc_hash::FxHashMap;

        let mut table = SymbolTable::new(DefinitionEpoch::new(42));
        let sort_s = table.intern_sort("SortS").id();
        let ctor = |table: &mut SymbolTable, name: &str| {
            Term::application(
                table.intern_symbol(name, &[], sort_s, SymbolFlags::CONSTRUCTOR, None),
                [],
            )
        };
        let (a, b, c, d) = (
            ctor(&mut table, "a"),
            ctor(&mut table, "b"),
            ctor(&mut table, "c"),
            ctor(&mut table, "d"),
        );
        let f = table.intern_symbol("f", &[sort_s], sort_s, SymbolFlags::FUNCTION, None);
        let rules = [
            CompiledRule::new(
                RuleId::new(0),
                TheoryKind::Function,
                Term::application(f.clone(), [a.clone()]),
                b.clone(),
            ),
            CompiledRule::new(
                RuleId::new(1),
                TheoryKind::Function,
                Term::application(f.clone(), [Term::element_variable(0, sort_s)]),
                c.clone(),
            )
            .with_otherwise(true)
            .with_priority(RulePriority::OWISE),
        ];
        let index = RuleIndex::build(&rules);
        let run = |simplifier: Simplifier<'_>, arg: &Term| {
            simplifier
                .simplify_term(
                    &Term::application(f.clone(), [arg.clone()]),
                    ReadingPolicy::strict(),
                    ExecutionBudget::unbounded(),
                    CoverageConfig::default(),
                )
                .expect("simplification runs")
        };

        let complete = Simplifier::new(&table, &rules, &index);
        assert_eq!(run(complete, &d).state.term, c);

        let mut incomplete_heads: FxHashMap<Arc<str>, RulePriority> = FxHashMap::default();
        incomplete_heads.insert(Arc::from("f"), RulePriority::DEFAULT);
        let tainted = Simplifier::new(&table, &rules, &index).with_incomplete_heads(&incomplete_heads);

        let fired = run(tainted, &a);
        assert_eq!(fired.stop_reason, StopReason::Finished);
        assert_eq!(fired.state.term, b);

        let halted = run(tainted, &d);
        assert_eq!(halted.stop_reason, StopReason::Incomplete);
        assert!(
            halted.stop_detail.as_deref().is_some_and(|detail| detail.contains("`f`")),
            "stop detail must name the incomplete head: {:?}",
            halted.stop_detail
        );
    }
}
