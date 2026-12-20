//! Strictly-symbolic rewriter and single-BFS multi-target state search over a compiled
//! [`NativeTheory`].

use std::borrow::Cow;
use std::collections::VecDeque;
use std::ops::ControlFlow;
use std::sync::{Arc, Mutex};

use kayo_kore::ContentDigest;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::external_hooks::ExternalHookRegistry;
use crate::native::definedness::{Apartness, check_terms_apart_with_table};
use crate::native::externalize::{
    ExternalizeError, state_to_kore_pattern, state_to_kore_pattern_with_vars,
};
use crate::native::index::{
    CompiledRule, EXHAUSTED_PRIORITY, RuleId, RuleIndex, WILDCARD_HEAD_SYMBOL_INDEX,
    extract_head_symbol,
};
use crate::native::matcher::{
    MatchOutcome, Substitution, apply_substitution, apply_substitution_predicate,
    conjoin_predicates, match_term_all_tracked, match_term_tracked,
};
use crate::native::predicate::{PatternState, Predicate};
use crate::native::prune::{TheoryEditSummary, summarize_rule_overlay_by_name};
use crate::native::simplify::{
    CoverageCollector, KnowledgeVerdict, LazyKnowledge, PollTracker, Simplifier, SimplifyContext,
    SimplifyHalt, lookup_rule,
};
use crate::native::smt::ValidityDecider;
use crate::native::symbol::SymbolTable;
use crate::native::term::{Term, TermKind};
use crate::native::vm::VmExec;
use crate::request::{
    ConsultedBucket, CoverageConfig, EvalTrace, ExecutionBudget, PollProfile, ReadingPolicy,
    RunOutcome, SearchMode, StopReason, SymbolicError, TheoryKind,
};

/// An axiom skipped during native theory internalization because its shape is not supported.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnsupportedAxiom {
    /// Zero-based axiom index across the compiled modules.
    pub axiom_index: usize,
    /// Human-readable reason explaining why the axiom could not be compiled.
    pub reason: String,
}

/// Immutable compiled native symbolic theory holding interned symbols, flat rules, and
/// pre-indexed equation and rewrite tables.
#[derive(Clone, Debug)]
pub struct NativeTheory {
    /// Interned sorts, symbols, collection metadata, and variable names.
    pub symbol_table: Arc<SymbolTable>,
    /// Contiguous flat slice of all compiled rules.
    pub rules: Arc<[CompiledRule]>,
    /// Pre-indexed function, simplification, ceil, predicate, and anywhere equations.
    pub equation_index: RuleIndex,
    /// Pre-indexed semantic rewrite rules.
    pub rewrite_index: RuleIndex,
    /// Canonical content digest identifying this definition.
    pub definition_digest: ContentDigest,
    /// Axioms that could not be compiled into executable rules or recognized structural axioms.
    pub unsupported_axioms: Arc<[UnsupportedAxiom]>,
}

impl NativeTheory {
    /// Builds a [`NativeTheory`] by indexing rewrite rules into [`Self::rewrite_index`] and all
    /// equational rules into [`Self::equation_index`].
    #[must_use]
    pub fn new(
        symbol_table: Arc<SymbolTable>,
        rules: Vec<CompiledRule>,
        definition_digest: ContentDigest,
    ) -> Self {
        Self::with_unsupported_axioms(symbol_table, rules, definition_digest, Vec::new())
    }

    /// Builds a [`NativeTheory`] while recording explicit [`UnsupportedAxiom`] diagnostics.
    #[must_use]
    pub fn with_unsupported_axioms(
        symbol_table: Arc<SymbolTable>,
        mut rules: Vec<CompiledRule>,
        definition_digest: ContentDigest,
        unsupported_axioms: Vec<UnsupportedAxiom>,
    ) -> Self {
        let mut equation_rules = Vec::new();
        let mut rewrite_rules = Vec::new();
        for rule in &mut rules {
            rule.compile_bytecode();
            if rule.theory == TheoryKind::Rewrite {
                rewrite_rules.push(rule.clone());
            } else {
                equation_rules.push(rule.clone());
            }
        }
        let equation_index = RuleIndex::build(&equation_rules);
        let rewrite_index = RuleIndex::build(&rewrite_rules);
        Self {
            symbol_table,
            rules: rules.into(),
            equation_index,
            rewrite_index,
            definition_digest,
            unsupported_axioms: unsupported_axioms.into(),
        }
    }

    /// Returns any axioms that were not supported during theory internalization.
    #[must_use]
    pub fn unsupported_axioms(&self) -> &[UnsupportedAxiom] {
        &self.unsupported_axioms
    }

    /// Returns a [`Simplifier`] borrowing this theory's symbols, rules, and equation index.
    #[must_use]
    pub fn simplifier(&self) -> Simplifier<'_> {
        Simplifier::new(&self.symbol_table, &self.rules, &self.equation_index)
    }

    /// Resolves a compiled rule by [`RuleId`].
    #[must_use]
    pub fn rule(&self, id: RuleId) -> Option<&CompiledRule> {
        lookup_rule(&self.rules, id)
    }

    /// Produces a derived [`NativeTheory`] sharing `symbol_table` (`Arc::clone` when `override_table`
    /// is `None`), removing `removed_rule_ids`, appending `added_rules` with dense [`RuleId`]s,
    /// rebuilding ONLY touched equation/rewrite indices, and returning a symbol-name-keyed
    /// [`TheoryEditSummary`] for sound mutant pruning.
    #[must_use]
    pub fn with_rule_overlay(
        &self,
        removed_rule_ids: &[RuleId],
        mut added_rules: Vec<CompiledRule>,
        new_digest: ContentDigest,
        override_table: Option<Arc<SymbolTable>>,
    ) -> (Arc<Self>, TheoryEditSummary) {
        let removed_set: FxHashSet<RuleId> = removed_rule_ids.iter().copied().collect();
        let mut removed_refs: Vec<&CompiledRule> = Vec::with_capacity(removed_set.len());
        let mut touched_equations = false;
        let mut touched_rewrites = false;

        let mut next_rules: Vec<CompiledRule> =
            Vec::with_capacity(self.rules.len().saturating_add(added_rules.len()));
        for rule in self.rules.as_ref() {
            if removed_set.contains(&rule.id) {
                removed_refs.push(rule);
                if rule.theory == TheoryKind::Rewrite {
                    touched_rewrites = true;
                } else {
                    touched_equations = true;
                }
            } else {
                next_rules.push(rule.clone());
            }
        }

        let mut next_id = self
            .rules
            .iter()
            .map(|r| r.id.raw().saturating_add(1))
            .max()
            .unwrap_or(0);
        for rule in &mut added_rules {
            rule.id = RuleId::new(next_id);
            next_id = next_id.saturating_add(1);
            if rule.theory == TheoryKind::Rewrite {
                touched_rewrites = true;
            } else {
                touched_equations = true;
            }
        }
        let added_refs: Vec<&CompiledRule> = added_rules.iter().collect();
        let summary = summarize_rule_overlay_by_name(self, &removed_refs, &added_refs);
        next_rules.extend(added_rules);

        let equation_index = if touched_equations {
            let eq_rules: Vec<CompiledRule> = next_rules
                .iter()
                .filter(|r| r.theory != TheoryKind::Rewrite)
                .cloned()
                .collect();
            RuleIndex::build(&eq_rules)
        } else {
            self.equation_index.clone()
        };
        let rewrite_index = if touched_rewrites {
            let rw_rules: Vec<CompiledRule> = next_rules
                .iter()
                .filter(|r| r.theory == TheoryKind::Rewrite)
                .cloned()
                .collect();
            RuleIndex::build(&rw_rules)
        } else {
            self.rewrite_index.clone()
        };

        let symbol_table = override_table.unwrap_or_else(|| Arc::clone(&self.symbol_table));
        let overlaid = Arc::new(Self {
            symbol_table,
            rules: next_rules.into(),
            equation_index,
            rewrite_index,
            definition_digest: new_digest,
            unsupported_axioms: Arc::clone(&self.unsupported_axioms),
        });
        (overlaid, summary)
    }
}

/// One target-pattern match discovered during a single BFS traversal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TargetMatch {
    /// Zero-based index into the requested `state_matches` slice.
    pub target_index: usize,
    /// Reachable symbolic state matching the target pattern.
    pub state: PatternState,
    /// Variable bindings produced by matching the target pattern against `state.term`.
    pub substitution: Substitution,
    /// Residual symbolic guard required for the target match to hold.
    pub guard: Predicate,
}

/// Native coverage and optional trace payload retained for one symbolic run.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct NativeTrace {
    /// Deterministically sorted dense rule indices hit during the run.
    pub hit_rules: Vec<u32>,
    /// Deterministically sorted rule buckets consulted before discrimination narrowing.
    pub consulted_buckets: Vec<ConsultedBucket>,
    /// Intermediate states retained ONLY when `CoverageConfig::retain_trace` is `true`.
    pub retained_states: Vec<PatternState>,
    /// Optional per-symbol and per-rule poll attribution (only when `CoverageConfig::profile_polls` is `true`).
    pub poll_profile: Option<PollProfile>,
}

/// Native outcome of executing a single path or multi-target BFS search.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NativeRunOutcome {
    /// Resulting terminal or target-matched symbolic configurations.
    pub states: Vec<PatternState>,
    /// Target matches collected across all supplied `state_matches` in one shared BFS pass.
    pub matched_targets: Vec<TargetMatch>,
    /// Why execution stopped.
    pub stop_reason: StopReason,
    /// Optional diagnostic detail accompanying non-`Finished` stop reasons.
    pub stop_detail: Option<String>,
    /// Total rewrite steps taken.
    pub steps: u64,
    /// Total matching and simplification polls consumed.
    pub polls: u64,
    /// Optional native coverage and trace output (`None` when coverage is disabled).
    pub trace: Option<NativeTrace>,
}

impl NativeRunOutcome {
    /// Externalizes [`Self::trace`] into a KORE [`EvalTrace`] using `table`.
    ///
    /// # Errors
    /// Returns [`ExternalizeError`] if any retained state references an unknown sort.
    pub fn to_eval_trace(
        &self,
        table: &SymbolTable,
    ) -> Result<Option<EvalTrace>, ExternalizeError> {
        let Some(native_trace) = &self.trace else {
            return Ok(None);
        };
        let mut retained_states = Vec::with_capacity(native_trace.retained_states.len());
        for state in &native_trace.retained_states {
            retained_states.push(state_to_kore_pattern(state, table)?);
        }
        Ok(Some(EvalTrace {
            hit_rules: native_trace.hit_rules.clone(),
            consulted_buckets: native_trace.consulted_buckets.clone(),
            retained_states,
            poll_profile: native_trace.poll_profile.clone(),
        }))
    }

    /// Externalizes this native outcome into a KORE [`RunOutcome`] using `table`.
    ///
    /// # Errors
    /// Returns [`ExternalizeError`] if any state references an unknown sort.
    pub fn to_run_outcome(&self, table: &SymbolTable) -> Result<RunOutcome, ExternalizeError> {
        self.to_run_outcome_with_vars(table, None)
    }

    /// Externalizes this native outcome into a KORE [`RunOutcome`] using `table` and optional
    /// per-request variable name overrides.
    ///
    /// # Errors
    /// Returns [`ExternalizeError`] if any state references an unknown sort.
    pub fn to_run_outcome_with_vars(
        &self,
        table: &SymbolTable,
        extra_var_names: Option<&FxHashMap<u32, String>>,
    ) -> Result<RunOutcome, ExternalizeError> {
        let mut states = Vec::with_capacity(self.states.len());
        for state in &self.states {
            match state_to_kore_pattern_with_vars(state, table, extra_var_names) {
                Ok(pat) => states.push(pat),
                Err(ExternalizeError::NodeBudgetExceeded { max_nodes }) => {
                    return Ok(RunOutcome {
                        states: Vec::new(),
                        stop_reason: StopReason::MemoryLimit,
                        stop_detail: Some(format!(
                            "KORE externalization exceeded node budget ({max_nodes} nodes)"
                        )),
                        steps: self.steps,
                        polls: self.polls,
                        trace: None,
                    });
                }
                Err(err) => return Err(err),
            }
        }
        let trace = match self.to_eval_trace(table) {
            Ok(trace) => trace,
            Err(ExternalizeError::NodeBudgetExceeded { max_nodes }) => {
                return Ok(RunOutcome {
                    states: Vec::new(),
                    stop_reason: StopReason::MemoryLimit,
                    stop_detail: Some(format!(
                        "KORE trace externalization exceeded node budget ({max_nodes} nodes)"
                    )),
                    steps: self.steps,
                    polls: self.polls,
                    trace: None,
                });
            }
            Err(err) => return Err(err),
        };
        Ok(RunOutcome {
            states,
            stop_reason: self.stop_reason,
            stop_detail: self.stop_detail.clone(),
            steps: self.steps,
            polls: self.polls,
            trace,
        })
    }
}

enum StepResult {
    Irreducible,
    OpenReading,
    Successors {
        nexts: Vec<PatternState>,
        final_remainder: Option<PatternState>,
    },
}

enum RuleStepOutcome {
    OpenReading,
    Unconditional(PatternState),
    SymbolicBranch {
        next_state: PatternState,
        lower_priority_guard: Predicate,
        remainder_guard: Predicate,
    },
}

struct BfsState<'a> {
    mode: SearchMode,
    state_matches: &'a [Term],
    policy: ReadingPolicy,
    budget: ExecutionBudget,
    polls: PollTracker,
    collector: CoverageCollector,
    steps: u64,
    next_fresh_var_id: u32,
    results: Vec<PatternState>,
    matched_targets: Vec<TargetMatch>,
    queue: VecDeque<PatternState>,
    visited: FxHashSet<PatternState>,
}

/// Strictly-symbolic rewrite and single-BFS search engine over a shared [`NativeTheory`].
#[derive(Clone, Debug)]
pub struct RewriteEngine {
    theory: Arc<NativeTheory>,
    smt: Option<Arc<Mutex<ValidityDecider>>>,
    external_hooks: Option<Arc<ExternalHookRegistry>>,
}

impl RewriteEngine {
    /// Creates a new rewrite engine bound to `theory`.
    #[must_use]
    pub const fn new(theory: Arc<NativeTheory>) -> Self {
        Self {
            theory,
            smt: None,
            external_hooks: None,
        }
    }

    /// Attaches an optional scoped SMT [`ValidityDecider`] used during simplification and guard
    /// checks.
    #[must_use]
    pub fn with_smt(mut self, smt: Option<Arc<Mutex<ValidityDecider>>>) -> Self {
        self.smt = smt;
        self
    }

    /// Attaches an optional [`ExternalHookRegistry`] for custom Rust and guest hook dispatch.
    #[must_use]
    pub fn with_external_hooks(
        mut self,
        external_hooks: Option<Arc<ExternalHookRegistry>>,
    ) -> Self {
        self.external_hooks = external_hooks;
        self
    }

    fn simplifier(&self) -> Simplifier<'_> {
        self.theory
            .simplifier()
            .with_smt(self.smt.as_deref())
            .with_external_hooks(self.external_hooks.as_deref())
    }

    /// Borrows the underlying [`NativeTheory`].
    #[must_use]
    pub const fn theory(&self) -> &Arc<NativeTheory> {
        &self.theory
    }

    /// Executes a single deterministic rewrite path from `initial` under `policy`, `budget`, and
    /// `coverage`, simplifying after every step.
    ///
    /// # Errors
    /// Returns [`SymbolicError`] if internal validation fails.
    pub fn execute_single_path(
        &self,
        initial: PatternState,
        policy: ReadingPolicy,
        budget: ExecutionBudget,
        coverage: CoverageConfig,
    ) -> Result<NativeRunOutcome, SymbolicError> {
        let mut polls = PollTracker::new(budget);
        let mut collector = CoverageCollector::new(coverage);
        let mut steps = 0_u64;
        let mut next_fresh_var_id =
            initial_fresh_var_id(&self.theory.symbol_table, &initial, &[]);

        let mut current = match self.simplify_state_shared(&initial, &mut polls, &mut collector) {
            Ok(simplified) => simplified,
            Err(SimplifyHalt::Stop(reason)) => {
                return Ok(build_outcome(
                    vec![initial],
                    Vec::new(),
                    reason,
                    polls.stop_detail().map(str::to_owned),
                    steps,
                    polls.polls(),
                    collector,
                    &self.theory,
                ));
            }
            Err(SimplifyHalt::Error(err)) => return Err(*err),
        };

        collector.record_state(&current);
        let mut stop_reason = StopReason::Finished;

        loop {
            if current.is_bottom() {
                return Ok(build_outcome(
                    Vec::new(),
                    Vec::new(),
                    StopReason::Finished,
                    None,
                    steps,
                    polls.polls(),
                    collector,
                    &self.theory,
                ));
            }
            if let Some(max_steps) = budget.max_steps
                && steps >= max_steps
            {
                stop_reason = StopReason::StepLimit;
                break;
            }

            match self.step_state(
                &current,
                policy,
                &mut next_fresh_var_id,
                &mut polls,
                &mut collector,
            ) {
                Err(SimplifyHalt::Stop(reason)) => {
                    stop_reason = reason;
                    break;
                }
                Err(SimplifyHalt::Error(err)) => return Err(*err),
                Ok(StepResult::Irreducible) => break,
                Ok(StepResult::OpenReading) => {
                    stop_reason = StopReason::OpenReading;
                    break;
                }
                Ok(StepResult::Successors { nexts, .. }) => {
                    if nexts.len() > 1 && policy.fail_on_open_reading {
                        stop_reason = StopReason::OpenReading;
                        break;
                    }
                    let Some(next_raw) = nexts.into_iter().next() else {
                        break;
                    };
                    steps += 1;
                    match self.simplify_state_shared(&next_raw, &mut polls, &mut collector) {
                        Ok(simplified) => {
                            current = simplified;
                            collector.record_state(&current);
                        }
                        Err(SimplifyHalt::Stop(reason)) => {
                            current = next_raw;
                            stop_reason = reason;
                            break;
                        }
                        Err(SimplifyHalt::Error(err)) => return Err(*err),
                    }
                }
            }
        }

        Ok(build_outcome(
            vec![current],
            Vec::new(),
            stop_reason,
            polls.stop_detail().map(str::to_owned),
            steps,
            polls.polls(),
            collector,
            &self.theory,
        ))
    }

    /// Performs a single-BFS traversal across reachable states, matching ALL supplied
    /// `state_matches` targets during one shared traversal with visited-state deduplication.
    ///
    /// # Errors
    /// Returns [`SymbolicError`] if internal validation fails.
    pub fn search_bfs(
        &self,
        initial: PatternState,
        mode: SearchMode,
        state_matches: &[Term],
        policy: ReadingPolicy,
        budget: ExecutionBudget,
        coverage: CoverageConfig,
    ) -> Result<NativeRunOutcome, SymbolicError> {
        if mode == SearchMode::SinglePath && state_matches.is_empty() {
            return self.execute_single_path(initial, policy, budget, coverage);
        }

        let next_fresh_var_id =
            initial_fresh_var_id(&self.theory.symbol_table, &initial, state_matches);
        let mut bfs = BfsState {
            mode,
            state_matches,
            policy,
            budget,
            polls: PollTracker::new(budget),
            collector: CoverageCollector::new(coverage),
            steps: 0,
            next_fresh_var_id,
            results: Vec::new(),
            matched_targets: Vec::new(),
            queue: VecDeque::new(),
            visited: FxHashSet::default(),
        };

        let start = match self.simplify_state_shared(&initial, &mut bfs.polls, &mut bfs.collector) {
            Ok(simplified) => simplified,
            Err(SimplifyHalt::Stop(reason)) => {
                return Ok(build_outcome(
                    vec![initial],
                    bfs.matched_targets,
                    reason,
                    bfs.polls.stop_detail().map(str::to_owned),
                    bfs.steps,
                    bfs.polls.polls(),
                    bfs.collector,
                    &self.theory,
                ));
            }
            Err(SimplifyHalt::Error(err)) => return Err(*err),
        };

        if !start.is_bottom() {
            bfs.visited.insert(start.clone());
            bfs.queue.push_back(start);
        }

        let mut stop_reason = StopReason::Finished;
        while let Some(state) = bfs.queue.pop_front() {
            match self.expand_bfs_state(state, &mut bfs) {
                Ok(()) => {}
                Err(SimplifyHalt::Stop(reason)) => {
                    stop_reason = reason;
                    break;
                }
                Err(SimplifyHalt::Error(err)) => return Err(*err),
            }
        }

        Ok(build_outcome(
            bfs.results,
            bfs.matched_targets,
            stop_reason,
            bfs.polls.stop_detail().map(str::to_owned),
            bfs.steps,
            bfs.polls.polls(),
            bfs.collector,
            &self.theory,
        ))
    }

    fn expand_bfs_state(
        &self,
        state: PatternState,
        bfs: &mut BfsState<'_>,
    ) -> Result<(), SimplifyHalt> {
        bfs.collector.record_state(&state);

        if bfs.mode == SearchMode::AllStates {
            let matched = self.evaluate_state_targets(
                &state,
                bfs.state_matches,
                &mut bfs.polls,
                &mut bfs.collector,
                &mut bfs.matched_targets,
            )?;
            if bfs.state_matches.is_empty() || matched {
                bfs.results.push(state.clone());
            }
        }

        if let Some(max_steps) = bfs.budget.max_steps
            && bfs.steps >= max_steps
        {
            if bfs.mode == SearchMode::FinalStates && bfs.state_matches.is_empty() {
                bfs.results.push(state);
            }
            return Err(SimplifyHalt::Stop(StopReason::StepLimit));
        }

        match self.step_state(
            &state,
            bfs.policy,
            &mut bfs.next_fresh_var_id,
            &mut bfs.polls,
            &mut bfs.collector,
        )? {
            StepResult::OpenReading => {
                if bfs.mode == SearchMode::FinalStates && bfs.state_matches.is_empty() {
                    bfs.results.push(state);
                }
                Err(SimplifyHalt::Stop(StopReason::OpenReading))
            }
            StepResult::Irreducible => {
                if bfs.mode != SearchMode::AllStates {
                    let final_state =
                        self.apply_non_rewritability_guards(state, &bfs.visited, bfs.policy);
                    let matched = self.evaluate_state_targets(
                        &final_state,
                        bfs.state_matches,
                        &mut bfs.polls,
                        &mut bfs.collector,
                        &mut bfs.matched_targets,
                    )?;
                    if bfs.state_matches.is_empty() || matched {
                        bfs.results.push(final_state);
                    }
                }
                Ok(())
            }
            StepResult::Successors {
                nexts,
                final_remainder,
            } => {
                if let Some(remainder) = final_remainder
                    && bfs.mode == SearchMode::FinalStates
                {
                    let matched = self.evaluate_state_targets(
                        &remainder,
                        bfs.state_matches,
                        &mut bfs.polls,
                        &mut bfs.collector,
                        &mut bfs.matched_targets,
                    )?;
                    if bfs.state_matches.is_empty() || matched {
                        bfs.results.push(remainder);
                    }
                }
                let take_limit = if bfs.mode == SearchMode::SinglePath {
                    1
                } else {
                    nexts.len()
                };
                for raw_next in nexts.into_iter().take(take_limit) {
                    if let Some(max_steps) = bfs.budget.max_steps
                        && bfs.steps >= max_steps
                    {
                        return Err(SimplifyHalt::Stop(StopReason::StepLimit));
                    }
                    bfs.steps += 1;
                    let simplified = self.simplify_state_shared(
                        &raw_next,
                        &mut bfs.polls,
                        &mut bfs.collector,
                    )?;
                    if !simplified.is_bottom() && bfs.visited.insert(simplified.clone()) {
                        bfs.queue.push_back(simplified);
                    }
                }
                Ok(())
            }
        }
    }

    fn simplify_state_shared(
        &self,
        state: &PatternState,
        polls: &mut PollTracker,
        collector: &mut CoverageCollector,
    ) -> Result<PatternState, SimplifyHalt> {
        let simplifier = self.simplifier();
        let mut knowledge = LazyKnowledge::new(state.predicate.clone());
        let mut ctx = SimplifyContext {
            knowledge: &mut knowledge,
            policy: ReadingPolicy::strict(),
            polls,
            coverage: collector,
            side_depth: 0,
        };
        let simplified_term = simplifier.simplify_plain_children(&state.term, &mut ctx)?;
        let raw_pred = ctx.knowledge.path_condition().clone();
        let simplified_pred = simplifier.simplify_path_condition(&raw_pred, &mut ctx)?;
        Ok(PatternState::new(
            simplified_term,
            simplified_pred,
            state.substitution.clone(),
        ))
    }

    #[expect(
        clippy::too_many_lines,
        reason = "rewrite state stepping coordinates rule priority tiers, symbolic splitting, non-rewritability/meet guards, and cross-head candidates"
    )]
    fn step_state(
        &self,
        state: &PatternState,
        policy: ReadingPolicy,
        next_fresh_var_id: &mut u32,
        polls: &mut PollTracker,
        collector: &mut CoverageCollector,
    ) -> Result<StepResult, SimplifyHalt> {
        let head = extract_head_symbol(&state.term);

        let mut collected_successors = Vec::new();
        let mut remaining_predicate = state.predicate.clone();
        let mut final_rem_predicate = state.predicate.clone();
        let mut any_unconditional = false;
        let mut stopped: Option<SimplifyHalt> = None;
        let mut open_abort = false;

        let needs_cross_head_scan = match state.term.kind() {
            TermKind::Application { symbol, args } => {
                !args.is_empty()
                    && !symbol.is_constructor()
                    && !symbol.is_hooked()
                    && !symbol.is_function()
                    && !symbol.is_overloaded()
            }
            _ => false,
        };
        let has_cross_head_candidates = needs_cross_head_scan
            && self.theory.rules.iter().any(|r| {
                r.theory == TheoryKind::Rewrite
                    && r.lhs.sort() == state.term.sort()
                    && r.head_symbol != head
                    && r.head_symbol.is_some()
                    && !r.lhs.is_ground()
                    && r.rhs != state.term
                    && check_terms_apart_with_table(
                        &state.term,
                        &r.lhs,
                        &self.theory.symbol_table,
                        policy,
                    ) == Apartness::Unknown
            });

        if has_cross_head_candidates {
            // Cross-head rewrite scan may match rules belonging to arbitrary heads; record a
            // wildcard rewrite bucket so any rewrite-rule mutation invalidates pruning soundly.
            collector.record_bucket(ConsultedBucket::new(
                TheoryKind::Rewrite,
                WILDCARD_HEAD_SYMBOL_INDEX,
                EXHAUSTED_PRIORITY,
            ));
            let mut by_prio: std::collections::BTreeMap<u32, Vec<&CompiledRule>> =
                std::collections::BTreeMap::new();
            for rule in self.theory.rules.as_ref() {
                if rule.theory == TheoryKind::Rewrite && rule.lhs.sort() == state.term.sort() {
                    by_prio
                        .entry(rule.effective_priority().raw())
                        .or_default()
                        .push(rule);
                }
            }
            for (_prio, rules_in_group) in by_prio {
                let mut knowledge = LazyKnowledge::new(remaining_predicate.clone());
                let mut ctx = SimplifyContext {
                    knowledge: &mut knowledge,
                    policy: ReadingPolicy::strict(),
                    polls,
                    coverage: collector,
                    side_depth: 0,
                };
                let mut group_unconditional = false;
                let mut group_guards = Vec::new();
                let mut group_rem_guards = Vec::new();

                for rule in rules_in_group {
                    let rule_scope = ctx.coverage.enter_rule(rule.id, ctx.polls.polls());
                    if let Err(reason) = ctx.polls.poll() {
                        ctx.coverage.exit_rule(rule_scope, ctx.polls.polls());
                        stopped = Some(SimplifyHalt::Stop(reason));
                        break;
                    }
                    ctx.coverage.record_rewrite_try(rule.id);
                    let outcomes_res = if rule.head_symbol == head || rule.head_symbol.is_none() {
                        self.try_rewrite_rule(
                            rule,
                            state,
                            &remaining_predicate,
                            policy,
                            next_fresh_var_id,
                            &mut ctx,
                        )
                    } else {
                        Ok(self.try_cross_head_rewrite_rule(
                            rule,
                            state,
                            &remaining_predicate,
                            policy,
                            next_fresh_var_id,
                            &mut ctx,
                        ))
                    };
                    ctx.coverage.exit_rule(rule_scope, ctx.polls.polls());
                    match outcomes_res {
                        Ok(outcomes) => {
                            for outcome in outcomes {
                                match outcome {
                                    RuleStepOutcome::OpenReading => {
                                        open_abort = true;
                                        break;
                                    }
                                    RuleStepOutcome::Unconditional(next_state) => {
                                        group_unconditional = true;
                                        any_unconditional = true;
                                        collected_successors.push(next_state);
                                    }
                                    RuleStepOutcome::SymbolicBranch {
                                        next_state,
                                        lower_priority_guard,
                                        remainder_guard,
                                    } => {
                                        collected_successors.push(next_state);
                                        group_guards.push(lower_priority_guard);
                                        group_rem_guards.push(remainder_guard);
                                    }
                                }
                            }
                            if open_abort {
                                break;
                            }
                        }
                        Err(halt) => {
                            stopped = Some(halt);
                            break;
                        }
                    }
                }
                if stopped.is_some() || open_abort || group_unconditional {
                    break;
                }
                if !group_guards.is_empty() {
                    let mut negated = Vec::with_capacity(group_guards.len() + 1);
                    negated.push(remaining_predicate.clone());
                    negated.extend(group_guards);
                    remaining_predicate = conjoin_predicates(negated);
                    let mut rem_conj = Vec::with_capacity(group_rem_guards.len() + 1);
                    rem_conj.push(final_rem_predicate.clone());
                    rem_conj.extend(group_rem_guards);
                    final_rem_predicate = conjoin_predicates(rem_conj);
                }
            }
        } else {
            let args = match state.term.kind() {
                TermKind::Application { args, .. } => args.as_ref(),
                _ => &[],
            };
            let _ = self.theory.rewrite_index.for_each_candidate_group_args(
                TheoryKind::Rewrite,
                head,
                args,
                |bucket, group| {
                    collector.record_bucket(bucket);
                    if group.rules.is_empty() {
                        return ControlFlow::Continue(());
                    }
                    let mut knowledge = LazyKnowledge::new(remaining_predicate.clone());
                    let mut ctx = SimplifyContext {
                        knowledge: &mut knowledge,
                        policy: ReadingPolicy::strict(),
                        polls,
                        coverage: collector,
                        side_depth: 0,
                    };
                    let mut group_unconditional = false;
                    let mut group_guards = Vec::new();
                    let mut group_rem_guards = Vec::new();

                    for &rule_id in group.rules {
                        let rule_scope = ctx.coverage.enter_rule(rule_id, ctx.polls.polls());
                        if let Err(reason) = ctx.polls.poll() {
                            ctx.coverage.exit_rule(rule_scope, ctx.polls.polls());
                            stopped = Some(SimplifyHalt::Stop(reason));
                            return ControlFlow::Break(());
                        }
                        ctx.coverage.record_rewrite_try(rule_id);
                        let Some(rule) = self.theory.rule(rule_id) else {
                            ctx.coverage.exit_rule(rule_scope, ctx.polls.polls());
                            continue;
                        };
                        let try_res = self.try_rewrite_rule(
                            rule,
                            state,
                            &remaining_predicate,
                            policy,
                            next_fresh_var_id,
                            &mut ctx,
                        );
                        ctx.coverage.exit_rule(rule_scope, ctx.polls.polls());
                        match try_res {
                            Ok(outcomes) => {
                                for outcome in outcomes {
                                    match outcome {
                                        RuleStepOutcome::OpenReading => {
                                            open_abort = true;
                                            return ControlFlow::Break(());
                                        }
                                        RuleStepOutcome::Unconditional(next_state) => {
                                            group_unconditional = true;
                                            any_unconditional = true;
                                            collected_successors.push(next_state);
                                        }
                                        RuleStepOutcome::SymbolicBranch {
                                            next_state,
                                            lower_priority_guard,
                                            remainder_guard,
                                        } => {
                                            collected_successors.push(next_state);
                                            group_guards.push(lower_priority_guard);
                                            group_rem_guards.push(remainder_guard);
                                        }
                                    }
                                }
                            }
                            Err(halt) => {
                                stopped = Some(halt);
                                return ControlFlow::Break(());
                            }
                        }
                    }

                    if group_unconditional {
                        return ControlFlow::Break(());
                    }
                    if !group_guards.is_empty() {
                        let mut negated = Vec::with_capacity(group_guards.len() + 1);
                        negated.push(remaining_predicate.clone());
                        negated.extend(group_guards);
                        remaining_predicate = conjoin_predicates(negated);
                        let mut rem_conj = Vec::with_capacity(group_rem_guards.len() + 1);
                        rem_conj.push(final_rem_predicate.clone());
                        rem_conj.extend(group_rem_guards);
                        final_rem_predicate = conjoin_predicates(rem_conj);
                    }
                    ControlFlow::Continue(())
                },
            );
        }

        if let Some(halt) = stopped {
            return Err(halt);
        }
        if open_abort {
            polls.record_stop_reason(StopReason::OpenReading);
            return Ok(StepResult::OpenReading);
        }
        if collected_successors.is_empty() {
            Ok(StepResult::Irreducible)
        } else {
            let final_remainder = if !any_unconditional
                && !final_rem_predicate.is_false()
                && final_rem_predicate != state.predicate
            {
                let simplifier = self.simplifier();
                let mut knowledge = LazyKnowledge::new(Predicate::truth());
                let mut ctx = SimplifyContext {
                    knowledge: &mut knowledge,
                    policy: ReadingPolicy::strict(),
                    polls,
                    coverage: collector,
                    side_depth: 0,
                };
                let simp_rem =
                    simplifier.simplify_predicate_in_context(&final_rem_predicate, &mut ctx)?;
                if simp_rem.is_false() || predicate_refutes_term_definedness(&state.term, &simp_rem)
                {
                    None
                } else {
                    Some(PatternState::new(
                        state.term.clone(),
                        simp_rem,
                        state.substitution.clone(),
                    ))
                }
            } else {
                None
            };
            Ok(StepResult::Successors {
                nexts: collected_successors,
                final_remainder,
            })
        }
    }

    fn apply_non_rewritability_guards(
        &self,
        state: PatternState,
        visited: &FxHashSet<PatternState>,
        policy: ReadingPolicy,
    ) -> PatternState {
        if state.term.is_constructor_like() {
            let all_lhs_ctor = self.theory.rules.iter().all(|r| {
                r.theory != TheoryKind::Rewrite
                    || r.lhs.sort() != state.term.sort()
                    || r.lhs.is_constructor_like()
            });
            if all_lhs_ctor {
                return state;
            }
        }
        let mut guards = Vec::new();
        for rule in self.theory.rules.as_ref() {
            if rule.theory != TheoryKind::Rewrite
                || !rule.requires.is_true()
                || rule.lhs.sort() != state.term.sort()
                || !rule.lhs.is_ground()
                || rule.lhs == state.term
            {
                continue;
            }
            if rule.rhs != state.term && !visited.iter().any(|s| s.term == rule.lhs) {
                continue;
            }
            if check_terms_apart_with_table(
                &state.term,
                &rule.lhs,
                &self.theory.symbol_table,
                policy,
            ) == Apartness::Unknown
            {
                let neg = Predicate::not_term(rule.lhs.clone());
                if !guards.contains(&neg) {
                    guards.push(neg);
                }
            }
        }
        if guards.is_empty() {
            return state;
        }
        let mut all = Vec::with_capacity(guards.len() + 1);
        all.push(state.predicate);
        all.extend(guards);
        PatternState::new(state.term, conjoin_predicates(all), state.substitution)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "rewrite rule application across multi-branch matching outcomes with per-application variable freshening"
    )]
    fn try_rewrite_rule(
        &self,
        raw_rule: &CompiledRule,
        state: &PatternState,
        remaining_predicate: &Predicate,
        policy: ReadingPolicy,
        next_fresh_var_id: &mut u32,
        ctx: &mut SimplifyContext<'_>,
    ) -> Result<Vec<RuleStepOutcome>, SimplifyHalt> {
        if let Some(prog) = &raw_rule.bytecode {
            match prog.try_execute(
                &state.term,
                true,
                &self.theory.symbol_table,
                self.external_hooks.as_deref(),
                ctx.polls,
                ctx.coverage,
            ) {
                VmExec::NoMatch => return Ok(Vec::new()),
                VmExec::Matched { term: rhs, guards } => {
                    ctx.coverage.record_hit(raw_rule.id);
                    ctx.coverage.record_rewrite_fire(raw_rule.id);
                    let next_pred = if guards.is_empty() {
                        remaining_predicate.clone()
                    } else {
                        let mut parts = Vec::with_capacity(guards.len() + 1);
                        parts.push(remaining_predicate.clone());
                        parts.extend(guards);
                        conjoin_predicates(parts)
                    };
                    let next_state = PatternState::new(rhs, next_pred, state.substitution.clone());
                    return Ok(vec![RuleStepOutcome::Unconditional(next_state)]);
                }
                VmExec::Bottom(sort) => {
                    ctx.coverage.record_hit(raw_rule.id);
                    ctx.coverage.record_rewrite_fire(raw_rule.id);
                    let next_state = PatternState::new(
                        Term::bottom(sort),
                        remaining_predicate.clone(),
                        state.substitution.clone(),
                    );
                    return Ok(vec![RuleStepOutcome::Unconditional(next_state)]);
                }
                VmExec::Halt(halt) => return Err(halt),
                VmExec::Fallback => {}
            }
        }
        let (rule_cow, fresh_rule_vars) =
            freshen_rule_for_application(raw_rule, next_fresh_var_id);
        let rule = rule_cow.as_ref();
        let simplifier = self.simplifier();
        let matches =
            match_term_all_tracked(&rule.lhs, &state.term, &self.theory.symbol_table, ctx.polls)?;
        let mut results = Vec::with_capacity(matches.len());
        for outcome in matches {
            match outcome {
                MatchOutcome::NoMatch => {}
                MatchOutcome::Matched {
                    substitution,
                    side_condition,
                } => {
                    let verdict =
                        simplifier.check_rule_guards(rule, &substitution, &side_condition, ctx)?;
                    match verdict {
                        KnowledgeVerdict::Entailed => {
                            ctx.coverage.record_hit(rule.id);
                            ctx.coverage.record_rewrite_fire(rule.id);
                            let next_state = self.instantiate_successor(
                                rule,
                                state,
                                remaining_predicate,
                                &substitution,
                                &Predicate::truth(),
                            );
                            results.push(RuleStepOutcome::Unconditional(next_state));
                        }
                        KnowledgeVerdict::Refuted => {}
                        KnowledgeVerdict::Unknown => {
                            if policy.fail_on_open_reading {
                                return Ok(vec![RuleStepOutcome::OpenReading]);
                            }
                            let req = apply_substitution_predicate(
                                &rule.requires,
                                &substitution,
                                &self.theory.symbol_table,
                            );
                            let guard = simplifier.simplify_predicate_in_context(
                                &conjoin_predicates(vec![side_condition, req]),
                                ctx,
                            )?;
                            if guard.is_false() {
                                continue;
                            }
                            ctx.coverage.record_hit(rule.id);
                            ctx.coverage.record_rewrite_fire(rule.id);
                            let next_state = self.instantiate_successor(
                                rule,
                                state,
                                remaining_predicate,
                                &substitution,
                                &guard,
                            );
                            let remainder_guard =
                                negate_guard_quantifying_unbound(&guard, &fresh_rule_vars);
                            results.push(RuleStepOutcome::SymbolicBranch {
                                next_state,
                                lower_priority_guard: remainder_guard.clone(),
                                remainder_guard,
                            });
                        }
                    }
                }
                MatchOutcome::SymbolicBranch {
                    substitution,
                    guard,
                } => {
                    let verdict =
                        simplifier.check_rule_guards(rule, &substitution, &guard, ctx)?;
                    match verdict {
                        KnowledgeVerdict::Refuted => {}
                        KnowledgeVerdict::Entailed => {
                            ctx.coverage.record_hit(rule.id);
                            ctx.coverage.record_rewrite_fire(rule.id);
                            let next_state = self.instantiate_successor(
                                rule,
                                state,
                                remaining_predicate,
                                &substitution,
                                &Predicate::truth(),
                            );
                            results.push(RuleStepOutcome::Unconditional(next_state));
                        }
                        KnowledgeVerdict::Unknown => {
                            if policy.fail_on_open_reading {
                                return Ok(vec![RuleStepOutcome::OpenReading]);
                            }
                            let req = apply_substitution_predicate(
                                &rule.requires,
                                &substitution,
                                &self.theory.symbol_table,
                            );
                            let combined_guard = simplifier.simplify_predicate_in_context(
                                &conjoin_predicates(vec![guard, req]),
                                ctx,
                            )?;
                            if combined_guard.is_false() {
                                continue;
                            }
                            ctx.coverage.record_hit(rule.id);
                            ctx.coverage.record_rewrite_fire(rule.id);
                            let (branch_guard, lower_priority_guard, remainder_guard) =
                                if rule.requires.is_true() && rhs_closed_in_lhs_vars(rule) {
                                    let lhs_vars = collect_lhs_elem_vars(&rule.lhs);
                                    let meet = Predicate::meet(
                                        lhs_vars.clone(),
                                        rule.lhs.clone(),
                                        state.term.clone(),
                                    );
                                    let cut = Predicate::not_exists_term(lhs_vars, rule.lhs.clone());
                                    let lower = Predicate::not(meet.clone());
                                    (meet, lower, cut)
                                } else {
                                    let rem = negate_guard_quantifying_unbound(
                                        &combined_guard,
                                        &fresh_rule_vars,
                                    );
                                    (combined_guard, rem.clone(), rem)
                                };
                            let next_state = self.instantiate_successor(
                                rule,
                                state,
                                remaining_predicate,
                                &substitution,
                                &branch_guard,
                            );
                            results.push(RuleStepOutcome::SymbolicBranch {
                                next_state,
                                lower_priority_guard,
                                remainder_guard,
                            });
                        }
                    }
                }
            }
        }
        Ok(results)
    }

    fn try_cross_head_rewrite_rule(
        &self,
        raw_rule: &CompiledRule,
        state: &PatternState,
        remaining_predicate: &Predicate,
        policy: ReadingPolicy,
        next_fresh_var_id: &mut u32,
        ctx: &mut SimplifyContext<'_>,
    ) -> Vec<RuleStepOutcome> {
        let (rule_cow, _) = freshen_rule_for_application(raw_rule, next_fresh_var_id);
        let rule = rule_cow.as_ref();
        if !rule.requires.is_true()
            || !rhs_closed_in_lhs_vars(rule)
            || rule.lhs.is_ground()
            || rule.rhs == state.term
        {
            return Vec::new();
        }
        if matches!(
            rule.lhs.kind(),
            TermKind::Application { symbol, .. }
                if symbol.is_function() || symbol.is_overloaded()
        ) {
            return Vec::new();
        }
        if check_terms_apart_with_table(&state.term, &rule.lhs, &self.theory.symbol_table, policy)
            != Apartness::Unknown
        {
            return Vec::new();
        }
        if policy.fail_on_open_reading {
            return vec![RuleStepOutcome::OpenReading];
        }
        let lhs_vars = collect_lhs_elem_vars(&rule.lhs);
        let meet = Predicate::meet(lhs_vars.clone(), rule.lhs.clone(), state.term.clone());
        let cut = Predicate::not_exists_term(lhs_vars, rule.lhs.clone());
        let empty_subst = Substitution::new();
        ctx.coverage.record_hit(rule.id);
        ctx.coverage.record_rewrite_fire(rule.id);
        let next_state = self.instantiate_successor(
            rule,
            state,
            remaining_predicate,
            &empty_subst,
            &meet,
        );
        vec![RuleStepOutcome::SymbolicBranch {
            next_state,
            lower_priority_guard: Predicate::not(meet),
            remainder_guard: cut,
        }]
    }

    fn instantiate_successor(
        &self,
        rule: &CompiledRule,
        state: &PatternState,
        base_predicate: &Predicate,
        substitution: &Substitution,
        branch_guard: &Predicate,
    ) -> PatternState {
        let rhs = apply_substitution(&rule.rhs, substitution, &self.theory.symbol_table);
        let ensures = if rule.ensures.is_true() {
            Predicate::truth()
        } else {
            apply_substitution_predicate(&rule.ensures, substitution, &self.theory.symbol_table)
        };
        let mut conjuncts = vec![base_predicate.clone(), branch_guard.clone(), ensures];
        for (_, bound_term) in substitution.entries() {
            if bound_term.is_ceil_free() || term_contains_subterm(&rhs, bound_term) {
                continue;
            }
            match crate::native::definedness::check_term_definedness_with_table(
                bound_term,
                &self.theory.symbol_table,
                ReadingPolicy::strict(),
            ) {
                crate::native::definedness::DefinednessResult::Defined => {}
                crate::native::definedness::DefinednessResult::Bottom => {
                    return PatternState::new(
                        Term::bottom(rhs.sort()),
                        Predicate::falsity(),
                        state.substitution.clone(),
                    );
                }
                crate::native::definedness::DefinednessResult::Unknown(ceil_pred) => {
                    conjuncts.push(ceil_pred);
                }
            }
        }
        let next_pred = conjoin_predicates(conjuncts);
        PatternState::new(rhs, next_pred, state.substitution.clone())
    }

    fn evaluate_state_targets(
        &self,
        state: &PatternState,
        state_matches: &[Term],
        polls: &mut PollTracker,
        collector: &mut CoverageCollector,
        matched_targets: &mut Vec<TargetMatch>,
    ) -> Result<bool, StopReason> {
        if state_matches.is_empty() {
            return Ok(false);
        }
        let mut knowledge = LazyKnowledge::new(state.predicate.clone());
        let mut any_matched = false;

        for (target_index, pattern) in state_matches.iter().enumerate() {
            polls.poll()?;
            collector.record_overhead("state_match", 1);
            match match_term_tracked(pattern, &state.term, &self.theory.symbol_table, polls)? {
                MatchOutcome::NoMatch => {}
                MatchOutcome::Matched {
                    substitution,
                    side_condition,
                } => {
                    if knowledge.check_predicate(&side_condition) != KnowledgeVerdict::Refuted {
                        any_matched = true;
                        matched_targets.push(TargetMatch {
                            target_index,
                            state: state.clone(),
                            substitution,
                            guard: side_condition,
                        });
                    }
                }
                MatchOutcome::SymbolicBranch {
                    substitution,
                    guard,
                } => {
                    if knowledge.check_predicate(&guard) != KnowledgeVerdict::Refuted {
                        any_matched = true;
                        matched_targets.push(TargetMatch {
                            target_index,
                            state: state.clone(),
                            substitution,
                            guard,
                        });
                    }
                }
            }
        }
        Ok(any_matched)
    }
}

fn collect_lhs_elem_vars(term: &Term) -> Vec<(u32, crate::native::symbol::SortId)> {
    let mut vars: Vec<(u32, crate::native::symbol::SortId)> = Vec::new();
    let mut seen: FxHashSet<u32> = FxHashSet::default();
    let mut stack = vec![term];
    while let Some(node) = stack.pop() {
        match node.kind() {
            TermKind::Variable {
                id,
                sort,
                is_set: false,
            } => {
                if seen.insert(*id) {
                    vars.push((*id, *sort));
                }
            }
            TermKind::Application { args, .. } => {
                for a in args.iter().rev() {
                    stack.push(a);
                }
            }
            TermKind::Injection { child, .. } => stack.push(child),
            TermKind::As {
                var_id,
                sort,
                pattern,
            } => {
                if seen.insert(*var_id) {
                    vars.push((*var_id, *sort));
                }
                stack.push(pattern);
            }
            TermKind::BuiltinList { items, .. } => {
                for i in items.iter().rev() {
                    stack.push(i);
                }
            }
            TermKind::BuiltinSet { elements, .. } => {
                let start = stack.len();
                stack.extend(elements.iter());
                stack[start..].reverse();
            }
            TermKind::BuiltinMap { entries, .. } => {
                let start = stack.len();
                for (k, v) in entries {
                    stack.push(k);
                    stack.push(v);
                }
                stack[start..].reverse();
            }
            _ => {}
        }
    }
    vars
}

fn rhs_closed_in_lhs_vars(rule: &CompiledRule) -> bool {
    if rule.rhs.is_ground() && rule.ensures.is_true() {
        return true;
    }
    let lhs_vars: FxHashSet<u32> = collect_lhs_elem_vars(&rule.lhs)
        .into_iter()
        .map(|(id, _)| id)
        .collect();
    if lhs_vars.is_empty() {
        return true;
    }
    let mut uses_lhs_var = false;
    let _ = rule.rhs.visit_terms(&mut |sub| {
        if let TermKind::Variable { id, .. } = sub.kind()
            && lhs_vars.contains(id)
        {
            uses_lhs_var = true;
            ControlFlow::Break(())
        } else {
            ControlFlow::Continue(())
        }
    });
    if uses_lhs_var {
        return false;
    }
    if !rule.ensures.is_true() {
        let _ = rule.ensures.visit_terms(&mut |sub| {
            if let TermKind::Variable { id, .. } = sub.kind()
                && lhs_vars.contains(id)
            {
                uses_lhs_var = true;
                ControlFlow::Break(())
            } else {
                ControlFlow::Continue(())
            }
        });
    }
    !uses_lhs_var
}

fn term_contains_subterm(root: &Term, needle: &Term) -> bool {
    let mut found = false;
    let _ = root.visit_terms(&mut |sub| {
        if sub.ptr_eq(needle) || sub == needle {
            found = true;
            ControlFlow::Break(())
        } else {
            ControlFlow::Continue(())
        }
    });
    found
}

fn predicate_refutes_term_definedness(term: &Term, pred: &Predicate) -> bool {
    let mut work = vec![pred];
    while let Some(p) = work.pop() {
        match p.kind() {
            crate::native::predicate::PredicateKind::And(items) => {
                work.extend(items.iter());
            }
            crate::native::predicate::PredicateKind::Not(inner) => {
                if let crate::native::predicate::PredicateKind::Ceil(sub) = inner.kind()
                    && term_contains_subterm(term, sub)
                {
                    return true;
                }
                if let crate::native::predicate::PredicateKind::And(inner_items) = inner.kind()
                    && !inner_items.is_empty()
                    && inner_items.iter().all(|item| {
                        matches!(
                            item.kind(),
                            crate::native::predicate::PredicateKind::Ceil(sub)
                                if term_contains_subterm(term, sub)
                        )
                    })
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn initial_fresh_var_id(
    table: &SymbolTable,
    initial: &PatternState,
    state_matches: &[Term],
) -> u32 {
    let mut next = table.next_variable_id();
    let mut bump_term = |term: &Term| {
        let _ = term.visit_terms(&mut |sub| {
            match sub.kind() {
                TermKind::Variable { id, .. } | TermKind::As { var_id: id, .. } => {
                    next = next.max(id.saturating_add(1));
                }
                _ => {}
            }
            ControlFlow::Continue(())
        });
    };
    bump_term(&initial.term);
    for target in state_matches {
        bump_term(target);
    }
    let _ = initial.predicate.visit_terms(&mut |sub| {
        match sub.kind() {
            TermKind::Variable { id, .. } | TermKind::As { var_id: id, .. } => {
                next = next.max(id.saturating_add(1));
            }
            _ => {}
        }
        ControlFlow::Continue(())
    });
    next
}

fn collect_rule_var_ids(
    term: &Term,
    seen: &mut FxHashSet<u32>,
    ordered: &mut Vec<(u32, crate::native::symbol::SortId, bool)>,
) {
    let _ = term.visit_terms(&mut |sub| {
        match sub.kind() {
            TermKind::Variable { id, sort, is_set } if seen.insert(*id) => {
                ordered.push((*id, *sort, *is_set));
            }
            TermKind::As { var_id, sort, .. } if seen.insert(*var_id) => {
                ordered.push((*var_id, *sort, false));
            }
            _ => {}
        }
        ControlFlow::Continue(())
    });
}

fn collect_pred_var_ids(
    pred: &Predicate,
    seen: &mut FxHashSet<u32>,
    ordered: &mut Vec<(u32, crate::native::symbol::SortId, bool)>,
) {
    let _ = pred.visit_terms(&mut |sub| {
        match sub.kind() {
            TermKind::Variable { id, sort, is_set } if seen.insert(*id) => {
                ordered.push((*id, *sort, *is_set));
            }
            TermKind::As { var_id, sort, .. } if seen.insert(*var_id) => {
                ordered.push((*var_id, *sort, false));
            }
            _ => {}
        }
        ControlFlow::Continue(())
    });
}

fn rename_term_vars(term: &Term, map: &FxHashMap<u32, u32>) -> Term {
    if term.is_ground() {
        return term.clone();
    }
    match term.kind() {
        TermKind::Variable { id, sort, is_set } => {
            let new_id = map.get(id).copied().unwrap_or(*id);
            if *is_set {
                Term::set_variable(new_id, *sort)
            } else {
                Term::element_variable(new_id, *sort)
            }
        }
        TermKind::As {
            var_id,
            sort,
            pattern,
        } => {
            let new_id = map.get(var_id).copied().unwrap_or(*var_id);
            Term::as_pattern(new_id, *sort, rename_term_vars(pattern, map))
        }
        TermKind::Application { symbol, args } => {
            let renamed: Vec<Term> = args.iter().map(|a| rename_term_vars(a, map)).collect();
            Term::application(symbol.clone(), renamed)
        }
        TermKind::Injection { from, to, child } => {
            Term::injection(*from, *to, rename_term_vars(child, map))
        }
        TermKind::BuiltinList { sort, items } => {
            let renamed: Vec<Term> = items.iter().map(|a| rename_term_vars(a, map)).collect();
            Term::builtin_list(*sort, renamed)
        }
        TermKind::BuiltinSet { sort, elements } => {
            let renamed: Vec<Term> = elements.iter().map(|a| rename_term_vars(a, map)).collect();
            Term::builtin_set(*sort, renamed)
        }
        TermKind::BuiltinMap { sort, entries } => {
            let renamed: Vec<(Term, Term)> = entries
                .iter()
                .map(|(k, v)| (rename_term_vars(k, map), rename_term_vars(v, map)))
                .collect();
            Term::builtin_map(*sort, renamed)
        }
        _ => term.clone(),
    }
}

fn rename_pred_vars(pred: &Predicate, map: &FxHashMap<u32, u32>) -> Predicate {
    use crate::native::predicate::PredicateKind;
    match pred.kind() {
        PredicateKind::True => Predicate::truth(),
        PredicateKind::False => Predicate::falsity(),
        PredicateKind::Equals(l, r) => {
            Predicate::equals(rename_term_vars(l, map), rename_term_vars(r, map))
        }
        PredicateKind::Ceil(t) => Predicate::ceil(rename_term_vars(t, map)),
        PredicateKind::In(l, r) => {
            Predicate::new(PredicateKind::In(
                rename_term_vars(l, map),
                rename_term_vars(r, map),
            ))
        }
        PredicateKind::Not(inner) => Predicate::not(rename_pred_vars(inner, map)),
        PredicateKind::NotTerm(t) => Predicate::not_term(rename_term_vars(t, map)),
        PredicateKind::NotExistsTerm(p) => {
            let vars: Vec<_> = p
                .vars
                .iter()
                .map(|&(id, s)| (map.get(&id).copied().unwrap_or(id), s))
                .collect();
            Predicate::not_exists_term(vars, rename_term_vars(&p.term, map))
        }
        PredicateKind::Meet(p) => {
            let vars: Vec<_> = p
                .lhs_vars
                .iter()
                .map(|&(id, s)| (map.get(&id).copied().unwrap_or(id), s))
                .collect();
            Predicate::meet(
                vars,
                rename_term_vars(&p.lhs, map),
                rename_term_vars(&p.subject, map),
            )
        }
        PredicateKind::And(items) => {
            conjoin_predicates(items.iter().map(|i| rename_pred_vars(i, map)).collect())
        }
        PredicateKind::Or(items) => {
            Predicate::or(items.iter().map(|i| rename_pred_vars(i, map)).collect::<Vec<_>>())
        }
        PredicateKind::Implies(a, b) => {
            Predicate::implies(rename_pred_vars(a, map), rename_pred_vars(b, map))
        }
        PredicateKind::Exists { var_id, sort, body } => {
            let new_id = map.get(var_id).copied().unwrap_or(*var_id);
            Predicate::exists(new_id, *sort, rename_pred_vars(body, map))
        }
    }
}

fn freshen_rule_for_application<'a>(
    rule: &'a CompiledRule,
    next_fresh_var_id: &mut u32,
) -> (Cow<'a, CompiledRule>, Vec<(u32, crate::native::symbol::SortId)>) {
    if rule.lhs.is_ground()
        && rule.rhs.is_ground()
        && rule.requires.is_true()
        && rule.ensures.is_true()
    {
        return (Cow::Borrowed(rule), Vec::new());
    }
    let mut seen = FxHashSet::default();
    let mut vars = Vec::new();
    collect_rule_var_ids(&rule.lhs, &mut seen, &mut vars);
    collect_rule_var_ids(&rule.rhs, &mut seen, &mut vars);
    if !rule.requires.is_true() {
        collect_pred_var_ids(&rule.requires, &mut seen, &mut vars);
    }
    if !rule.ensures.is_true() {
        collect_pred_var_ids(&rule.ensures, &mut seen, &mut vars);
    }
    if vars.is_empty() {
        return (Cow::Borrowed(rule), Vec::new());
    }
    let mut map = FxHashMap::default();
    let mut fresh_elem_vars = Vec::with_capacity(vars.len());
    for (old_id, sort, is_set) in vars {
        let fresh_id = *next_fresh_var_id;
        *next_fresh_var_id = next_fresh_var_id.saturating_add(1);
        map.insert(old_id, fresh_id);
        if !is_set {
            fresh_elem_vars.push((fresh_id, sort));
        }
    }
    let mut renamed = rule.clone();
    renamed.lhs = rename_term_vars(&rule.lhs, &map);
    renamed.rhs = rename_term_vars(&rule.rhs, &map);
    if !rule.requires.is_true() {
        renamed.requires = rename_pred_vars(&rule.requires, &map);
    }
    if !rule.ensures.is_true() {
        renamed.ensures = rename_pred_vars(&rule.ensures, &map);
    }
    (Cow::Owned(renamed), fresh_elem_vars)
}

fn collect_free_term_elem_vars(
    term: &Term,
    bound: &FxHashSet<u32>,
    out: &mut FxHashSet<u32>,
) {
    let _ = term.visit_terms(&mut |sub| {
        if let TermKind::Variable {
            id,
            is_set: false,
            ..
        } = sub.kind()
            && !bound.contains(id)
        {
            out.insert(*id);
        }
        ControlFlow::Continue(())
    });
}

fn collect_free_pred_elem_vars(
    pred: &Predicate,
    bound: &mut FxHashSet<u32>,
    out: &mut FxHashSet<u32>,
) {
    use crate::native::predicate::PredicateKind;
    match pred.kind() {
        PredicateKind::True | PredicateKind::False => {}
        PredicateKind::Equals(l, r) | PredicateKind::In(l, r) => {
            collect_free_term_elem_vars(l, bound, out);
            collect_free_term_elem_vars(r, bound, out);
        }
        PredicateKind::Ceil(t) | PredicateKind::NotTerm(t) => {
            collect_free_term_elem_vars(t, bound, out);
        }
        PredicateKind::Not(inner) => collect_free_pred_elem_vars(inner, bound, out),
        PredicateKind::NotExistsTerm(p) => {
            let mut newly_bound = Vec::new();
            for &(v, _) in &p.vars {
                if bound.insert(v) {
                    newly_bound.push(v);
                }
            }
            collect_free_term_elem_vars(&p.term, bound, out);
            for v in newly_bound {
                bound.remove(&v);
            }
        }
        PredicateKind::Meet(p) => {
            // `lhs_vars` are existentially bound over `p.lhs`, while `p.subject` is outside the binder.
            collect_free_term_elem_vars(&p.subject, bound, out);
            let mut newly_bound = Vec::new();
            for &(v, _) in &p.lhs_vars {
                if bound.insert(v) {
                    newly_bound.push(v);
                }
            }
            collect_free_term_elem_vars(&p.lhs, bound, out);
            for v in newly_bound {
                bound.remove(&v);
            }
        }
        PredicateKind::And(items) | PredicateKind::Or(items) => {
            for item in items {
                collect_free_pred_elem_vars(item, bound, out);
            }
        }
        PredicateKind::Implies(a, b) => {
            collect_free_pred_elem_vars(a, bound, out);
            collect_free_pred_elem_vars(b, bound, out);
        }
        PredicateKind::Exists { var_id, body, .. } => {
            let inserted = bound.insert(*var_id);
            collect_free_pred_elem_vars(body, bound, out);
            if inserted {
                bound.remove(var_id);
            }
        }
    }
}

fn negate_guard_quantifying_unbound(
    guard: &Predicate,
    fresh_rule_vars: &[(u32, crate::native::symbol::SortId)],
) -> Predicate {
    if fresh_rule_vars.is_empty() {
        return Predicate::not(guard.clone());
    }
    let mut bound = FxHashSet::default();
    let mut guard_vars = FxHashSet::default();
    collect_free_pred_elem_vars(guard, &mut bound, &mut guard_vars);
    let mut inner = guard.clone();
    for &(var_id, sort) in fresh_rule_vars.iter().rev() {
        if guard_vars.contains(&var_id) {
            inner = Predicate::exists(var_id, sort, inner);
        }
    }
    Predicate::not(inner)
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal outcome assembler finalizing coverage and optional poll profile"
)]
fn build_outcome(
    states: Vec<PatternState>,
    matched_targets: Vec<TargetMatch>,
    stop_reason: StopReason,
    stop_detail: Option<String>,
    steps: u64,
    polls: u64,
    collector: CoverageCollector,
    theory: &NativeTheory,
) -> NativeRunOutcome {
    let enabled = collector.config().is_enabled();
    let (hit_rules, consulted_buckets, retained_states, poll_profile) =
        collector.finish_with_profile(polls, &theory.symbol_table, &theory.rules);
    let trace = enabled.then_some(NativeTrace {
        hit_rules,
        consulted_buckets,
        retained_states,
        poll_profile,
    });
    NativeRunOutcome {
        states,
        matched_targets,
        stop_reason,
        stop_detail,
        steps,
        polls,
        trace,
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;
    use std::time::Instant;

    use kayo_hooks::lookup_hook;
    use kayo_kore::digest_bytes;

    use super::{NativeTheory, RewriteEngine};
    use crate::native::index::{CompiledRule, RuleId};
    use crate::native::predicate::PatternState;
    use crate::native::symbol::{DefinitionEpoch, SortId, Symbol, SymbolFlags, SymbolTable};
    use crate::native::term::Term;
    use crate::request::{
        CoverageConfig, ExecutionBudget, ReadingPolicy, SearchMode, StopReason, TheoryKind,
    };

    fn build_countdown_theory(epoch: u32, tag: &[u8]) -> (Arc<NativeTheory>, SortId, Symbol, Symbol) {
        let mut table = SymbolTable::new(DefinitionEpoch::new(epoch));
        let sort_int = table.intern_sort("SortInt").id();
        let sub_sym = table.intern_symbol(
            "subInt",
            &[sort_int, sort_int],
            sort_int,
            SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
            Some(lookup_hook("INT.sub").expect("INT.sub").id),
        );
        let count = table.intern_symbol(
            "count",
            &[sort_int],
            sort_int,
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let done = table.intern_symbol(
            "done",
            &[sort_int],
            sort_int,
            SymbolFlags::CONSTRUCTOR,
            None,
        );

        let n = Term::element_variable(0, sort_int);
        let rules = vec![
            CompiledRule::new(
                RuleId::new(0),
                TheoryKind::Rewrite,
                Term::application(count.clone(), [Term::int_literal(sort_int, 0_i64)]),
                Term::application(done.clone(), [Term::int_literal(sort_int, 0_i64)]),
            ),
            CompiledRule::new(
                RuleId::new(1),
                TheoryKind::Rewrite,
                Term::application(count.clone(), [n.clone()]),
                Term::application(
                    count.clone(),
                    [Term::application(
                        sub_sym,
                        [n, Term::int_literal(sort_int, 1_i64)],
                    )],
                ),
            )
            .with_otherwise(true),
        ];

        let theory = Arc::new(NativeTheory::new(Arc::new(table), rules, digest_bytes(tag)));
        (theory, sort_int, count, done)
    }

    #[test]
    fn multistep_rewriting_and_default_trace_retention_off() {
        let (theory, sort_int, count, done) = build_countdown_theory(1, b"countdown-theory");
        let engine = RewriteEngine::new(Arc::clone(&theory));

        let init = PatternState::from_term(Term::application(
            count,
            [Term::int_literal(sort_int, 10_i64)],
        ));

        let summary_cfg = CoverageConfig::pruning_summary();
        assert!(!summary_cfg.retain_trace);
        let out = engine
            .execute_single_path(
                init.clone(),
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                summary_cfg,
            )
            .expect("single-path rewrite succeeds");
        assert_eq!(out.stop_reason, StopReason::Finished);
        assert_eq!(out.steps, 11);
        assert_eq!(
            out.states,
            vec![PatternState::from_term(Term::application(
                done,
                [Term::int_literal(sort_int, 0_i64)],
            ))]
        );
        let trace = out.trace.as_ref().expect("coverage trace present");
        assert_eq!(trace.hit_rules, vec![0, 1]);
        assert!(!trace.consulted_buckets.is_empty());
        assert!(trace.retained_states.is_empty());

        let traced = engine
            .execute_single_path(
                init,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                summary_cfg.with_retain_trace(true),
            )
            .expect("traced rewrite succeeds");
        let retained = &traced
            .trace
            .as_ref()
            .expect("trace present")
            .retained_states;
        assert_eq!(retained.len(), 12);

        let kore_outcome = traced
            .to_run_outcome(&theory.symbol_table)
            .expect("externalize RunOutcome");
        assert_eq!(kore_outcome.states.len(), 1);
    }

    #[test]
    fn branching_single_bfs_multi_target_search_covers_final_and_all_states() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(2));
        let sort_int = table.intern_sort("SortInt").id();
        let node = table.intern_symbol(
            "node",
            &[sort_int],
            sort_int,
            SymbolFlags::CONSTRUCTOR,
            None,
        );

        let mk = |v: i64| Term::application(node.clone(), [Term::int_literal(sort_int, v)]);
        let rules = vec![
            CompiledRule::new(RuleId::new(0), TheoryKind::Rewrite, mk(0), mk(1)),
            CompiledRule::new(RuleId::new(1), TheoryKind::Rewrite, mk(0), mk(2)),
            CompiledRule::new(RuleId::new(2), TheoryKind::Rewrite, mk(1), mk(3)),
            CompiledRule::new(RuleId::new(3), TheoryKind::Rewrite, mk(2), mk(3)),
            CompiledRule::new(RuleId::new(4), TheoryKind::Rewrite, mk(2), mk(4)),
            CompiledRule::new(RuleId::new(5), TheoryKind::Rewrite, mk(3), mk(5)),
            CompiledRule::new(RuleId::new(6), TheoryKind::Rewrite, mk(3), mk(1)),
        ];

        let theory = Arc::new(NativeTheory::new(
            Arc::new(table),
            rules,
            digest_bytes(b"branching-bfs"),
        ));
        let engine = RewriteEngine::new(theory);
        let init = PatternState::from_term(mk(0));

        let targets = [mk(4), mk(5), mk(99)];
        let final_out = engine
            .search_bfs(
                init.clone(),
                SearchMode::FinalStates,
                &targets,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                CoverageConfig::default(),
            )
            .expect("FinalStates BFS succeeds");
        assert_eq!(final_out.stop_reason, StopReason::Finished);
        assert_eq!(final_out.states.len(), 2);
        assert_eq!(final_out.matched_targets.len(), 2);
        let mut matched_indices: Vec<usize> = final_out
            .matched_targets
            .iter()
            .map(|m| m.target_index)
            .collect();
        matched_indices.sort_unstable();
        assert_eq!(matched_indices, vec![0, 1]);

        let all_targets = [mk(2), mk(5)];
        let all_out = engine
            .search_bfs(
                init,
                SearchMode::AllStates,
                &all_targets,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                CoverageConfig::default(),
            )
            .expect("AllStates BFS succeeds");
        assert_eq!(all_out.stop_reason, StopReason::Finished);
        assert_eq!(all_out.states.len(), 2);
        let mut all_indices: Vec<usize> = all_out
            .matched_targets
            .iter()
            .map(|m| m.target_index)
            .collect();
        all_indices.sort_unstable();
        assert_eq!(all_indices, vec![0, 1]);
    }

    #[test]
    fn micro_benchmark_sanity_exceeds_100k_polls_per_second_in_dev_mode() {
        let (theory, sort_int, count, done) = build_countdown_theory(3, b"bench-countdown");
        let engine = RewriteEngine::new(theory);

        let iterations = 25_000_i64;
        let init = PatternState::from_term(Term::application(
            count,
            [Term::int_literal(sort_int, iterations)],
        ));

        let started = Instant::now();
        let outcome = engine
            .execute_single_path(
                init,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                CoverageConfig::default(),
            )
            .expect("benchmark rewrite succeeds");
        let elapsed_nanos = started.elapsed().as_nanos().max(1);

        assert_eq!(outcome.stop_reason, StopReason::Finished);
        assert_eq!(
            outcome.states,
            vec![PatternState::from_term(Term::application(
                done,
                [Term::int_literal(sort_int, 0_i64)],
            ))]
        );
        let polls = outcome.polls;
        assert!(polls >= 50_000);

        let polls_per_sec = u128::from(polls).saturating_mul(1_000_000_000) / elapsed_nanos;
        assert!(
            polls_per_sec > 100_000,
            "expected >100k polls/s in dev mode, observed {polls_per_sec} polls/s ({polls} polls in {elapsed_nanos} ns)"
        );
    }
}
