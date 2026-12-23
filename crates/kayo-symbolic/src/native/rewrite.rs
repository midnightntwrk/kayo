//! Strictly-symbolic rewriter and single-BFS multi-target state search over a compiled
//! [`NativeTheory`].

use std::borrow::Cow;
use std::collections::VecDeque;
use std::ops::ControlFlow;
use std::sync::{Arc, Mutex, OnceLock, Weak};

use kayo_kore::ContentDigest;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::external_hooks::ExternalHookRegistry;
use crate::native::definedness::{Apartness, check_terms_apart_with_table};
use crate::native::externalize::{
    ExternalizeError, state_to_kore_pattern, state_to_kore_pattern_with_vars,
};
use crate::native::index::{
    CompiledRule, EXHAUSTED_PRIORITY, RuleId, RuleIndex, RulePriority,
    WILDCARD_HEAD_SYMBOL_INDEX, extract_head_symbol,
};
use crate::native::matcher::{
    MatchOutcome, Substitution, apply_substitution, apply_substitution_predicate,
    conjoin_predicates, match_term_all_tracked, match_term_candidates_tracked,
};
use crate::native::predicate::{PatternState, Predicate};
use crate::native::prune::{TheoryEditSummary, summarize_rule_overlay_by_name};
use crate::native::simplify::{
    CoverageCollector, KnowledgeVerdict, LazyKnowledge, PollTracker, Simplifier, SimplifyContext,
    SimplifyHalt, lookup_rule,
};
use crate::native::smt::ValidityDecider;
use crate::native::symbol::{SortId, SymbolTable};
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
    /// Function and anywhere heads with at least one dropped equation, keyed by symbol name and
    /// mapped to the highest priority (smallest value) among the dropped equations.
    pub(crate) incomplete_heads: Arc<FxHashMap<Arc<str>, RulePriority>>,
    /// Set when a dropped axiom may contribute rewrite steps, so no run can claim completion.
    pub(crate) rewrites_incomplete: bool,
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
            incomplete_heads: Arc::default(),
            rewrites_incomplete: false,
        }
    }

    /// Marks the theory as missing dropped axioms: equation dispatch on a head in
    /// `incomplete_heads` past its recorded priority, and every rewrite run that would otherwise
    /// finish, stop with [`StopReason::Incomplete`].
    #[must_use]
    pub(crate) fn with_incompleteness(
        mut self,
        incomplete_heads: FxHashMap<Arc<str>, RulePriority>,
        rewrites_incomplete: bool,
    ) -> Self {
        self.incomplete_heads = Arc::new(incomplete_heads);
        self.rewrites_incomplete = rewrites_incomplete;
        self
    }

    /// Returns any axioms that were not supported during theory internalization.
    #[must_use]
    pub fn unsupported_axioms(&self) -> &[UnsupportedAxiom] {
        &self.unsupported_axioms
    }

    /// Returns `true` when a dropped axiom may contribute rewrite steps.
    #[must_use]
    pub const fn rewrites_incomplete(&self) -> bool {
        self.rewrites_incomplete
    }

    /// Returns the highest priority among dropped function or anywhere equations for the head
    /// symbol named `name`, if any.
    #[must_use]
    pub fn incomplete_head_priority(&self, name: &str) -> Option<RulePriority> {
        self.incomplete_heads.get(name).copied()
    }

    /// Returns a [`Simplifier`] borrowing this theory's symbols, rules, and equation index.
    #[must_use]
    pub fn simplifier(&self) -> Simplifier<'_> {
        Simplifier::new(&self.symbol_table, &self.rules, &self.equation_index)
            .with_incomplete_heads(&self.incomplete_heads)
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
            incomplete_heads: Arc::clone(&self.incomplete_heads),
            rewrites_incomplete: self.rewrites_incomplete,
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
    scratch: WorkerScratch,
    results: Vec<PatternState>,
    matched_targets: Vec<TargetMatch>,
    queue: VecDeque<PatternState>,
    visited: FxHashSet<PatternState>,
}

/// Static per-rule freshening plan, computed once per rule instead of once per try.
///
/// `vars` is ordered exactly like the eager renaming traversal (lhs, rhs, requires, ensures), so
/// reserving `vars.len()` ids at the same point yields bit-identical fresh ids in both modes.
#[derive(Clone, Debug, PartialEq, Eq)]
struct FreshPlan {
    vars: Box<[(u32, SortId, bool)]>,
    lhs_elem_vars: Box<[(u32, SortId)]>,
    rhs_closed: bool,
}

impl FreshPlan {
    fn of(rule: &CompiledRule) -> Self {
        let trivially_closed = rule.lhs.is_ground()
            && rule.rhs.is_ground()
            && rule.requires.is_true()
            && rule.ensures.is_true();
        let mut vars = Vec::new();
        if !trivially_closed {
            let mut seen = FxHashSet::default();
            collect_rule_var_ids(&rule.lhs, &mut seen, &mut vars);
            collect_rule_var_ids(&rule.rhs, &mut seen, &mut vars);
            if !rule.requires.is_true() {
                collect_pred_var_ids(&rule.requires, &mut seen, &mut vars);
            }
            if !rule.ensures.is_true() {
                collect_pred_var_ids(&rule.ensures, &mut seen, &mut vars);
            }
        }
        Self {
            vars: vars.into_boxed_slice(),
            lhs_elem_vars: collect_lhs_elem_vars(&rule.lhs).into_boxed_slice(),
            rhs_closed: rhs_closed_in_lhs_vars(rule),
        }
    }

    fn count(&self) -> Result<u32, SimplifyHalt> {
        u32::try_from(self.vars.len()).map_err(|_| SimplifyHalt::Stop(StopReason::Incomplete))
    }

    fn renamed_lhs_elem_vars(&self, rename: &FxHashMap<u32, u32>) -> Vec<(u32, SortId)> {
        self.lhs_elem_vars
            .iter()
            .map(|&(id, sort)| (rename.get(&id).copied().unwrap_or(id), sort))
            .collect()
    }
}

/// Theory-wide freshening facts shared by every [`RewriteEngine`] over the same rule slice.
#[derive(Debug)]
struct TheoryFreshProfile {
    plans: Box<[FreshPlan]>,
    rule_var_ids: FxHashSet<u32>,
    max_rule_var_id: Option<u32>,
    equations_closed: bool,
}

impl TheoryFreshProfile {
    fn build(rules: &[CompiledRule]) -> Self {
        let mut rule_var_ids = FxHashSet::default();
        let mut equations_closed = true;
        let plans: Vec<FreshPlan> = rules
            .iter()
            .map(|rule| {
                let plan = FreshPlan::of(rule);
                rule_var_ids.extend(plan.vars.iter().map(|&(id, _, _)| id));
                if rule.theory != TheoryKind::Rewrite && equations_closed {
                    equations_closed = equation_vars_closed(rule);
                }
                plan
            })
            .collect();
        let max_rule_var_id = rule_var_ids.iter().copied().max();
        Self {
            plans: plans.into_boxed_slice(),
            rule_var_ids,
            max_rule_var_id,
            equations_closed,
        }
    }
}

fn equation_vars_closed(rule: &CompiledRule) -> bool {
    let mut seen = FxHashSet::default();
    let mut ordered = Vec::new();
    collect_rule_var_ids(&rule.lhs, &mut seen, &mut ordered);
    let lhs_count = ordered.len();
    collect_rule_var_ids(&rule.rhs, &mut seen, &mut ordered);
    if !rule.requires.is_true() {
        collect_pred_var_ids(&rule.requires, &mut seen, &mut ordered);
    }
    if !rule.ensures.is_true() {
        collect_pred_var_ids(&rule.ensures, &mut seen, &mut ordered);
    }
    ordered.len() == lhs_count
}

type FreshProfileCacheEntry = (Weak<[CompiledRule]>, Arc<TheoryFreshProfile>);

const FRESH_PROFILE_CACHE_CAPACITY: usize = 8;

static FRESH_PROFILE_CACHE: Mutex<Vec<FreshProfileCacheEntry>> = Mutex::new(Vec::new());

fn same_rule_slice(weak: &Weak<[CompiledRule]>, rules: &Arc<[CompiledRule]>) -> bool {
    weak.as_ptr().cast::<CompiledRule>() == Arc::as_ptr(rules).cast::<CompiledRule>()
}

fn cached_fresh_profile(rules: &Arc<[CompiledRule]>) -> Option<Arc<TheoryFreshProfile>> {
    let mut cache = FRESH_PROFILE_CACHE.lock().ok()?;
    cache.retain(|(weak, _)| weak.strong_count() > 0);
    let found = cache
        .iter()
        .find(|(weak, _)| same_rule_slice(weak, rules))
        .map(|(_, profile)| Arc::clone(profile));
    drop(cache);
    found
}

fn fresh_profile_for(rules: &Arc<[CompiledRule]>) -> Arc<TheoryFreshProfile> {
    if let Some(profile) = cached_fresh_profile(rules) {
        return profile;
    }
    let profile = Arc::new(TheoryFreshProfile::build(rules));
    if let Ok(mut cache) = FRESH_PROFILE_CACHE.lock() {
        if cache.len() >= FRESH_PROFILE_CACHE_CAPACITY {
            cache.remove(0);
        }
        cache.push((Arc::downgrade(rules), Arc::clone(&profile)));
    }
    profile
}

fn rule_slot(rules: &[CompiledRule], rule: &CompiledRule) -> Option<usize> {
    let by_id = rule.id.index();
    if rules.get(by_id).is_some_and(|slot| std::ptr::eq(slot, rule)) {
        return Some(by_id);
    }
    let size = std::mem::size_of::<CompiledRule>();
    let offset = std::ptr::from_ref(rule)
        .addr()
        .checked_sub(rules.as_ptr().addr())?;
    let idx = offset / size;
    (offset % size == 0 && rules.get(idx).is_some_and(|slot| std::ptr::eq(slot, rule)))
        .then_some(idx)
}

/// Freshening strategy for one run (`I-FRESH`).
///
/// `Lazy` matches the raw rule first and only materializes the renamed rule after a match; it is
/// selected only when every reachable subject is variable-disjoint from the raw rule ids, so the
/// raw `NoMatch` verdict coincides with the eager one and every emitted output is produced by the
/// eager code path with the same reserved ids.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FreshMode {
    Lazy,
    Eager,
}

/// Per-worker reusable freshening scratch state.
#[derive(Debug)]
struct WorkerScratch {
    next_fresh_var_id: u32,
    mode: FreshMode,
    rename: FxHashMap<u32, u32>,
    fresh_rule_vars: Vec<(u32, SortId)>,
}

impl WorkerScratch {
    fn new(next_fresh_var_id: u32, mode: FreshMode) -> Self {
        Self {
            next_fresh_var_id,
            mode,
            rename: FxHashMap::default(),
            fresh_rule_vars: Vec::new(),
        }
    }

    fn reserve(&mut self, count: u32) -> Result<u32, SimplifyHalt> {
        let start = self.next_fresh_var_id;
        self.next_fresh_var_id = start
            .checked_add(count)
            .ok_or(SimplifyHalt::Stop(StopReason::Incomplete))?;
        Ok(start)
    }

    fn bind_plan(&mut self, plan: &FreshPlan, start: u32) {
        self.rename.clear();
        self.fresh_rule_vars.clear();
        for (offset, &(old, sort, _)) in plan.vars.iter().enumerate() {
            let fresh = start + u32::try_from(offset).expect("plan count validated by reserve");
            self.rename.insert(old, fresh);
            self.fresh_rule_vars.push((fresh, sort));
        }
    }
}

/// Strictly-symbolic rewrite and single-BFS search engine over a shared [`NativeTheory`].
#[derive(Clone, Debug)]
pub struct RewriteEngine {
    theory: Arc<NativeTheory>,
    smt: Option<Arc<Mutex<ValidityDecider>>>,
    external_hooks: Option<Arc<ExternalHookRegistry>>,
    fresh_profile: OnceLock<Arc<TheoryFreshProfile>>,
    force_eager_freshening: bool,
}

impl RewriteEngine {
    /// Creates a new rewrite engine bound to `theory`.
    #[must_use]
    pub const fn new(theory: Arc<NativeTheory>) -> Self {
        Self {
            theory,
            smt: None,
            external_hooks: None,
            fresh_profile: OnceLock::new(),
            force_eager_freshening: false,
        }
    }

    #[cfg(test)]
    fn with_forced_eager_freshening(mut self) -> Self {
        self.force_eager_freshening = true;
        self
    }

    fn fresh_profile(&self) -> &TheoryFreshProfile {
        self.fresh_profile
            .get_or_init(|| fresh_profile_for(&self.theory.rules))
    }

    fn fresh_plan<'r>(&'r self, rule: &'r CompiledRule) -> Cow<'r, FreshPlan> {
        let profile = self.fresh_profile();
        match rule_slot(&self.theory.rules, rule).and_then(|idx| profile.plans.get(idx)) {
            Some(plan) => Cow::Borrowed(plan),
            None => Cow::Owned(FreshPlan::of(rule)),
        }
    }

    fn select_fresh_mode(
        &self,
        initial: &PatternState,
        state_matches: &[Term],
        first_fresh_var_id: u32,
    ) -> FreshMode {
        if self.force_eager_freshening {
            return FreshMode::Eager;
        }
        let profile = self.fresh_profile();
        if !profile.equations_closed
            || profile
                .max_rule_var_id
                .is_some_and(|max_id| first_fresh_var_id <= max_id)
        {
            return FreshMode::Eager;
        }
        let mut visit = |sub: &Term| -> ControlFlow<()> {
            match sub.kind() {
                TermKind::Variable { id, .. } | TermKind::As { var_id: id, .. }
                    if profile.rule_var_ids.contains(id) =>
                {
                    ControlFlow::Break(())
                }
                _ => ControlFlow::Continue(()),
            }
        };
        let overlaps = initial.term.visit_terms(&mut visit).is_break()
            || state_matches
                .iter()
                .any(|target| target.visit_terms(&mut visit).is_break())
            || initial.predicate.visit_terms(&mut visit).is_break();
        if overlaps {
            FreshMode::Eager
        } else {
            FreshMode::Lazy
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
    #[expect(clippy::too_many_lines, reason = "single-path rewrite loop handles steps, simplification, and stop-reason accounting")]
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
        let Some(first_fresh_var_id) =
            initial_fresh_var_id(&self.theory.symbol_table, &initial, &[])
        else {
            return Ok(build_outcome(
                vec![initial],
                Vec::new(),
                StopReason::Incomplete,
                None,
                steps,
                polls.polls(),
                collector,
                &self.theory,
            ));
        };
        let mut scratch = WorkerScratch::new(
            first_fresh_var_id,
            self.select_fresh_mode(&initial, &[], first_fresh_var_id),
        );

        let simplified_initial =
            self.simplify_state_shared(&initial, policy, &mut polls, &mut collector);
        let mut current = match simplified_initial {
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

            match self.step_state(&current, policy, &mut scratch, &mut polls, &mut collector) {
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
                    let simplified_next =
                        self.simplify_state_shared(&next_raw, policy, &mut polls, &mut collector);
                    match simplified_next {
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

        let Some(first_fresh_var_id) =
            initial_fresh_var_id(&self.theory.symbol_table, &initial, state_matches)
        else {
            return Ok(build_outcome(
                vec![initial],
                Vec::new(),
                StopReason::Incomplete,
                None,
                0,
                0,
                CoverageCollector::new(coverage),
                &self.theory,
            ));
        };
        let mut bfs = BfsState {
            mode,
            state_matches,
            policy,
            budget,
            polls: PollTracker::new(budget),
            collector: CoverageCollector::new(coverage),
            steps: 0,
            scratch: WorkerScratch::new(
                first_fresh_var_id,
                self.select_fresh_mode(&initial, state_matches, first_fresh_var_id),
            ),
            results: Vec::new(),
            matched_targets: Vec::new(),
            queue: VecDeque::new(),
            visited: FxHashSet::default(),
        };

        let start = match self.simplify_state_shared(
            &initial,
            bfs.policy,
            &mut bfs.polls,
            &mut bfs.collector,
        ) {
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
            &mut bfs.scratch,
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
                        bfs.policy,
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
        policy: ReadingPolicy,
        polls: &mut PollTracker,
        collector: &mut CoverageCollector,
    ) -> Result<PatternState, SimplifyHalt> {
        let simplifier = self.simplifier();
        let mut knowledge = LazyKnowledge::new(state.predicate.clone());
        let mut ctx = SimplifyContext {
            knowledge: &mut knowledge,
            policy: simplification_policy(policy),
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
        scratch: &mut WorkerScratch,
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
                    policy: simplification_policy(policy),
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
                            scratch,
                            &mut ctx,
                        )
                    } else {
                        self.try_cross_head_rewrite_rule(
                            rule,
                            state,
                            &remaining_predicate,
                            policy,
                            scratch,
                            &mut ctx,
                        )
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
                |buckets, group| {
                    for bucket in buckets.iter() {
                        collector.record_bucket(bucket);
                    }
                    if group.is_empty() {
                        return ControlFlow::Continue(());
                    }
                    let mut knowledge = LazyKnowledge::new(remaining_predicate.clone());
                    let mut ctx = SimplifyContext {
                        knowledge: &mut knowledge,
                        policy: simplification_policy(policy),
                        polls,
                        coverage: collector,
                        side_depth: 0,
                    };
                    let mut group_unconditional = false;
                    let mut group_guards = Vec::new();
                    let mut group_rem_guards = Vec::new();

                    for rule_id in group.rules() {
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
                            scratch,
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
                    policy: simplification_policy(policy),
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
        scratch: &mut WorkerScratch,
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
        let plan = self.fresh_plan(raw_rule);
        let start = scratch.reserve(plan.count()?)?;
        if scratch.mode == FreshMode::Lazy && !plan.vars.is_empty() {
            let before_match = ctx.polls.clone();
            let raw_matches = match_term_all_tracked(
                &raw_rule.lhs,
                &state.term,
                &self.theory.symbol_table,
                ctx.polls,
            )?;
            if raw_matches
                .iter()
                .all(|m| matches!(m, MatchOutcome::NoMatch))
            {
                return Ok(Vec::new());
            }
            *ctx.polls = before_match;
        }
        let rule_cow = materialize_fresh_rule(raw_rule, &plan, scratch, start);
        let scratch: &WorkerScratch = scratch;
        let fresh_rule_vars = scratch.fresh_rule_vars.as_slice();
        let rule = rule_cow.as_ref();
        let simplifier = self.simplifier();
        let matches =
            match_term_all_tracked(&rule.lhs, &state.term, &self.theory.symbol_table, ctx.polls)?;
        let mut results = Vec::with_capacity(matches.len());
        // Each match outcome is a separate branch: definedness guards raised while checking one
        // branch hold only on that branch and are carried into its successor.
        let checkpoint = ctx.knowledge.checkpoint();
        for outcome in matches {
            ctx.knowledge.restore(&checkpoint);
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
                            results.push(self.entailed_outcome(
                                rule,
                                state,
                                remaining_predicate,
                                &substitution,
                                &ctx.knowledge.conjoined_since(&checkpoint),
                                fresh_rule_vars,
                            ));
                        }
                        KnowledgeVerdict::Refuted => {}
                        KnowledgeVerdict::Unknown => {
                            if policy.fail_on_open_reading {
                                ctx.knowledge.restore(&checkpoint);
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
                            let guard = conjoin_predicates(vec![
                                guard,
                                ctx.knowledge.conjoined_since(&checkpoint),
                            ]);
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
                                negate_guard_quantifying_unbound(&guard, fresh_rule_vars);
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
                            results.push(self.entailed_outcome(
                                rule,
                                state,
                                remaining_predicate,
                                &substitution,
                                &ctx.knowledge.conjoined_since(&checkpoint),
                                fresh_rule_vars,
                            ));
                        }
                        KnowledgeVerdict::Unknown => {
                            if policy.fail_on_open_reading {
                                ctx.knowledge.restore(&checkpoint);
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
                            let raised = ctx.knowledge.conjoined_since(&checkpoint);
                            let raised_is_true = raised.is_true();
                            let combined_guard = conjoin_predicates(vec![combined_guard, raised]);
                            if combined_guard.is_false() {
                                continue;
                            }
                            ctx.coverage.record_hit(rule.id);
                            ctx.coverage.record_rewrite_fire(rule.id);
                            let (branch_guard, lower_priority_guard, remainder_guard) =
                                if rule.requires.is_true() && plan.rhs_closed && raised_is_true {
                                    let lhs_vars = plan.renamed_lhs_elem_vars(&scratch.rename);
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
                                        fresh_rule_vars,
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
        ctx.knowledge.restore(&checkpoint);
        Ok(results)
    }

    /// Builds the outcome of a rule whose guards are entailed.
    ///
    /// Definedness guards `raised` while deciding the guards (`t30-hooks-strict`) restrict the
    /// successor; the rule then fires only under them and leaves `\not raised` as remainder.
    fn entailed_outcome(
        &self,
        rule: &CompiledRule,
        state: &PatternState,
        remaining_predicate: &Predicate,
        substitution: &Substitution,
        raised: &Predicate,
        fresh_rule_vars: &[(u32, SortId)],
    ) -> RuleStepOutcome {
        let next_state =
            self.instantiate_successor(rule, state, remaining_predicate, substitution, raised);
        if raised.is_true() {
            return RuleStepOutcome::Unconditional(next_state);
        }
        let remainder_guard = negate_guard_quantifying_unbound(raised, fresh_rule_vars);
        RuleStepOutcome::SymbolicBranch {
            next_state,
            lower_priority_guard: remainder_guard.clone(),
            remainder_guard,
        }
    }

    fn try_cross_head_rewrite_rule(
        &self,
        raw_rule: &CompiledRule,
        state: &PatternState,
        remaining_predicate: &Predicate,
        policy: ReadingPolicy,
        scratch: &mut WorkerScratch,
        ctx: &mut SimplifyContext<'_>,
    ) -> Result<Vec<RuleStepOutcome>, SimplifyHalt> {
        let plan = self.fresh_plan(raw_rule);
        let start = scratch.reserve(plan.count()?)?;
        // Renaming-invariant filters: identical verdicts on the raw and the freshened rule.
        if !raw_rule.requires.is_true()
            || raw_rule.lhs.is_ground()
            || matches!(
                raw_rule.lhs.kind(),
                TermKind::Application { symbol, .. }
                    if symbol.is_function() || symbol.is_overloaded()
            )
        {
            return Ok(Vec::new());
        }
        if scratch.mode == FreshMode::Lazy
            && !plan.vars.is_empty()
            && (raw_rule.rhs == state.term
                || check_terms_apart_with_table(
                    &state.term,
                    &raw_rule.lhs,
                    &self.theory.symbol_table,
                    policy,
                ) != Apartness::Unknown)
        {
            return Ok(Vec::new());
        }
        let rule_cow = materialize_fresh_rule(raw_rule, &plan, scratch, start);
        let scratch: &WorkerScratch = scratch;
        let rule = rule_cow.as_ref();
        if rule.rhs == state.term
            || check_terms_apart_with_table(&state.term, &rule.lhs, &self.theory.symbol_table, policy)
                != Apartness::Unknown
        {
            return Ok(Vec::new());
        }
        if policy.fail_on_open_reading {
            return Ok(vec![RuleStepOutcome::OpenReading]);
        }
        let lhs_vars = plan.renamed_lhs_elem_vars(&scratch.rename);
        let meet = Predicate::meet(lhs_vars.clone(), rule.lhs.clone(), state.term.clone());
        let cut = Predicate::not_exists_term(lhs_vars, rule.lhs.clone());
        let linkage_guard = Predicate::equals(rule.lhs.clone(), state.term.clone());
        let empty_subst = Substitution::new();
        ctx.coverage.record_hit(rule.id);
        ctx.coverage.record_rewrite_fire(rule.id);
        let next_state = self.instantiate_successor(
            rule,
            state,
            remaining_predicate,
            &empty_subst,
            &linkage_guard,
        );
        Ok(vec![RuleStepOutcome::SymbolicBranch {
            next_state,
            lower_priority_guard: Predicate::not(meet),
            remainder_guard: cut,
        }])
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
        let mut rhs_hashes: Option<FxHashSet<u64>> = None;
        for (_, bound_term) in substitution.entries() {
            if bound_term.is_ceil_free() {
                continue;
            }
            let hashes = rhs_hashes.get_or_insert_with(|| subterm_hashes(&rhs));
            if hashes.contains(&bound_term.cached_hash()) && term_contains_subterm(&rhs, bound_term)
            {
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
            let candidates = match_term_candidates_tracked(
                pattern,
                &state.term,
                &self.theory.symbol_table,
                polls,
            )?;
            for outcome in candidates {
                let (substitution, guard) = match outcome {
                    MatchOutcome::NoMatch => continue,
                    MatchOutcome::Matched {
                        substitution,
                        side_condition,
                    } => (substitution, side_condition),
                    MatchOutcome::SymbolicBranch {
                        substitution,
                        guard,
                    } => (substitution, guard),
                };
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

/// Collects the cached hash of every subterm of `root`; equal terms share a hash, so a missing
/// hash proves [`term_contains_subterm`] is `false`.
fn subterm_hashes(root: &Term) -> FxHashSet<u64> {
    let mut hashes = FxHashSet::default();
    let _ = root.visit_terms(&mut |sub| {
        hashes.insert(sub.cached_hash());
        ControlFlow::Continue(())
    });
    hashes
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
) -> Option<u32> {
    let mut next = table.next_variable_id()?;
    let mut exhausted = false;
    let mut bump = |id: u32| match id.checked_add(1) {
        Some(after) => next = next.max(after),
        None => exhausted = true,
    };
    let mut visit = |sub: &Term| -> ControlFlow<()> {
        match sub.kind() {
            TermKind::Variable { id, .. } | TermKind::As { var_id: id, .. } => bump(*id),
            _ => {}
        }
        ControlFlow::Continue(())
    };
    let _ = initial.term.visit_terms(&mut visit);
    for target in state_matches {
        let _ = target.visit_terms(&mut visit);
    }
    let _ = initial.predicate.visit_terms(&mut visit);
    if exhausted { None } else { Some(next) }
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

/// Renames `rule` with the ids `start..start + plan.vars.len()` previously reserved through
/// [`WorkerScratch::reserve`], leaving the renaming and the fresh element variables in `scratch`.
fn materialize_fresh_rule<'a>(
    rule: &'a CompiledRule,
    plan: &FreshPlan,
    scratch: &mut WorkerScratch,
    start: u32,
) -> Cow<'a, CompiledRule> {
    scratch.bind_plan(plan, start);
    if plan.vars.is_empty() {
        return Cow::Borrowed(rule);
    }
    let map = &scratch.rename;
    let mut renamed = rule.clone();
    renamed.lhs = rename_term_vars(&rule.lhs, map);
    renamed.rhs = rename_term_vars(&rule.rhs, map);
    if !rule.requires.is_true() {
        renamed.requires = rename_pred_vars(&rule.requires, map);
    }
    if !rule.ensures.is_true() {
        renamed.ensures = rename_pred_vars(&rule.ensures, map);
    }
    Cow::Owned(renamed)
}

fn collect_free_term_vars(
    term: &Term,
    bound: &FxHashSet<u32>,
    out: &mut FxHashSet<u32>,
) {
    let _ = term.visit_terms(&mut |sub| {
        if let TermKind::Variable { id, .. } = sub.kind()
            && !bound.contains(id)
        {
            out.insert(*id);
        }
        ControlFlow::Continue(())
    });
}

fn collect_free_pred_vars(
    pred: &Predicate,
    bound: &mut FxHashSet<u32>,
    out: &mut FxHashSet<u32>,
) {
    use crate::native::predicate::PredicateKind;
    match pred.kind() {
        PredicateKind::True | PredicateKind::False => {}
        PredicateKind::Equals(l, r) | PredicateKind::In(l, r) => {
            collect_free_term_vars(l, bound, out);
            collect_free_term_vars(r, bound, out);
        }
        PredicateKind::Ceil(t) | PredicateKind::NotTerm(t) => {
            collect_free_term_vars(t, bound, out);
        }
        PredicateKind::Not(inner) => collect_free_pred_vars(inner, bound, out),
        PredicateKind::NotExistsTerm(p) => {
            let mut newly_bound = Vec::new();
            for &(v, _) in &p.vars {
                if bound.insert(v) {
                    newly_bound.push(v);
                }
            }
            collect_free_term_vars(&p.term, bound, out);
            for v in newly_bound {
                bound.remove(&v);
            }
        }
        PredicateKind::Meet(p) => {
            // `lhs_vars` are existentially bound over `p.lhs`, while `p.subject` is outside the binder.
            collect_free_term_vars(&p.subject, bound, out);
            let mut newly_bound = Vec::new();
            for &(v, _) in &p.lhs_vars {
                if bound.insert(v) {
                    newly_bound.push(v);
                }
            }
            collect_free_term_vars(&p.lhs, bound, out);
            for v in newly_bound {
                bound.remove(&v);
            }
        }
        PredicateKind::And(items) | PredicateKind::Or(items) => {
            for item in items {
                collect_free_pred_vars(item, bound, out);
            }
        }
        PredicateKind::Implies(a, b) => {
            collect_free_pred_vars(a, bound, out);
            collect_free_pred_vars(b, bound, out);
        }
        PredicateKind::Exists { var_id, body, .. } => {
            let inserted = bound.insert(*var_id);
            collect_free_pred_vars(body, bound, out);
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
    collect_free_pred_vars(guard, &mut bound, &mut guard_vars);
    let mut inner = guard.clone();
    for &(var_id, sort) in fresh_rule_vars.iter().rev() {
        if guard_vars.contains(&var_id) {
            inner = Predicate::exists(var_id, sort, inner);
        }
    }
    Predicate::not(inner)
}

const fn simplification_policy(policy: ReadingPolicy) -> ReadingPolicy {
    if policy.fail_on_open_reading {
        ReadingPolicy::strict_abort_open()
    } else {
        ReadingPolicy::strict()
    }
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
    let (stop_reason, stop_detail) =
        if stop_reason == StopReason::Finished && theory.rewrites_incomplete {
            (
                StopReason::Incomplete,
                Some(
                    "the definition has unsupported axioms that may contribute rewrite steps"
                        .to_owned(),
                ),
            )
        } else {
            (stop_reason, stop_detail)
        };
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
    use crate::native::predicate::{PatternState, Predicate};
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
    fn fresh_id_overflow_is_incomplete() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(5));
        let sort_s = table.intern_sort("SortS").id();
        let pair = table.intern_symbol("pair", &[sort_s, sort_s], sort_s, SymbolFlags::CONSTRUCTOR, None);
        let rule = CompiledRule::new(
            RuleId::new(0),
            TheoryKind::Rewrite,
            Term::application(
                pair,
                [Term::element_variable(0, sort_s), Term::element_variable(1, sort_s)],
            ),
            Term::element_variable(0, sort_s),
        );

        let plan = super::FreshPlan::of(&rule);
        let count = plan
            .count()
            .unwrap_or_else(|_| panic!("two rule variables fit u32"));
        assert_eq!(count, 2);

        let mut exhausted = super::WorkerScratch::new(u32::MAX - 1, super::FreshMode::Eager);
        assert!(matches!(
            exhausted.reserve(count),
            Err(super::SimplifyHalt::Stop(StopReason::Incomplete))
        ));
        assert_eq!(
            exhausted.next_fresh_var_id,
            u32::MAX - 1,
            "a refused reservation must not advance the counter"
        );

        let mut last_fit = super::WorkerScratch::new(u32::MAX - 2, super::FreshMode::Lazy);
        let start = last_fit
            .reserve(count)
            .unwrap_or_else(|_| panic!("two ids fit below u32::MAX"));
        assert_eq!(last_fit.next_fresh_var_id, u32::MAX);
        let renamed = super::materialize_fresh_rule(&rule, &plan, &mut last_fit, start);
        assert_eq!(
            last_fit
                .fresh_rule_vars
                .iter()
                .map(|(id, _)| *id)
                .collect::<Vec<_>>(),
            vec![u32::MAX - 2, u32::MAX - 1]
        );
        assert_eq!(renamed.rhs, Term::element_variable(u32::MAX - 2, sort_s));
    }

    struct FreshFixture {
        theory: Arc<NativeTheory>,
        a: Term,
        b: Term,
        pair: Symbol,
        sort_s: SortId,
    }

    const RULE_X: u32 = 1;
    const RULE_Y: u32 = 2;
    const RULE_Z: u32 = 3;
    const RULE_W: u32 = 4;

    fn fresh_fixture(extra_equation: Option<fn(&FreshFixtureSyms) -> CompiledRule>) -> FreshFixture {
        let mut table = SymbolTable::new(DefinitionEpoch::new(11));
        let sort_s = table.intern_sort("SortS").id();
        let a_sym = table.intern_symbol("a", &[], sort_s, SymbolFlags::CONSTRUCTOR, None);
        let b_sym = table.intern_symbol("b", &[], sort_s, SymbolFlags::CONSTRUCTOR, None);
        let pair = table.intern_symbol(
            "pair",
            &[sort_s, sort_s],
            sort_s,
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let top = table.intern_symbol("top", &[sort_s], sort_s, SymbolFlags::CONSTRUCTOR, None);
        let fun = table.intern_symbol("fun", &[sort_s], sort_s, SymbolFlags::FUNCTION, None);
        for (id, name) in [(RULE_X, "X"), (RULE_Y, "Y"), (RULE_Z, "Z"), (RULE_W, "W")] {
            table.register_variable_name(id, name);
        }
        let a = Term::application(a_sym, []);
        let b = Term::application(b_sym, []);
        let var = |id| Term::element_variable(id, sort_s);
        let syms = FreshFixtureSyms {
            sort_s,
            fun,
            pair: pair.clone(),
        };

        let mut r0 = CompiledRule::new(
            RuleId::new(0),
            TheoryKind::Rewrite,
            Term::application(pair.clone(), [var(RULE_X), a.clone()]),
            Term::application(pair.clone(), [var(RULE_X), b.clone()]),
        );
        r0.requires = Predicate::not(Predicate::equals(var(RULE_X), b.clone()));
        let mut r1 = CompiledRule::new(
            RuleId::new(1),
            TheoryKind::Rewrite,
            Term::application(pair.clone(), [var(RULE_X), b.clone()]),
            Term::application(top.clone(), [var(RULE_W)]),
        );
        r1.requires = Predicate::not(Predicate::equals(var(RULE_X), a.clone()));
        r1.ensures = Predicate::equals(var(RULE_W), var(RULE_X));
        let r2 = CompiledRule::new(
            RuleId::new(2),
            TheoryKind::Rewrite,
            Term::application(pair.clone(), [var(RULE_Y), var(RULE_Z)]),
            Term::application(top, [var(RULE_Z)]),
        )
        .with_otherwise(true);
        let mut rules = vec![r0, r1, r2];
        if let Some(make) = extra_equation {
            let mut eq = make(&syms);
            eq.id = RuleId::new(3);
            rules.push(eq);
        }
        let theory = Arc::new(NativeTheory::new(
            Arc::new(table),
            rules,
            digest_bytes(b"lazy-freshening-fixture"),
        ));
        FreshFixture {
            theory,
            a,
            b,
            pair,
            sort_s,
        }
    }

    struct FreshFixtureSyms {
        sort_s: SortId,
        fun: Symbol,
        pair: Symbol,
    }

    fn run_both(fx: &FreshFixture, initial: &PatternState) -> (String, String) {
        let budget = ExecutionBudget::unbounded().with_max_steps(8);
        let run = |engine: &RewriteEngine| {
            let out = engine
                .search_bfs(
                    initial.clone(),
                    SearchMode::AllStates,
                    &[],
                    ReadingPolicy::strict(),
                    budget,
                    CoverageConfig::pruning_summary(),
                )
                .expect("bfs succeeds");
            format!("{out:?}")
        };
        let lazy = RewriteEngine::new(Arc::clone(&fx.theory));
        let eager = RewriteEngine::new(Arc::clone(&fx.theory)).with_forced_eager_freshening();
        (run(&lazy), run(&eager))
    }

    fn mode_for(fx: &FreshFixture, initial: &PatternState) -> super::FreshMode {
        let engine = RewriteEngine::new(Arc::clone(&fx.theory));
        let first = super::initial_fresh_var_id(&fx.theory.symbol_table, initial, &[])
            .expect("fresh ids available");
        engine.select_fresh_mode(initial, &[], first)
    }

    fn contains_var(state: &PatternState, ids: &[u32]) -> bool {
        let mut found = false;
        let mut visit = |sub: &Term| {
            if let crate::native::term::TermKind::Variable { id, .. } = sub.kind()
                && ids.contains(id)
            {
                found = true;
                return std::ops::ControlFlow::Break(());
            }
            std::ops::ControlFlow::Continue(())
        };
        let _ = state.term.visit_terms(&mut visit);
        let _ = state.predicate.visit_terms(&mut visit);
        found
    }

    #[test]
    fn lazy_and_eager_freshening_are_bit_identical() {
        let fx = fresh_fixture(None);
        let pair = |l: Term, r: Term| Term::application(fx.pair.clone(), [l, r]);
        let symbolic = Term::element_variable(100, fx.sort_s);
        let initials = [
            PatternState::from_term(pair(fx.a.clone(), fx.a.clone())),
            PatternState::from_term(pair(fx.b.clone(), fx.b.clone())),
            PatternState::from_term(pair(symbolic.clone(), fx.a.clone())),
            PatternState::from_term(pair(symbolic.clone(), symbolic)),
        ];
        for initial in &initials {
            assert_eq!(mode_for(&fx, initial), super::FreshMode::Lazy);
            let (lazy, eager) = run_both(&fx, initial);
            assert_eq!(lazy, eager, "I-FRESH parity violated for {initial:?}");
        }
    }

    #[test]
    fn lazy_mode_falls_back_when_initial_vars_overlap_rule_ids() {
        let fx = fresh_fixture(None);
        let overlapping = PatternState::from_term(Term::application(
            fx.pair.clone(),
            [Term::element_variable(RULE_X, fx.sort_s), fx.a.clone()],
        ));
        assert_eq!(mode_for(&fx, &overlapping), super::FreshMode::Eager);
        let (lazy, eager) = run_both(&fx, &overlapping);
        assert_eq!(lazy, eager);

        let (countdown, sort_int, count, _) = build_countdown_theory(12, b"countdown-low-ids");
        let engine = RewriteEngine::new(Arc::clone(&countdown));
        let init = PatternState::from_term(Term::application(
            count,
            [Term::int_literal(sort_int, 3_i64)],
        ));
        let first = super::initial_fresh_var_id(&countdown.symbol_table, &init, &[])
            .expect("fresh ids available");
        assert_eq!(first, 0, "no registered variable names");
        assert_eq!(
            engine.select_fresh_mode(&init, &[], first),
            super::FreshMode::Eager,
            "fresh ids colliding with rule ids force eager freshening"
        );
    }

    #[test]
    fn lazy_mode_falls_back_when_equations_are_open() {
        fn open_equation(syms: &FreshFixtureSyms) -> CompiledRule {
            CompiledRule::new(
                RuleId::new(0),
                TheoryKind::Function,
                Term::application(syms.fun.clone(), [Term::element_variable(RULE_X, syms.sort_s)]),
                Term::application(
                    syms.pair.clone(),
                    [
                        Term::element_variable(RULE_X, syms.sort_s),
                        Term::element_variable(RULE_Y, syms.sort_s),
                    ],
                ),
            )
        }
        let fx = fresh_fixture(Some(open_equation));
        let initial = PatternState::from_term(Term::application(
            fx.pair.clone(),
            [fx.a.clone(), fx.a.clone()],
        ));
        assert_eq!(mode_for(&fx, &initial), super::FreshMode::Eager);
    }

    #[test]
    fn lazy_freshening_renames_all_outputs() {
        let fx = fresh_fixture(None);
        let symbolic = Term::element_variable(100, fx.sort_s);
        let initial = PatternState::from_term(Term::application(
            fx.pair.clone(),
            [symbolic, fx.b.clone()],
        ));
        assert_eq!(mode_for(&fx, &initial), super::FreshMode::Lazy);
        let engine = RewriteEngine::new(Arc::clone(&fx.theory));
        let out = engine
            .search_bfs(
                initial,
                SearchMode::AllStates,
                &[],
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded().with_max_steps(4),
                CoverageConfig::pruning_summary().with_retain_trace(true),
            )
            .expect("bfs succeeds");
        assert!(out.states.len() > 1, "symbolic branching expected: {out:?}");
        let raw_ids = [RULE_X, RULE_Y, RULE_Z, RULE_W];
        for state in &out.states {
            assert!(!contains_var(state, &raw_ids), "raw rule id leaked into {state:?}");
        }
        for state in &out.trace.as_ref().expect("trace").retained_states {
            assert!(!contains_var(state, &raw_ids), "raw rule id leaked into {state:?}");
        }
    }

    #[test]
    fn fresh_plan_lookup_uses_cached_slot_and_survives_misindexed_rules() {
        let fx = fresh_fixture(None);
        let engine = RewriteEngine::new(Arc::clone(&fx.theory));
        let rule = &fx.theory.rules[1];
        assert!(matches!(engine.fresh_plan(rule), std::borrow::Cow::Borrowed(_)));
        assert_eq!(
            engine.fresh_plan(rule).as_ref(),
            &super::FreshPlan::of(rule),
            "cached plan equals a freshly computed plan"
        );
        let detached = rule.clone();
        assert!(matches!(engine.fresh_plan(&detached), std::borrow::Cow::Owned(_)));
        let second = RewriteEngine::new(Arc::clone(&fx.theory));
        assert_eq!(second.fresh_profile().plans.len(), fx.theory.rules.len());
        assert!(second.fresh_profile().equations_closed);
        assert_eq!(second.fresh_profile().max_rule_var_id, Some(RULE_W));
    }

    #[test]
    fn equal_priority_head_and_wildcard_are_alternatives() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(4));
        let sort_s = table.intern_sort("SortS").id();
        let start = table.intern_symbol("start", &[], sort_s, SymbolFlags::CONSTRUCTOR, None);
        let mid = table.intern_symbol("mid", &[], sort_s, SymbolFlags::CONSTRUCTOR, None);
        let fin = table.intern_symbol("fin", &[], sort_s, SymbolFlags::CONSTRUCTOR, None);
        let rules = vec![
            CompiledRule::new(
                RuleId::new(0),
                TheoryKind::Rewrite,
                Term::application(start.clone(), []),
                Term::application(mid, []),
            ),
            CompiledRule::new(
                RuleId::new(1),
                TheoryKind::Rewrite,
                Term::element_variable(0, sort_s),
                Term::application(fin, []),
            ),
        ];
        let theory = Arc::new(NativeTheory::new(
            Arc::new(table),
            rules,
            digest_bytes(b"equal-priority-alternatives"),
        ));
        let engine = RewriteEngine::new(theory);
        let out = engine
            .execute_single_path(
                PatternState::from_term(Term::application(start.clone(), [])),
                ReadingPolicy::strict_abort_open(),
                ExecutionBudget::unbounded().with_max_steps(1),
                CoverageConfig::pruning_summary(),
            )
            .expect("single-path rewrite succeeds");
        assert_eq!(
            out.stop_reason,
            StopReason::OpenReading,
            "the wildcard rule at the head rule's priority must also fire on `start`"
        );
        let trace = out.trace.as_ref().expect("coverage trace present");
        let default_raw = u64::from(crate::native::index::RulePriority::DEFAULT.raw());
        for head_index in [start.id().raw(), crate::native::index::WILDCARD_HEAD_SYMBOL_INDEX] {
            assert!(
                trace.consulted_buckets.contains(&crate::request::ConsultedBucket::new(
                    TheoryKind::Rewrite,
                    head_index,
                    default_raw,
                )),
                "missing consulted bucket for head index {head_index}"
            );
        }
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

    #[test]
    fn remainder_keeps_instances_outside_the_instantiated_guard() {
        use crate::native::definedness::{Apartness, check_terms_apart_with_table};
        use crate::native::matcher::{
            MatchOutcome, Substitution, apply_substitution_predicate, conjoin_predicates,
            match_term,
        };

        let mut table = SymbolTable::new(DefinitionEpoch::new(21));
        let sort_int = table.intern_sort("SortInt").id();
        let sort_bool = table.intern_sort("SortBool").id();
        let f = table.intern_symbol(
            "f",
            &[sort_int, sort_int],
            sort_int,
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let c = table.intern_symbol("c", &[sort_int], sort_int, SymbolFlags::CONSTRUCTOR, None);
        let gt = table.intern_symbol(
            "gtInt",
            &[sort_int, sort_int],
            sort_bool,
            SymbolFlags::FUNCTION,
            None,
        );

        let x_id = 0;
        let y_id = 1;
        let x = Term::element_variable(x_id, sort_int);
        let y = Term::element_variable(y_id, sort_int);
        let int = |v: i64| Term::int_literal(sort_int, v);
        let lhs = Term::application(f.clone(), [Term::application(c.clone(), [x.clone()]), x.clone()]);
        let requires = Predicate::equals(
            Term::application(gt, [x, int(0)]),
            Term::bool_literal(sort_bool, true),
        );
        let subject = Term::application(f, [y.clone(), int(1)]);

        let MatchOutcome::SymbolicBranch {
            substitution,
            guard,
        } = match_term(&lhs, &subject, &table)
        else {
            panic!("expected a symbolic branch for f(Y, 1)");
        };
        assert_eq!(
            guard,
            Predicate::equals(y, Term::application(c.clone(), [int(1)]))
        );
        let req = apply_substitution_predicate(&requires, &substitution, &table);
        let combined = conjoin_predicates(vec![guard, req]);
        let remainder = super::negate_guard_quantifying_unbound(&combined, &[(x_id, sort_int)]);
        assert_eq!(remainder, Predicate::not(combined));

        let mut witness = Substitution::new();
        witness.insert(y_id, Term::application(c.clone(), [int(2)]));
        let at_witness = apply_substitution_predicate(&remainder, &witness, &table);
        let mut excluded_eq = None;
        let _ = at_witness.visit_terms(&mut |sub| {
            if let crate::native::term::TermKind::Application { symbol, args } = sub.kind()
                && *symbol == c
                && args.first() == Some(&int(2))
            {
                excluded_eq = Some(sub.clone());
                return std::ops::ControlFlow::Break(());
            }
            std::ops::ControlFlow::Continue(())
        });
        let witness_term = excluded_eq.expect("witness substituted into remainder");
        assert_eq!(
            check_terms_apart_with_table(
                &witness_term,
                &Term::application(c, [int(1)]),
                &table,
                ReadingPolicy::strict(),
            ),
            Apartness::Apart,
            "Y = c(2) must satisfy the remainder"
        );
    }

    #[test]
    fn cross_head_successor_keeps_lhs_rhs_variable_linkage() {
        use crate::native::term::TermKind;

        let mut table = SymbolTable::new(DefinitionEpoch::new(23));
        let sort_s = table.intern_sort("SortS").id();
        let sym_a = table.intern_symbol("a", &[], sort_s, SymbolFlags::CONSTRUCTOR, None);
        let sym_g = table.intern_symbol("g", &[sort_s], sort_s, SymbolFlags::CONSTRUCTOR, None);
        let sym_h = table.intern_symbol("h", &[sort_s], sort_s, SymbolFlags::CONSTRUCTOR, None);
        let sym_k = table.intern_symbol("k", &[sort_s], sort_s, SymbolFlags::NONE, None);
        let var_x = Term::element_variable(0, sort_s);
        let rules = vec![CompiledRule::new(
            RuleId::new(0),
            TheoryKind::Rewrite,
            Term::application(sym_g.clone(), [var_x.clone()]),
            Term::application(sym_h.clone(), [var_x]),
        )];
        let theory = Arc::new(NativeTheory::new(
            Arc::new(table),
            rules,
            digest_bytes(b"cross-head-linkage"),
        ));
        let engine = RewriteEngine::new(theory);
        let initial =
            PatternState::from_term(Term::application(sym_k, [Term::application(sym_a, [])]));
        let out = engine
            .search_bfs(
                initial,
                SearchMode::AllStates,
                &[],
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded().with_max_steps(4),
                CoverageConfig::pruning_summary(),
            )
            .expect("bfs succeeds");

        let linked = out.states.iter().any(|state| {
            let TermKind::Application { symbol, args } = state.term.kind() else {
                return false;
            };
            if *symbol != sym_h || args.len() != 1 {
                return false;
            }
            let rhs_arg = &args[0];
            if !matches!(rhs_arg.kind(), TermKind::Variable { .. }) {
                return false;
            }
            let mut found = false;
            let _ = state.predicate.visit_terms(&mut |sub| {
                if let TermKind::Application {
                    symbol: s,
                    args: sargs,
                } = sub.kind()
                    && *s == sym_g
                    && sargs.first() == Some(rhs_arg)
                {
                    found = true;
                    return std::ops::ControlFlow::Break(());
                }
                std::ops::ControlFlow::Continue(())
            });
            found
        });
        assert!(linked, "cross-head successor lost LHS/RHS variable linkage: {out:?}");
    }

    #[test]
    fn remainder_quantifies_fresh_rule_set_variables() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(22));
        let sort_s = table.intern_sort("SortS").id();
        let wrap = table.intern_symbol(
            "wrap",
            &[sort_s, sort_s],
            sort_s,
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let elem = Term::element_variable(0, sort_s);
        let rule = CompiledRule::new(
            RuleId::new(0),
            TheoryKind::Rewrite,
            Term::application(wrap.clone(), [elem.clone(), Term::set_variable(1, sort_s)]),
            elem,
        );

        let plan = super::FreshPlan::of(&rule);
        let count = plan
            .count()
            .unwrap_or_else(|_| panic!("two rule variables fit u32"));
        let mut scratch = super::WorkerScratch::new(50, super::FreshMode::Eager);
        let start = scratch
            .reserve(count)
            .unwrap_or_else(|_| panic!("two ids fit below u32::MAX"));
        let _ = super::materialize_fresh_rule(&rule, &plan, &mut scratch, start);
        assert_eq!(scratch.fresh_rule_vars, vec![(50, sort_s), (51, sort_s)]);

        let guard = Predicate::equals(
            Term::element_variable(100, sort_s),
            Term::application(
                wrap,
                [Term::element_variable(50, sort_s), Term::set_variable(51, sort_s)],
            ),
        );
        let remainder = super::negate_guard_quantifying_unbound(&guard, &scratch.fresh_rule_vars);
        assert_eq!(
            remainder,
            Predicate::not(Predicate::exists(
                50,
                sort_s,
                Predicate::exists(51, sort_s, guard),
            ))
        );
    }
}
