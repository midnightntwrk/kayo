//! Sound dependency-tracked pruning decisions and bucket-tagged normal-form memo reuse.

use std::hash::{Hash, Hasher};
use std::ops::ControlFlow;

use kayo_kore::ContentDigest;
use rustc_hash::{FxHashMap, FxHashSet, FxHasher};
use serde::{Deserialize, Serialize};

use crate::native::index::{CompiledRule, WILDCARD_HEAD_SYMBOL_INDEX};
use crate::native::patch::TheoryRuleEdit;
use crate::native::rewrite::NativeTheory;
use crate::native::symbol::{Symbol, SymbolFlags, SymbolId};
use crate::native::term::{Term, TermKind};
use crate::request::{ConsultedBucket, EvalTrace, ReadingPolicy, TheoryKind};

/// Default maximum entry count for [`BucketTaggedNormalFormCache`].
pub const DEFAULT_NORMAL_FORM_CACHE_CAPACITY: usize = 16_384;

const TRACKED_PROPERTY_FLAGS: SymbolFlags = SymbolFlags::TOTAL
    .union(SymbolFlags::FUNCTIONAL)
    .union(SymbolFlags::INJECTIVE)
    .union(SymbolFlags::CEIL_FREE);

/// Whether a [`DependencyTrace`] captured every symbol-property read made during its run.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum SymbolAccessRecording {
    /// Symbol-property reads were not (completely) recorded; any property edit forces a rerun.
    #[default]
    NotRecorded,
    /// Every read of every flag in the tracked property set (`TOTAL`, `FUNCTIONAL`, `INJECTIVE`,
    /// `CEIL_FREE`) was recorded. Only a recorder instrumenting all of them may set this.
    Recorded,
}

/// Instrumented dependency trace recorded during a baseline symbolic run for sound pruning.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct DependencyTrace {
    /// Pre-narrowing rule buckets consulted during execution.
    pub consulted_buckets: Vec<ConsultedBucket>,
    /// Symbols whose `TOTAL` property was queried during execution.
    pub accessed_total_symbols: Vec<SymbolId>,
    /// Symbols whose `FUNCTIONAL` property was queried during execution.
    pub accessed_functional_symbols: Vec<SymbolId>,
    /// Count of uncached external SMT queries issued during execution.
    pub smt_queries: u64,
    /// Completeness of the symbol-property access recording above.
    #[serde(default)]
    pub symbol_access: SymbolAccessRecording,
}

impl DependencyTrace {
    /// Creates an empty dependency trace.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            consulted_buckets: Vec::new(),
            accessed_total_symbols: Vec::new(),
            accessed_functional_symbols: Vec::new(),
            smt_queries: 0,
            symbol_access: SymbolAccessRecording::NotRecorded,
        }
    }

    /// Builds a dependency trace seeded from an [`EvalTrace`] and observed SMT query count.
    ///
    /// The evaluator does not instrument symbol-property reads, so the result is
    /// [`SymbolAccessRecording::NotRecorded`].
    #[must_use]
    pub fn from_eval_trace(trace: &EvalTrace, smt_queries: u64) -> Self {
        Self {
            consulted_buckets: trace.consulted_buckets.clone(),
            accessed_total_symbols: Vec::new(),
            accessed_functional_symbols: Vec::new(),
            smt_queries,
            symbol_access: SymbolAccessRecording::NotRecorded,
        }
    }

    /// Records a pre-narrowing [`ConsultedBucket`] consulted during rule lookup.
    pub fn record_consulted_bucket(&mut self, bucket: ConsultedBucket) {
        if !self.consulted_buckets.contains(&bucket) {
            self.consulted_buckets.push(bucket);
        }
    }

    /// Adds `count` to the observed SMT query counter.
    pub const fn record_smt_queries(&mut self, count: u64) {
        self.smt_queries = self.smt_queries.saturating_add(count);
    }

    /// Instrumented accessor for `Symbol::is_total`, recording `symbol.id()` before returning.
    #[must_use]
    pub fn query_symbol_is_total(&mut self, symbol: &Symbol) -> bool {
        let id = symbol.id();
        if !self.accessed_total_symbols.contains(&id) {
            self.accessed_total_symbols.push(id);
        }
        symbol.is_total()
    }

    /// Instrumented accessor for `Symbol::is_functional`, recording `symbol.id()` before returning.
    #[must_use]
    pub fn query_symbol_is_functional(&mut self, symbol: &Symbol) -> bool {
        let id = symbol.id();
        if !self.accessed_functional_symbols.contains(&id) {
            self.accessed_functional_symbols.push(id);
        }
        symbol.is_functional()
    }
}

/// Summary of a theory edit used by [`decide_prune`] to fail closed on every soundness edge case.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct TheoryEditSummary {
    /// Rule buckets modified, added, or removed by the edit.
    pub touched_buckets: Vec<ConsultedBucket>,
    /// `true` when the edit added a rule to a constructor that previously had no equations.
    pub added_to_equation_free_constructor: bool,
    /// `true` when the edit introduced a wildcard or conjunction catch-all rule.
    pub added_wildcard_catch_all: bool,
    /// `true` when the edit added, modified, or removed an `[smt-lemma]` / predicate axiom.
    pub edited_smt_lemma: bool,
    /// Symbols whose `TOTAL`, `FUNCTIONAL`, or related properties changed.
    pub changed_symbol_properties: Vec<SymbolId>,
}

/// Soundness reason requiring a baseline run to be re-executed under a theory edit.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum PruneRerunReason {
    /// At least one bucket consulted during the baseline run overlaps an edited bucket.
    ConsultedBucketTouched,
    /// A new rule was attached to a previously equation-free constructor symbol.
    NewRuleOnEquationFreeConstructor,
    /// A new wildcard or conjunction catch-all rule was added to the theory.
    NewWildcardCatchAllRule,
    /// An SMT lemma changed while the baseline run performed one or more SMT queries.
    SmtLemmaEditedWithSmtQueries,
    /// A symbol whose `total` or `functional` property was accessed changed properties.
    AccessedSymbolPropertyChanged,
    /// Symbol properties changed but the baseline did not record every property read.
    SymbolAccessUntracked,
}

/// Pruning verdict returned by [`decide_prune`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum PruneDecision {
    /// Baseline run outcome is provably unchanged and may be reused directly.
    ReuseBaseline,
    /// Baseline run cannot be soundly reused and must be re-executed.
    MustRerun(PruneRerunReason),
}

impl PruneDecision {
    /// Returns `true` when the baseline outcome may be reused without re-execution.
    #[must_use]
    pub const fn can_reuse(self) -> bool {
        matches!(self, Self::ReuseBaseline)
    }
}

/// Decides soundly whether a baseline run with `trace` may be reused under `edit`.
///
/// Fails closed on all five soundness edge cases:
/// 1. Wildcard or conjunction catch-all rule additions.
/// 2. New rule attached to a previously equation-free constructor.
/// 3. `[smt-lemma]` edit when `trace.smt_queries > 0`.
/// 4. Any property change when `trace.symbol_access` is not
///    [`SymbolAccessRecording::Recorded`], and otherwise a property change on any symbol whose
///    `total` or `functional` property was queried.
/// 5. Overlap between `trace.consulted_buckets` and `edit.touched_buckets` (including
///    higher-priority preemption and wildcard buckets).
#[must_use]
pub fn decide_prune(trace: &DependencyTrace, edit: &TheoryEditSummary) -> PruneDecision {
    if edit.added_wildcard_catch_all {
        return PruneDecision::MustRerun(PruneRerunReason::NewWildcardCatchAllRule);
    }
    if edit.added_to_equation_free_constructor {
        return PruneDecision::MustRerun(PruneRerunReason::NewRuleOnEquationFreeConstructor);
    }
    if edit.edited_smt_lemma && trace.smt_queries > 0 {
        return PruneDecision::MustRerun(PruneRerunReason::SmtLemmaEditedWithSmtQueries);
    }
    if !edit.changed_symbol_properties.is_empty()
        && trace.symbol_access != SymbolAccessRecording::Recorded
    {
        return PruneDecision::MustRerun(PruneRerunReason::SymbolAccessUntracked);
    }
    if edit.changed_symbol_properties.iter().any(|sym| {
        trace.accessed_total_symbols.contains(sym)
            || trace.accessed_functional_symbols.contains(sym)
    }) {
        return PruneDecision::MustRerun(PruneRerunReason::AccessedSymbolPropertyChanged);
    }
    if buckets_intersect(&trace.consulted_buckets, &edit.touched_buckets) {
        return PruneDecision::MustRerun(PruneRerunReason::ConsultedBucketTouched);
    }
    PruneDecision::ReuseBaseline
}

const fn same_theory(left: TheoryKind, right: TheoryKind) -> bool {
    matches!(
        (left, right),
        (TheoryKind::Rewrite, TheoryKind::Rewrite)
            | (TheoryKind::Function, TheoryKind::Function)
            | (TheoryKind::Simplification, TheoryKind::Simplification)
            | (TheoryKind::Ceil, TheoryKind::Ceil)
            | (TheoryKind::Predicate, TheoryKind::Predicate)
            | (TheoryKind::Anywhere, TheoryKind::Anywhere)
    )
}

/// Returns `true` when editing `touched` can affect a rule dispatch that consulted `consulted`.
#[must_use]
pub const fn bucket_is_affected(consulted: ConsultedBucket, touched: ConsultedBucket) -> bool {
    if !same_theory(consulted.theory, touched.theory) {
        return false;
    }
    if consulted.head_symbol_index == WILDCARD_HEAD_SYMBOL_INDEX
        || touched.head_symbol_index == WILDCARD_HEAD_SYMBOL_INDEX
    {
        return true;
    }
    consulted.head_symbol_index == touched.head_symbol_index
        && touched.priority <= consulted.priority
}

/// Returns `true` when any consulted bucket is affected by any touched bucket.
#[must_use]
pub fn buckets_intersect(consulted: &[ConsultedBucket], touched: &[ConsultedBucket]) -> bool {
    consulted.iter().any(|&c| {
        touched
            .iter()
            .any(|&t| bucket_is_affected(c, t))
    })
}

impl TheoryEditSummary {
    /// Conservative summary forcing `MustRerun` on every baseline case (used when non-rule
    /// declarations or global structural axioms changed).
    #[must_use]
    pub fn conservative_rerun_all() -> Self {
        Self {
            touched_buckets: Vec::new(),
            added_to_equation_free_constructor: false,
            added_wildcard_catch_all: true,
            edited_smt_lemma: true,
            changed_symbol_properties: Vec::new(),
        }
    }
}

/// Builds a sound [`TheoryEditSummary`] keyed strictly by symbol name resolved in
/// `base.symbol_table` (never relying on raw `SymbolId`s from a separately internalized theory).
#[must_use]
pub fn summarize_rule_overlay_by_name(
    base: &NativeTheory,
    removed_rules: &[&CompiledRule],
    added_rules: &[&CompiledRule],
) -> TheoryEditSummary {
    let mut acc = EditSummaryAccumulator::default();
    for &rule in removed_rules {
        acc.touched_set.insert(rule_bucket_by_name(base, rule));
        if rule.theory == TheoryKind::Predicate {
            acc.edited_smt_lemma = true;
        }
    }
    for &rule in added_rules {
        let bucket = rule_bucket_by_name(base, rule);
        acc.touched_set.insert(bucket);
        if rule.theory == TheoryKind::Predicate {
            acc.edited_smt_lemma = true;
        }
        if bucket.head_symbol_index == WILDCARD_HEAD_SYMBOL_INDEX {
            acc.added_wildcard_catch_all = true;
        } else if rule.theory != TheoryKind::Rewrite
            && let Some(sym) = base.symbol_table.symbol(SymbolId::new(bucket.head_symbol_index))
            && sym.is_constructor()
            && !sym.is_function()
            && base
                .equation_index
                .bucket(rule.theory, Some(sym.id()))
                .is_none()
        {
            acc.added_to_equation_free_constructor = true;
        }
    }
    acc.finish()
}

fn rule_bucket_by_name(base: &NativeTheory, rule: &CompiledRule) -> ConsultedBucket {
    let head_idx = rule
        .head_symbol
        .and_then(|_| head_symbol_name(&rule.lhs))
        .and_then(|name| base.symbol_table.symbol_by_name(name))
        .map_or(WILDCARD_HEAD_SYMBOL_INDEX, |sym| sym.id().raw());
    ConsultedBucket::new(
        rule.theory,
        head_idx,
        u64::from(rule.effective_priority().raw()),
    )
}

fn head_symbol_name(mut term: &Term) -> Option<&str> {
    loop {
        match term.kind() {
            TermKind::Application { symbol, .. } => return Some(symbol.name()),
            TermKind::As { pattern, .. } => term = pattern,
            _ => return None,
        }
    }
}

/// Builds a sound [`TheoryEditSummary`] describing how `edits` impact `base`.
#[must_use]
pub fn summarize_theory_edits(
    base: &NativeTheory,
    edits: &[TheoryRuleEdit],
) -> TheoryEditSummary {
    let mut acc = EditSummaryAccumulator::default();
    for edit in edits {
        acc.record_edit(base, edit);
    }
    acc.finish()
}

#[derive(Default)]
struct EditSummaryAccumulator {
    touched_set: FxHashSet<ConsultedBucket>,
    changed_props_set: FxHashSet<SymbolId>,
    added_to_equation_free_constructor: bool,
    added_wildcard_catch_all: bool,
    edited_smt_lemma: bool,
}

impl EditSummaryAccumulator {
    fn record_edit(&mut self, base: &NativeTheory, edit: &TheoryRuleEdit) {
        match edit {
            TheoryRuleEdit::Replace {
                rule_id,
                replacement,
            } => {
                if let Some(existing) = base.rule(*rule_id) {
                    self.touched_set.insert(rule_bucket(existing));
                    if existing.theory == TheoryKind::Predicate {
                        self.edited_smt_lemma = true;
                    }
                }
                self.inspect_rule(base, replacement);
            }
            TheoryRuleEdit::Remove { rule_id } => {
                if let Some(existing) = base.rule(*rule_id) {
                    self.touched_set.insert(rule_bucket(existing));
                    if existing.theory == TheoryKind::Predicate {
                        self.edited_smt_lemma = true;
                    }
                }
            }
            TheoryRuleEdit::Add(rule) => {
                self.inspect_rule(base, rule);
            }
        }
    }

    fn inspect_rule(&mut self, base: &NativeTheory, rule: &CompiledRule) {
        self.touched_set.insert(rule_bucket(rule));
        if rule.theory == TheoryKind::Predicate {
            self.edited_smt_lemma = true;
        }
        if rule.head_symbol.is_none() {
            self.added_wildcard_catch_all = true;
        } else if let Some(head_id) = rule.head_symbol
            && rule.theory != TheoryKind::Rewrite
            && let Some(sym) = base.symbol_table.symbol(head_id)
            && sym.is_constructor()
            && !sym.is_function()
            && base.equation_index.bucket(rule.theory, Some(head_id)).is_none()
        {
            self.added_to_equation_free_constructor = true;
        }

        let mut scan = |term: &Term| {
            if let TermKind::Application { symbol, .. } = term.kind()
                && let Some(base_sym) = base
                    .symbol_table
                    .symbol(symbol.id())
                    .filter(|s| s.name() == symbol.name())
                    .or_else(|| base.symbol_table.symbol_by_name(symbol.name()))
                && (base_sym.flags() & TRACKED_PROPERTY_FLAGS)
                    != (symbol.flags() & TRACKED_PROPERTY_FLAGS)
            {
                self.changed_props_set.insert(base_sym.id());
            }
            ControlFlow::Continue(())
        };
        let _ = rule.lhs.visit_terms(&mut scan);
        let _ = rule.rhs.visit_terms(&mut scan);
        let _ = rule.requires.visit_terms(&mut scan);
        let _ = rule.ensures.visit_terms(&mut scan);
    }

    fn finish(self) -> TheoryEditSummary {
        let mut touched_buckets: Vec<ConsultedBucket> = self.touched_set.into_iter().collect();
        touched_buckets.sort();
        let mut changed_symbol_properties: Vec<SymbolId> =
            self.changed_props_set.into_iter().collect();
        changed_symbol_properties.sort_unstable();

        TheoryEditSummary {
            touched_buckets,
            added_to_equation_free_constructor: self.added_to_equation_free_constructor,
            added_wildcard_catch_all: self.added_wildcard_catch_all,
            edited_smt_lemma: self.edited_smt_lemma,
            changed_symbol_properties,
        }
    }
}

fn rule_bucket(rule: &CompiledRule) -> ConsultedBucket {
    let head = rule
        .head_symbol
        .map_or(WILDCARD_HEAD_SYMBOL_INDEX, SymbolId::raw);
    ConsultedBucket::new(rule.theory, head, u64::from(rule.effective_priority().raw()))
}

#[derive(Clone, Debug)]
struct NormalFormCacheKey {
    cached_hash: u64,
    theory_digest: Option<ContentDigest>,
    term: Term,
    policy: ReadingPolicy,
}

impl NormalFormCacheKey {
    fn new(theory_digest: Option<ContentDigest>, term: Term, policy: ReadingPolicy) -> Self {
        let mut hasher = FxHasher::default();
        theory_digest.hash(&mut hasher);
        term.cached_hash().hash(&mut hasher);
        policy.hash(&mut hasher);
        let cached_hash = hasher.finish();
        Self {
            cached_hash,
            theory_digest,
            term,
            policy,
        }
    }
}

impl PartialEq for NormalFormCacheKey {
    fn eq(&self, other: &Self) -> bool {
        self.cached_hash == other.cached_hash
            && self.theory_digest == other.theory_digest
            && self.policy == other.policy
            && (self.term.ptr_eq(&other.term) || self.term == other.term)
    }
}

impl Eq for NormalFormCacheKey {}

impl Hash for NormalFormCacheKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.cached_hash);
    }
}

/// Borrowed normal-form cache hit payload with exact poll/memory/coverage replay metadata.
#[derive(Clone, Copy, Debug)]
pub struct CachedNormalFormHit<'a> {
    /// Cached simplified normal form.
    pub normal_form: &'a Term,
    /// Pre-narrowing rule buckets consulted while producing `normal_form`.
    pub consulted_buckets: &'a [ConsultedBucket],
    /// Deterministically sorted rule identifiers hit while producing `normal_form`.
    pub hit_rules: &'a [u32],
    /// Exact poll count consumed to produce `normal_form`.
    pub polls: u64,
    /// Exact host allocation bytes charged while producing `normal_form`.
    pub allocated_bytes: u64,
}

#[derive(Clone, Debug)]
struct CachedNormalForm {
    normal_form: Term,
    consulted_buckets: Box<[ConsultedBucket]>,
    hit_rules: Box<[u32]>,
    polls: u64,
    allocated_bytes: u64,
}

/// Bucket-tagged normal-form memo cache enabling sound intra-step and cross-mutant reuse.
///
/// Entries are keyed by `(theory_digest, Term, ReadingPolicy)` using `Term`'s cached `u64` hash
/// and `Term::ptr_eq` fast path, and tagged with the pre-narrowing [`ConsultedBucket`]s consulted
/// during simplification so [`Self::invalidate_buckets`] or [`Self::fork_invalidated_for_theory`]
/// drops ONLY affected entries without mutating shared parent caches.
#[derive(Clone, Debug)]
pub struct BucketTaggedNormalFormCache {
    max_entries: usize,
    entries: FxHashMap<NormalFormCacheKey, CachedNormalForm>,
}

impl Default for BucketTaggedNormalFormCache {
    fn default() -> Self {
        Self::new()
    }
}

impl BucketTaggedNormalFormCache {
    /// Creates a new cache with [`DEFAULT_NORMAL_FORM_CACHE_CAPACITY`].
    #[must_use]
    pub fn new() -> Self {
        Self::with_capacity(DEFAULT_NORMAL_FORM_CACHE_CAPACITY)
    }

    /// Creates a new cache bounded to at most `max_entries` cached normal forms.
    #[must_use]
    pub fn with_capacity(max_entries: usize) -> Self {
        Self {
            max_entries,
            entries: FxHashMap::default(),
        }
    }

    /// Returns the number of cached normal-form entries.
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` when the cache contains no entries.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Returns the configured maximum entry capacity.
    #[must_use]
    pub const fn capacity(&self) -> usize {
        self.max_entries
    }

    /// Looks up the cached normal form for `(term, policy)` (untagged theory digest).
    #[must_use]
    pub fn lookup(&self, term: &Term, policy: ReadingPolicy) -> Option<&Term> {
        let key = NormalFormCacheKey::new(None, term.clone(), policy);
        self.entries.get(&key).map(|entry| &entry.normal_form)
    }

    /// Looks up both the cached normal form and its consulted dependency buckets for
    /// `(term, policy)` (untagged theory digest).
    #[must_use]
    pub fn lookup_with_buckets(
        &self,
        term: &Term,
        policy: ReadingPolicy,
    ) -> Option<(&Term, &[ConsultedBucket])> {
        let key = NormalFormCacheKey::new(None, term.clone(), policy);
        self.entries
            .get(&key)
            .map(|entry| (&entry.normal_form, entry.consulted_buckets.as_ref()))
    }

    /// Looks up a theory-digest-keyed cached normal form with full `(polls, memory, coverage)`
    /// replay metadata.
    #[must_use]
    pub fn lookup_for_theory(
        &self,
        theory_digest: ContentDigest,
        term: &Term,
        policy: ReadingPolicy,
    ) -> Option<CachedNormalFormHit<'_>> {
        let key = NormalFormCacheKey::new(Some(theory_digest), term.clone(), policy);
        self.entries.get(&key).map(|entry| CachedNormalFormHit {
            normal_form: &entry.normal_form,
            consulted_buckets: entry.consulted_buckets.as_ref(),
            hit_rules: entry.hit_rules.as_ref(),
            polls: entry.polls,
            allocated_bytes: entry.allocated_bytes,
        })
    }

    /// Inserts `(normal_form, consulted_buckets)` keyed by `(term, policy)`.
    pub fn insert(
        &mut self,
        term: Term,
        policy: ReadingPolicy,
        normal_form: Term,
        consulted_buckets: Box<[ConsultedBucket]>,
    ) {
        self.insert_inner(
            None,
            term,
            policy,
            normal_form,
            consulted_buckets,
            Box::new([]),
            0,
            0,
        );
    }

    /// Inserts a theory-digest-keyed normal form with full `(polls, memory, coverage)` replay
    /// metadata.
    #[expect(
        clippy::too_many_arguments,
        reason = "stores exact replay metadata (digest, policy, normal form, buckets, hits, polls, bytes)"
    )]
    pub fn insert_for_theory(
        &mut self,
        theory_digest: ContentDigest,
        term: Term,
        policy: ReadingPolicy,
        normal_form: Term,
        consulted_buckets: Box<[ConsultedBucket]>,
        hit_rules: Box<[u32]>,
        polls: u64,
        allocated_bytes: u64,
    ) {
        self.insert_inner(
            Some(theory_digest),
            term,
            policy,
            normal_form,
            consulted_buckets,
            hit_rules,
            polls,
            allocated_bytes,
        );
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "internal insertion helper backing both insert and insert_for_theory"
    )]
    fn insert_inner(
        &mut self,
        theory_digest: Option<ContentDigest>,
        term: Term,
        policy: ReadingPolicy,
        normal_form: Term,
        consulted_buckets: Box<[ConsultedBucket]>,
        hit_rules: Box<[u32]>,
        polls: u64,
        allocated_bytes: u64,
    ) {
        if self.max_entries == 0 {
            return;
        }
        let key = NormalFormCacheKey::new(theory_digest, term, policy);
        if !self.entries.contains_key(&key) && self.entries.len() >= self.max_entries {
            self.entries.clear();
        }
        self.entries.insert(
            key,
            CachedNormalForm {
                normal_form,
                consulted_buckets,
                hit_rules,
                polls,
                allocated_bytes,
            },
        );
    }

    /// Returns a copy-on-write child cache containing ONLY entries unaffected by `touched`,
    /// re-keyed under `target_theory_digest` so parallel mutants reuse unaffected baseline entries
    /// without mutating or leaking into sibling caches.
    #[must_use]
    pub fn fork_invalidated_for_theory(
        &self,
        touched: &[ConsultedBucket],
        target_theory_digest: ContentDigest,
    ) -> Self {
        let mut child = FxHashMap::default();
        for (key, entry) in &self.entries {
            if !touched.is_empty() && buckets_intersect(&entry.consulted_buckets, touched) {
                continue;
            }
            let rekeyed =
                NormalFormCacheKey::new(Some(target_theory_digest), key.term.clone(), key.policy);
            child.insert(rekeyed, entry.clone());
        }
        Self {
            max_entries: self.max_entries,
            entries: child,
        }
    }

    /// Invalidates ONLY cached normal forms whose consulted buckets intersect `touched`,
    /// returning the number of removed entries.
    pub fn invalidate_buckets(&mut self, touched: &[ConsultedBucket]) -> usize {
        if touched.is_empty() || self.entries.is_empty() {
            return 0;
        }
        let before = self.entries.len();
        self.entries
            .retain(|_, entry| !buckets_intersect(&entry.consulted_buckets, touched));
        before.saturating_sub(self.entries.len())
    }

    /// Removes all cached entries, returning the number of cleared entries.
    pub fn clear(&mut self) -> usize {
        let removed = self.entries.len();
        self.entries.clear();
        removed
    }
}

#[cfg(test)]
mod tests {
    use super::{
        BucketTaggedNormalFormCache, DependencyTrace, PruneDecision, PruneRerunReason,
        SymbolAccessRecording, TheoryEditSummary, decide_prune,
    };
    use crate::native::symbol::{DefinitionEpoch, SymbolFlags, SymbolTable};
    use crate::native::term::Term;
    use crate::request::{ConsultedBucket, ReadingPolicy, TheoryKind};

    #[test]
    #[expect(clippy::too_many_lines, reason = "covers baseline reuse and all five fail-closed prune reasons")]
    fn decide_prune_reuses_baseline_on_disjoint_edit_and_fails_closed_on_all_five_reasons() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(601));
        let sort_int = table.intern_sort("SortInt").id();
        let sym_f = table.intern_symbol(
            "f",
            &[sort_int],
            sort_int,
            SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
            None,
        );
        let sym_g = table.intern_symbol(
            "g",
            &[sort_int],
            sort_int,
            SymbolFlags::FUNCTION | SymbolFlags::FUNCTIONAL,
            None,
        );
        let sym_unrelated = table.intern_symbol(
            "unrelated",
            &[sort_int],
            sort_int,
            SymbolFlags::FUNCTION,
            None,
        );

        let mut trace = DependencyTrace::new();
        trace.record_consulted_bucket(ConsultedBucket::new(TheoryKind::Function, sym_f.id().raw(), 50));
        assert!(trace.query_symbol_is_total(&sym_f));
        assert!(trace.query_symbol_is_functional(&sym_g));
        trace.record_smt_queries(2);

        // Disjoint edit -> ReuseBaseline
        let disjoint_edit = TheoryEditSummary {
            touched_buckets: vec![ConsultedBucket::new(
                TheoryKind::Function,
                sym_unrelated.id().raw(),
                50,
            )],
            ..TheoryEditSummary::default()
        };
        assert_eq!(decide_prune(&trace, &disjoint_edit), PruneDecision::ReuseBaseline);
        assert!(decide_prune(&trace, &disjoint_edit).can_reuse());

        // 1. ConsultedBucketTouched (same bucket or higher priority on same head)
        let touched_bucket_edit = TheoryEditSummary {
            touched_buckets: vec![ConsultedBucket::new(
                TheoryKind::Function,
                sym_f.id().raw(),
                10,
            )],
            ..TheoryEditSummary::default()
        };
        assert_eq!(
            decide_prune(&trace, &touched_bucket_edit),
            PruneDecision::MustRerun(PruneRerunReason::ConsultedBucketTouched)
        );

        // 2. NewRuleOnEquationFreeConstructor
        let ctor_edit = TheoryEditSummary {
            added_to_equation_free_constructor: true,
            ..TheoryEditSummary::default()
        };
        assert_eq!(
            decide_prune(&trace, &ctor_edit),
            PruneDecision::MustRerun(PruneRerunReason::NewRuleOnEquationFreeConstructor)
        );

        // 3. NewWildcardCatchAllRule
        let wildcard_edit = TheoryEditSummary {
            added_wildcard_catch_all: true,
            ..TheoryEditSummary::default()
        };
        assert_eq!(
            decide_prune(&trace, &wildcard_edit),
            PruneDecision::MustRerun(PruneRerunReason::NewWildcardCatchAllRule)
        );

        // 4. SmtLemmaEditedWithSmtQueries (must rerun when smt_queries > 0, reusable when 0)
        let smt_edit = TheoryEditSummary {
            edited_smt_lemma: true,
            ..TheoryEditSummary::default()
        };
        assert_eq!(
            decide_prune(&trace, &smt_edit),
            PruneDecision::MustRerun(PruneRerunReason::SmtLemmaEditedWithSmtQueries)
        );
        let mut zero_smt_trace = trace.clone();
        zero_smt_trace.smt_queries = 0;
        assert_eq!(
            decide_prune(&zero_smt_trace, &smt_edit),
            PruneDecision::ReuseBaseline
        );

        // 5. AccessedSymbolPropertyChanged (both total and functional tracked accessors)
        let mut recorded = trace.clone();
        recorded.symbol_access = SymbolAccessRecording::Recorded;
        let prop_change_total = TheoryEditSummary {
            changed_symbol_properties: vec![sym_f.id()],
            ..TheoryEditSummary::default()
        };
        assert_eq!(
            decide_prune(&recorded, &prop_change_total),
            PruneDecision::MustRerun(PruneRerunReason::AccessedSymbolPropertyChanged)
        );

        let prop_change_functional = TheoryEditSummary {
            changed_symbol_properties: vec![sym_g.id()],
            ..TheoryEditSummary::default()
        };
        assert_eq!(
            decide_prune(&recorded, &prop_change_functional),
            PruneDecision::MustRerun(PruneRerunReason::AccessedSymbolPropertyChanged)
        );

        let prop_change_unaccessed = TheoryEditSummary {
            changed_symbol_properties: vec![sym_unrelated.id()],
            ..TheoryEditSummary::default()
        };
        assert_eq!(
            decide_prune(&recorded, &prop_change_unaccessed),
            PruneDecision::ReuseBaseline
        );
    }

    #[test]
    fn property_change_without_recording_reruns() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(604));
        let sort_int = table.intern_sort("SortInt").id();
        let sym_f = table.intern_symbol("f", &[sort_int], sort_int, SymbolFlags::FUNCTION, None);
        let sym_h = table.intern_symbol("h", &[sort_int], sort_int, SymbolFlags::FUNCTION, None);

        let trace = DependencyTrace {
            consulted_buckets: vec![ConsultedBucket::new(TheoryKind::Function, sym_f.id().raw(), 50)],
            ..DependencyTrace::new()
        };
        assert_eq!(trace.symbol_access, SymbolAccessRecording::NotRecorded);
        let edit = TheoryEditSummary {
            changed_symbol_properties: vec![sym_h.id()],
            ..TheoryEditSummary::default()
        };
        assert_eq!(
            decide_prune(&trace, &edit),
            PruneDecision::MustRerun(PruneRerunReason::SymbolAccessUntracked)
        );

        let from_eval = DependencyTrace::from_eval_trace(&crate::request::EvalTrace::default(), 0);
        assert_eq!(
            decide_prune(&from_eval, &edit),
            PruneDecision::MustRerun(PruneRerunReason::SymbolAccessUntracked)
        );
    }

    #[test]
    fn head_rule_added_at_wildcard_only_priority_reruns() {
        use crate::native::index::{
            CompiledRule, RuleId, RuleIndex, RulePriority, WILDCARD_HEAD_SYMBOL_INDEX,
        };

        let mut table = SymbolTable::new(DefinitionEpoch::new(605));
        let sort_int = table.intern_sort("SortInt").id();
        let sym_a = table.intern_symbol("a", &[sort_int], sort_int, SymbolFlags::FUNCTION, None);
        let x = Term::element_variable(0, sort_int);

        let head_rule = CompiledRule::new(
            RuleId::new(0),
            TheoryKind::Rewrite,
            Term::application(sym_a.clone(), [Term::int_literal(sort_int, 7_i64)]),
            Term::int_literal(sort_int, 1_i64),
        )
        .with_priority(RulePriority::new(50));
        let wildcard_rule = CompiledRule::new(
            RuleId::new(1),
            TheoryKind::Rewrite,
            x,
            Term::int_literal(sort_int, 2_i64),
        )
        .with_priority(RulePriority::new(60));
        let index = RuleIndex::build(&[head_rule, wildcard_rule]);

        let mut consulted = Vec::new();
        let subject = [Term::int_literal(sort_int, 8_i64)];
        let _ = index.lookup_candidates_for_args(
            TheoryKind::Rewrite,
            Some(sym_a.id()),
            &subject,
            Some(&mut consulted),
        );
        let head_at_60 = ConsultedBucket::new(TheoryKind::Rewrite, sym_a.id().raw(), 60);
        assert!(consulted.contains(&head_at_60));
        assert!(consulted.contains(&ConsultedBucket::new(
            TheoryKind::Rewrite,
            WILDCARD_HEAD_SYMBOL_INDEX,
            60,
        )));

        let baseline = DependencyTrace {
            consulted_buckets: vec![
                head_at_60,
                ConsultedBucket::new(TheoryKind::Rewrite, WILDCARD_HEAD_SYMBOL_INDEX, 60),
            ],
            ..DependencyTrace::new()
        };
        let edit = TheoryEditSummary {
            touched_buckets: vec![head_at_60],
            ..TheoryEditSummary::default()
        };
        assert_eq!(
            decide_prune(&baseline, &edit),
            PruneDecision::MustRerun(PruneRerunReason::ConsultedBucketTouched)
        );
    }

    #[test]
    fn bucket_tagged_normal_form_cache_selectively_invalidates_only_touched_entries() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(602));
        let sort_int = table.intern_sort("SortInt").id();
        let sym_f = table.intern_symbol("f", &[sort_int], sort_int, SymbolFlags::FUNCTION, None);
        let sym_g = table.intern_symbol("g", &[sort_int], sort_int, SymbolFlags::FUNCTION, None);

        let f_call = Term::application(sym_f.clone(), [Term::int_literal(sort_int, 1_i64)]);
        let g_call = Term::application(sym_g.clone(), [Term::int_literal(sort_int, 2_i64)]);
        let nf_f = Term::int_literal(sort_int, 10_i64);
        let nf_g = Term::int_literal(sort_int, 20_i64);

        let bucket_f = ConsultedBucket::new(TheoryKind::Function, sym_f.id().raw(), 50);
        let bucket_g = ConsultedBucket::new(TheoryKind::Function, sym_g.id().raw(), 50);

        let mut cache = BucketTaggedNormalFormCache::new();
        cache.insert(
            f_call.clone(),
            ReadingPolicy::strict(),
            nf_f.clone(),
            Box::new([bucket_f]),
        );
        cache.insert(
            g_call.clone(),
            ReadingPolicy::strict(),
            nf_g.clone(),
            Box::new([bucket_g]),
        );

        assert_eq!(cache.len(), 2);
        assert_eq!(cache.lookup(&f_call, ReadingPolicy::strict()), Some(&nf_f));
        assert_eq!(cache.lookup(&g_call, ReadingPolicy::strict()), Some(&nf_g));
        assert_eq!(cache.lookup(&f_call, ReadingPolicy::strict_abort_open()), None);

        // Editing bucket_f invalidates ONLY f_call, leaving g_call warm for cross-mutant reuse.
        let invalidated = cache.invalidate_buckets(&[bucket_f]);
        assert_eq!(invalidated, 1);
        assert_eq!(cache.len(), 1);
        assert_eq!(cache.lookup(&f_call, ReadingPolicy::strict()), None);
        assert_eq!(cache.lookup(&g_call, ReadingPolicy::strict()), Some(&nf_g));
    }

    #[test]
    fn exhausted_head_sentinel_triggers_must_rerun_when_owise_rule_is_added() {
        use crate::native::index::EXHAUSTED_PRIORITY;

        let mut table = SymbolTable::new(DefinitionEpoch::new(603));
        let sort_int = table.intern_sort("SortInt").id();
        let sym_f = table.intern_symbol("f", &[sort_int], sort_int, SymbolFlags::FUNCTION, None);

        let owise_edit = TheoryEditSummary {
            touched_buckets: vec![ConsultedBucket::new(
                TheoryKind::Function,
                sym_f.id().raw(),
                200,
            )],
            ..TheoryEditSummary::default()
        };

        // Case 1: Baseline matched at prio 50 (never fell through -> no EXHAUSTED_PRIORITY).
        // Adding [owise] (prio 200) CANNOT preempt prio 50 -> ReuseBaseline!
        let matched_trace = DependencyTrace {
            consulted_buckets: vec![ConsultedBucket::new(
                TheoryKind::Function,
                sym_f.id().raw(),
                50,
            )],
            ..DependencyTrace::new()
        };
        assert_eq!(
            decide_prune(&matched_trace, &owise_edit),
            PruneDecision::ReuseBaseline
        );

        // Case 2: Baseline fell through prio 50 without matching (recorded EXHAUSTED_PRIORITY).
        // Adding [owise] (prio 200) WILL now fire -> MustRerun!
        let stuck_trace = DependencyTrace {
            consulted_buckets: vec![
                ConsultedBucket::new(TheoryKind::Function, sym_f.id().raw(), 50),
                ConsultedBucket::new(TheoryKind::Function, sym_f.id().raw(), EXHAUSTED_PRIORITY),
            ],
            ..DependencyTrace::new()
        };
        assert_eq!(
            decide_prune(&stuck_trace, &owise_edit),
            PruneDecision::MustRerun(PruneRerunReason::ConsultedBucketTouched)
        );
    }
}
