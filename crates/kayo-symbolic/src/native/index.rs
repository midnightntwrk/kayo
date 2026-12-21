//! Flat priority-grouped rule buckets and symbolic-sound first-argument discrimination tree
//! indexing with sound consulted-bucket dependency recording.

use std::collections::BTreeMap;
use std::ops::ControlFlow;
use std::sync::Arc;

use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};

use crate::native::predicate::Predicate;
use crate::native::symbol::{SortId, SymbolId};
use crate::native::term::{Term, TermKind};
use crate::native::vm::RuleProgram;
use crate::request::{ConsultedBucket, TheoryKind};

/// Default numeric priority assigned to rules without an explicit priority attribute.
pub const DEFAULT_RULE_PRIORITY: u32 = 50;

/// Numeric priority assigned to `[owise]` rules in KORE (`200`).
pub const OWISE_PRIORITY: u32 = 200;

/// Sentinel head symbol index recorded in [`ConsultedBucket`] when consulting wildcard-head rules.
pub const WILDCARD_HEAD_SYMBOL_INDEX: u32 = u32::MAX;

/// Sentinel priority recorded in [`ConsultedBucket`] when dispatch on a head symbol exhausts all
/// priority tiers without matching (so adding a lower-priority `[owise]` rule invalidates pruning).
pub const EXHAUSTED_PRIORITY: u64 = u64::MAX;

const THEORY_COUNT: usize = 6;

const fn theory_slot(theory: TheoryKind) -> usize {
    match theory {
        TheoryKind::Rewrite => 0,
        TheoryKind::Function => 1,
        TheoryKind::Simplification => 2,
        TheoryKind::Ceil => 3,
        TheoryKind::Predicate => 4,
        TheoryKind::Anywhere => 5,
    }
}

/// Dense identifier indexing into a theory's flat compiled rule slice.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct RuleId(
    /// Raw dense rule identifier.
    pub u32,
);

impl RuleId {
    /// Creates a rule identifier from a raw `u32`.
    #[must_use]
    pub const fn new(raw: u32) -> Self {
        Self(raw)
    }

    /// Returns the raw `u32` rule identifier.
    #[must_use]
    pub const fn raw(self) -> u32 {
        self.0
    }

    /// Returns this identifier as a slice index.
    #[must_use]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Rule dispatch priority where smaller integers represent higher priority.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct RulePriority(
    /// Raw priority value (`u32::MAX` for `[owise]`).
    pub u32,
);

impl RulePriority {
    /// Default priority (`50`) for rules without an explicit priority attribute.
    pub const DEFAULT: Self = Self(DEFAULT_RULE_PRIORITY);

    /// Lowest priority (`u32::MAX`) reserved for `[owise]` rules.
    pub const OWISE: Self = Self(OWISE_PRIORITY);

    /// Creates a rule priority from a raw `u32`.
    #[must_use]
    pub const fn new(raw: u32) -> Self {
        Self(raw)
    }

    /// Returns the raw `u32` priority value.
    #[must_use]
    pub const fn raw(self) -> u32 {
        self.0
    }

    /// Returns `true` when this priority equals [`OWISE_PRIORITY`].
    #[must_use]
    pub const fn is_otherwise(self) -> bool {
        self.0 == OWISE_PRIORITY
    }
}

impl Default for RulePriority {
    fn default() -> Self {
        Self::DEFAULT
    }
}

/// Compiled native symbolic equation or rewrite rule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledRule {
    /// Dense rule identifier.
    pub id: RuleId,
    /// Theory partition to which this rule belongs.
    pub theory: TheoryKind,
    /// Numeric dispatch priority (lower value means higher priority).
    pub priority: RulePriority,
    /// Left-hand side pattern matched against candidate terms.
    pub lhs: Term,
    /// Right-hand side replacement template.
    pub rhs: Term,
    /// Path-condition guard required for the rule to fire.
    pub requires: Predicate,
    /// Post-condition conjoined into the path condition after the rule fires.
    pub ensures: Predicate,
    /// Interned head symbol of `lhs`, or `None` for wildcard-head rules.
    pub head_symbol: Option<SymbolId>,
    /// Whether this rule carries the `[owise]` fallback attribute.
    pub is_otherwise: bool,
    /// Whether this equation is a trivial self-equation (`f(x) = f(x)` with trivial ensures)
    /// that applies and blocks lower-priority rules without rewriting.
    pub is_self_equation: bool,
    /// Optional K rule label attribute (for diagnostics and poll profiling).
    pub label: Option<Arc<str>>,
    /// Optional compiled strictly-symbolic register bytecode program (`WB-01`).
    pub bytecode: Option<Arc<RuleProgram>>,
}

impl CompiledRule {
    /// Creates a compiled rule with default priority, trivial `requires`/`ensures`, and
    /// automatically extracted `head_symbol` from `lhs`.
    #[must_use]
    pub fn new(id: RuleId, theory: TheoryKind, lhs: Term, rhs: Term) -> Self {
        let head_symbol = extract_head_symbol(&lhs);
        Self {
            id,
            theory,
            priority: RulePriority::DEFAULT,
            lhs,
            rhs,
            requires: Predicate::truth(),
            ensures: Predicate::truth(),
            head_symbol,
            is_otherwise: false,
            is_self_equation: false,
            label: None,
            bytecode: None,
        }
    }

    /// Compiles and attaches a [`RuleProgram`] when this rule is eligible for register VM execution.
    pub fn compile_bytecode(&mut self) {
        self.bytecode = RuleProgram::compile(self).map(Arc::new);
    }

    /// Attaches an optional K rule label attribute.
    #[must_use]
    pub fn with_label(mut self, label: Option<Arc<str>>) -> Self {
        self.label = label;
        self
    }

    /// Marks this rule as a self-equation (`lhs == rhs` with trivial `ensures`).
    #[must_use]
    pub const fn with_self_equation(mut self, is_self_equation: bool) -> Self {
        self.is_self_equation = is_self_equation;
        self
    }

    /// Sets an explicit numeric dispatch priority.
    #[must_use]
    pub const fn with_priority(mut self, priority: RulePriority) -> Self {
        self.priority = priority;
        self
    }

    /// Marks this rule as `[owise]` (assigning [`RulePriority::OWISE`] when no explicit priority
    /// was set).
    #[must_use]
    pub const fn with_otherwise(mut self, is_otherwise: bool) -> Self {
        self.is_otherwise = is_otherwise;
        if is_otherwise && self.priority.0 == DEFAULT_RULE_PRIORITY {
            self.priority = RulePriority::OWISE;
        }
        self
    }

    /// Sets the rule's `requires` side-condition predicate.
    #[must_use]
    pub fn with_requires(mut self, requires: Predicate) -> Self {
        self.requires = requires;
        self
    }

    /// Sets the rule's `ensures` post-condition predicate.
    #[must_use]
    pub fn with_ensures(mut self, ensures: Predicate) -> Self {
        self.ensures = ensures;
        self
    }

    /// Returns the effective priority used for group ordering.
    #[must_use]
    pub const fn effective_priority(&self) -> RulePriority {
        self.priority
    }

    /// Returns the `pos`-th argument of `lhs` when `lhs` is a symbol application with at least
    /// `pos + 1` arguments.
    #[must_use]
    pub fn lhs_arg(&self, pos: usize) -> Option<&Term> {
        match self.lhs.kind() {
            TermKind::Application { args, .. } => args.get(pos),
            _ => None,
        }
    }

    /// Returns the first argument of `lhs` when `lhs` is a symbol application with at least one
    /// argument.
    #[must_use]
    pub fn first_lhs_arg(&self) -> Option<&Term> {
        self.lhs_arg(0)
    }
}

/// Extracts the head [`SymbolId`] of `term` when it is an application (unwrapping `#as` aliases).
#[must_use]
pub fn extract_head_symbol(mut term: &Term) -> Option<SymbolId> {
    loop {
        match term.kind() {
            TermKind::Application { symbol, .. } => return Some(symbol.id()),
            TermKind::As { pattern, .. } => term = pattern,
            _ => return None,
        }
    }
}

/// Maximum argument positions (`arg0..arg2`) inspected by the multi-position discrimination index.
const MAX_INDEXED_ARGS: usize = 3;

/// Minimum rule count in a primary exact bucket before constructing a secondary discrimination
/// index on another argument position.
const SECONDARY_INDEX_THRESHOLD: usize = 8;

/// Symbolic-sound argument literal or constructor discrimination key.
///
/// Variables, function calls, overloaded symbols, nested injections, collections, and out-of-range
/// integers always map to [`DiscriminationKey::Wildcard`] so symbolic arguments soundly consult
/// every candidate rule in the priority group.
///
/// Single-hop subsort injections `inj{from, to}(inner)` are looked through ONLY when `from` is
/// recorded in the key (requiring exact `from`-sort agreement) and `inner` itself has a pure,
/// non-overloaded literal or constructor key.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum DiscriminationKey {
    /// Inline 64-bit integer literal (`\dv{SortInt}`).
    IntLit(i64),
    /// Boolean literal (`\dv{SortBool}`).
    BoolLit(bool),
    /// String literal (`\dv{SortString}`).
    StringLit(Arc<str>),
    /// General domain value literal (`\dv{sort}("value")`).
    DomainLit {
        /// Domain sort identifier.
        sort: SortId,
        /// Unquoted domain value payload.
        value: Arc<str>,
    },
    /// Pure, non-overloaded constructor symbol head.
    Constructor(SymbolId),
    /// Single-hop `inj{from, _}(IntLit)` where `from` must match identically.
    InjIntLit {
        /// Exact source subsort of the injection.
        from: SortId,
        /// Integer literal payload.
        value: i64,
    },
    /// Single-hop `inj{from, _}(BoolLit)` where `from` must match identically.
    InjBoolLit {
        /// Exact source subsort of the injection.
        from: SortId,
        /// Boolean literal payload.
        value: bool,
    },
    /// Single-hop `inj{from, _}(StringLit)` where `from` must match identically.
    InjStringLit {
        /// Exact source subsort of the injection.
        from: SortId,
        /// String literal payload.
        value: Arc<str>,
    },
    /// Single-hop `inj{from, _}(DomainLit)` where `from` must match identically.
    InjDomainLit {
        /// Exact source subsort of the injection.
        from: SortId,
        /// Domain sort identifier.
        sort: SortId,
        /// Unquoted domain value payload.
        value: Arc<str>,
    },
    /// Single-hop `inj{from, _}(Constructor)` where `from` matches identically and the child head
    /// is a pure, non-overloaded constructor.
    InjConstructor {
        /// Exact source subsort of the injection.
        from: SortId,
        /// Pure non-overloaded constructor symbol identifier.
        symbol: SymbolId,
    },
    /// Wildcard key representing variables, non-constructor calls, overloaded symbols, or complex
    /// terms.
    Wildcard,
}

impl DiscriminationKey {
    fn from_uninjected_term(mut term: &Term) -> Self {
        while let TermKind::As { pattern, .. } = term.kind() {
            term = pattern;
        }
        match term.kind() {
            TermKind::Int(value) => value.to_i64().map_or(Self::Wildcard, Self::IntLit),
            TermKind::Bool(value) => Self::BoolLit(*value),
            TermKind::String(value) => Self::StringLit(Arc::clone(value)),
            TermKind::DomainValue { sort, value } => {
                if kayo_hooks::FloatLiteral::parse(value)
                    .is_ok_and(|lit| lit.infinity_sign().is_some())
                {
                    Self::Wildcard
                } else {
                    Self::DomainLit {
                        sort: *sort,
                        value: Arc::clone(value),
                    }
                }
            }
            TermKind::Application { symbol, .. }
                if symbol.is_constructor()
                    && !symbol.is_function()
                    && !symbol.is_macro()
                    && !symbol.is_overloaded() =>
            {
                Self::Constructor(symbol.id())
            }
            TermKind::Variable { .. }
            | TermKind::Bytes(_)
            | TermKind::Application { .. }
            | TermKind::BuiltinList { .. }
            | TermKind::BuiltinSet { .. }
            | TermKind::BuiltinMap { .. }
            | TermKind::Injection { .. }
            | TermKind::As { .. }
            | TermKind::Bottom { .. } => Self::Wildcard,
        }
    }

    /// Computes the symbolic-sound discrimination key for a pattern or subject term.
    #[must_use]
    pub fn from_term(mut term: &Term) -> Self {
        while let TermKind::As { pattern, .. } = term.kind() {
            term = pattern;
        }
        if let TermKind::Injection { from, child, .. } = term.kind() {
            return match Self::from_uninjected_term(child) {
                Self::IntLit(value) => Self::InjIntLit { from: *from, value },
                Self::BoolLit(value) => Self::InjBoolLit { from: *from, value },
                Self::StringLit(value) => Self::InjStringLit { from: *from, value },
                Self::DomainLit { sort, value } => Self::InjDomainLit {
                    from: *from,
                    sort,
                    value,
                },
                Self::Constructor(symbol) => Self::InjConstructor {
                    from: *from,
                    symbol,
                },
                _ => Self::Wildcard,
            };
        }
        Self::from_uninjected_term(term)
    }

    /// Returns `true` when this key is [`DiscriminationKey::Wildcard`].
    #[must_use]
    pub const fn is_wildcard(&self) -> bool {
        matches!(self, Self::Wildcard)
    }
}

/// Pre-merged discrimination map narrowing ground literal/constructor arguments while preserving
/// exact rule order and wildcard fallback rules, with optional second-argument refinement for
/// crowded buckets.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DiscriminationIndex {
    position: usize,
    exact: FxHashMap<DiscriminationKey, Box<[RuleId]>>,
    secondary: FxHashMap<DiscriminationKey, SecondaryDiscrimination>,
    wildcard_rules: Box<[RuleId]>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct SecondaryDiscrimination {
    position: usize,
    exact: FxHashMap<DiscriminationKey, Box<[RuleId]>>,
    wildcard_rules: Box<[RuleId]>,
}

impl SecondaryDiscrimination {
    fn build(
        position: usize,
        rule_ids: &[RuleId],
        key_lookup: &FxHashMap<RuleId, [DiscriminationKey; MAX_INDEXED_ARGS]>,
    ) -> Option<Self> {
        let mut has_exact = false;
        let mut wildcard_rules = Vec::new();
        let mut exact_buckets: FxHashMap<DiscriminationKey, Vec<RuleId>> = FxHashMap::default();

        for &rule_id in rule_ids {
            let key = key_lookup
                .get(&rule_id)
                .map_or(&DiscriminationKey::Wildcard, |keys| &keys[position]);
            if key.is_wildcard() {
                wildcard_rules.push(rule_id);
            } else {
                has_exact = true;
                exact_buckets.entry(key.clone()).or_default();
            }
        }
        if !has_exact {
            return None;
        }
        for &rule_id in rule_ids {
            let key = key_lookup
                .get(&rule_id)
                .map_or(&DiscriminationKey::Wildcard, |keys| &keys[position]);
            if key.is_wildcard() {
                for bucket in exact_buckets.values_mut() {
                    bucket.push(rule_id);
                }
            } else if let Some(bucket) = exact_buckets.get_mut(key) {
                bucket.push(rule_id);
            }
        }
        let exact = exact_buckets
            .into_iter()
            .map(|(k, v)| (k, v.into_boxed_slice()))
            .collect();
        Some(Self {
            position,
            exact,
            wildcard_rules: wildcard_rules.into_boxed_slice(),
        })
    }

    fn lookup<'a>(&'a self, args: &[Term], fallback: &'a [RuleId]) -> &'a [RuleId] {
        let Some(arg) = args.get(self.position) else {
            return fallback;
        };
        let key = DiscriminationKey::from_term(arg);
        if key.is_wildcard() {
            return fallback;
        }
        self.exact.get(&key).map_or(&self.wildcard_rules, Box::as_ref)
    }
}

impl DiscriminationIndex {
    fn build_multi(entries: &[(RuleId, [DiscriminationKey; MAX_INDEXED_ARGS])]) -> Option<Self> {
        // Pick the argument position (0..3) with highest exact-key selectivity; ties prefer lower index.
        let mut best_pos: Option<usize> = None;
        let mut best_score: (usize, usize) = (0, 0);
        for pos in 0..MAX_INDEXED_ARGS {
            let mut non_wild = 0_usize;
            let mut distinct: FxHashSet<&DiscriminationKey> = FxHashSet::default();
            for (_, keys) in entries {
                if !keys[pos].is_wildcard() {
                    non_wild += 1;
                    distinct.insert(&keys[pos]);
                }
            }
            if non_wild > 0 {
                let score = (distinct.len(), non_wild);
                if best_pos.is_none() || score > best_score {
                    best_score = score;
                    best_pos = Some(pos);
                }
            }
        }
        let position = best_pos?;

        let mut wildcard_rules = Vec::new();
        let mut exact_buckets: FxHashMap<DiscriminationKey, Vec<RuleId>> = FxHashMap::default();
        for (rule_id, keys) in entries {
            let key = &keys[position];
            if key.is_wildcard() {
                wildcard_rules.push(*rule_id);
            } else {
                exact_buckets.entry(key.clone()).or_default();
            }
        }
        for (rule_id, keys) in entries {
            let key = &keys[position];
            if key.is_wildcard() {
                for bucket in exact_buckets.values_mut() {
                    bucket.push(*rule_id);
                }
            } else if let Some(bucket) = exact_buckets.get_mut(key) {
                bucket.push(*rule_id);
            }
        }

        let mut secondary: FxHashMap<DiscriminationKey, SecondaryDiscrimination> =
            FxHashMap::default();
        let has_crowded = exact_buckets
            .values()
            .any(|v| v.len() >= SECONDARY_INDEX_THRESHOLD);
        if has_crowded {
            let key_lookup: FxHashMap<RuleId, [DiscriminationKey; MAX_INDEXED_ARGS]> =
                entries.iter().cloned().collect();
            for (k, rule_ids) in &exact_buckets {
                if rule_ids.len() < SECONDARY_INDEX_THRESHOLD {
                    continue;
                }
                let mut best_sec_pos: Option<usize> = None;
                let mut best_sec_score: (usize, usize) = (0, 0);
                for pos2 in 0..MAX_INDEXED_ARGS {
                    if pos2 == position {
                        continue;
                    }
                    let mut non_wild = 0_usize;
                    let mut distinct: FxHashSet<&DiscriminationKey> = FxHashSet::default();
                    for rid in rule_ids {
                        if let Some(ks) = key_lookup.get(rid)
                            && !ks[pos2].is_wildcard()
                        {
                            non_wild += 1;
                            distinct.insert(&ks[pos2]);
                        }
                    }
                    if non_wild > 0 {
                        let score = (distinct.len(), non_wild);
                        if best_sec_pos.is_none() || score > best_sec_score {
                            best_sec_score = score;
                            best_sec_pos = Some(pos2);
                        }
                    }
                }
                if let Some(pos2) = best_sec_pos
                    && let Some(sec) = SecondaryDiscrimination::build(pos2, rule_ids, &key_lookup)
                {
                    secondary.insert(k.clone(), sec);
                }
            }
        }

        let exact = exact_buckets
            .into_iter()
            .map(|(k, v)| (k, v.into_boxed_slice()))
            .collect();

        Some(Self {
            position,
            exact,
            secondary,
            wildcard_rules: wildcard_rules.into_boxed_slice(),
        })
    }

    /// Returns the primary argument position indexed by this discrimination table.
    #[must_use]
    pub const fn position(&self) -> usize {
        self.position
    }

    /// Returns the narrowed candidate slice for a non-wildcard `key` at [`Self::position`].
    #[must_use]
    pub fn lookup_exact(&self, key: &DiscriminationKey) -> &[RuleId] {
        self.exact.get(key).map_or(&self.wildcard_rules, Box::as_ref)
    }

    /// Returns the narrowed candidate slice for full application argument slice `args`.
    #[must_use]
    pub fn lookup_args<'a>(&'a self, args: &[Term], fallback: &'a [RuleId]) -> &'a [RuleId] {
        let Some(arg) = args.get(self.position) else {
            return fallback;
        };
        let key = DiscriminationKey::from_term(arg);
        if key.is_wildcard() {
            return fallback;
        }
        match self.exact.get(&key) {
            Some(bucket) => match self.secondary.get(&key) {
                Some(sec) => sec.lookup(args, bucket),
                None => bucket,
            },
            None => &self.wildcard_rules,
        }
    }

    /// Returns the slice of rules whose indexed argument is a wildcard.
    #[must_use]
    pub fn wildcard_rules(&self) -> &[RuleId] {
        &self.wildcard_rules
    }

    /// Returns the number of distinct exact literal/constructor keys indexed.
    #[must_use]
    pub fn exact_key_count(&self) -> usize {
        self.exact.len()
    }
}

/// Contiguous slice of rules sharing one [`RulePriority`] plus an optional first-argument
/// [`DiscriminationIndex`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PriorityGroup {
    /// Dispatch priority shared by all rules in this group.
    pub priority: RulePriority,
    /// Full flat list of rule identifiers in this priority group (consulted for wildcard subjects).
    pub rules: Box<[RuleId]>,
    /// Optional first-argument discrimination index for narrowing literal/constructor subjects.
    pub discrimination: Option<DiscriminationIndex>,
}

impl PriorityGroup {
    /// Returns the candidate rule slice for `key` (assuming `arg0` when position 0 is indexed).
    #[must_use]
    pub fn candidates_for_key(&self, key: &DiscriminationKey) -> &[RuleId] {
        if key.is_wildcard() {
            return &self.rules;
        }
        match &self.discrimination {
            Some(index) if index.position() == 0 => index.lookup_exact(key),
            _ => &self.rules,
        }
    }

    /// Returns the candidate rule slice for full application arguments `args`.
    #[must_use]
    pub fn candidates_for_args(&self, args: &[Term]) -> &[RuleId] {
        match &self.discrimination {
            Some(index) => index.lookup_args(args, &self.rules),
            None => &self.rules,
        }
    }

    /// Returns the candidate rule slice for an optional first argument term `arg0`.
    #[must_use]
    pub fn candidates_for_arg0(&self, arg0: Option<&Term>) -> &[RuleId] {
        match arg0 {
            Some(term) => self.candidates_for_args(std::slice::from_ref(term)),
            None => &self.rules,
        }
    }
}

/// Flat priority-ordered rule bucket for a single `(TheoryKind, head_symbol)` partition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuleBucket {
    /// Contiguous priority groups sorted from highest priority (smallest integer) to lowest.
    pub groups: Box<[PriorityGroup]>,
    /// `true` when every rule in this bucket rigidly requires a non-constructor function call in
    /// its first argument, enabling an O(1) skip when the subject's first argument is
    /// constructor-like.
    pub all_require_non_ctor_arg0: bool,
}

impl RuleBucket {
    fn build(
        entries: Vec<(RulePriority, RuleId, [DiscriminationKey; MAX_INDEXED_ARGS])>,
        all_require_non_ctor_arg0: bool,
    ) -> Self {
        type GroupItems = Vec<(RuleId, [DiscriminationKey; MAX_INDEXED_ARGS])>;
        let mut by_priority: BTreeMap<RulePriority, GroupItems> = BTreeMap::new();
        for (priority, rule_id, keys) in entries {
            by_priority.entry(priority).or_default().push((rule_id, keys));
        }

        let groups = by_priority
            .into_iter()
            .map(|(priority, items)| {
                let rules: Box<[RuleId]> = items.iter().map(|(id, _)| *id).collect();
                let discrimination = DiscriminationIndex::build_multi(&items);
                PriorityGroup {
                    priority,
                    rules,
                    discrimination,
                }
            })
            .collect::<Vec<_>>()
            .into_boxed_slice();

        Self {
            groups,
            all_require_non_ctor_arg0,
        }
    }

    /// Returns all priority groups in ascending numeric priority order.
    #[must_use]
    pub fn priority_groups(&self) -> &[PriorityGroup] {
        &self.groups
    }

    /// Returns the total number of rules across all priority groups in this bucket.
    #[must_use]
    pub fn rule_count(&self) -> usize {
        self.groups.iter().map(|group| group.rules.len()).sum()
    }
}

/// Borrowed candidate slices for one priority returned by [`RuleIndex::lookup_candidates`].
///
/// Head-bucket and wildcard-bucket rules sharing one priority are alternatives and are always
/// delivered together in a single group.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CandidateGroup<'a> {
    /// Priority of this candidate group.
    pub priority: RulePriority,
    /// Narrowed head-bucket candidate rules for the queried arguments (may be empty).
    pub head_rules: &'a [RuleId],
    /// Wildcard-bucket candidate rules at the same priority (may be empty).
    pub wildcard_rules: &'a [RuleId],
}

impl<'a> CandidateGroup<'a> {
    /// Returns `true` when neither the head nor the wildcard bucket contributes a candidate.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.head_rules.is_empty() && self.wildcard_rules.is_empty()
    }

    /// Iterates head-bucket candidates followed by wildcard-bucket candidates.
    pub fn rules(self) -> impl Iterator<Item = RuleId> + 'a {
        self.head_rules.iter().chain(self.wildcard_rules).copied()
    }
}

/// Consulted-bucket records for one merged priority visit.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ConsultedBuckets {
    /// Head-symbol bucket consulted at this priority (recorded even when it holds no rule there).
    pub head: Option<ConsultedBucket>,
    /// Wildcard bucket consulted at this priority, when a wildcard group exists there.
    pub wildcard: Option<ConsultedBucket>,
}

impl ConsultedBuckets {
    /// Iterates the recorded buckets, head first.
    pub fn iter(self) -> impl Iterator<Item = ConsultedBucket> {
        self.head.into_iter().chain(self.wildcard)
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct TheoryPartition {
    by_head: Box<[Option<RuleBucket>]>,
    wildcard_bucket: Option<RuleBucket>,
}

/// Multi-theory flat rule index supporting `O(1)` dense symbol dispatch, symbolic-sound
/// first-argument discrimination narrowing, and sound consulted-bucket recording.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuleIndex {
    partitions: [TheoryPartition; THEORY_COUNT],
    total_rules: usize,
}

impl Default for RuleIndex {
    fn default() -> Self {
        Self::empty()
    }
}

impl RuleIndex {
    /// Creates an empty [`RuleIndex`] containing no rules.
    #[must_use]
    pub fn empty() -> Self {
        Self {
            partitions: std::array::from_fn(|_| TheoryPartition::default()),
            total_rules: 0,
        }
    }

    /// Builds a flat [`RuleIndex`] over `rules` with dense `SymbolId` bucketing and automatic
    /// multi-position `arg0..arg2` `inj`-transparent [`DiscriminationIndex`] construction.
    #[must_use]
    pub fn build(rules: &[CompiledRule]) -> Self {
        type BucketEntry = (RulePriority, RuleId, [DiscriminationKey; MAX_INDEXED_ARGS]);
        let mut max_head: [Option<usize>; THEORY_COUNT] = [None; THEORY_COUNT];
        let mut head_entries: [FxHashMap<SymbolId, (Vec<BucketEntry>, bool)>; THEORY_COUNT] =
            std::array::from_fn(|_| FxHashMap::default());
        let mut wildcard_entries: [Vec<BucketEntry>; THEORY_COUNT] =
            std::array::from_fn(|_| Vec::new());

        for rule in rules {
            let slot = theory_slot(rule.theory);
            let priority = rule.effective_priority();
            let first_arg = rule.first_lhs_arg();
            let keys: [DiscriminationKey; MAX_INDEXED_ARGS] = std::array::from_fn(|pos| {
                rule.lhs_arg(pos)
                    .map_or(DiscriminationKey::Wildcard, DiscriminationKey::from_term)
            });
            let requires_non_ctor = first_arg.is_some_and(term_rigidly_requires_non_constructor);
            match rule.head_symbol {
                Some(head) => {
                    let head_idx = head.index();
                    max_head[slot] = Some(max_head[slot].map_or(head_idx, |cur| cur.max(head_idx)));
                    let entry = head_entries[slot]
                        .entry(head)
                        .or_insert_with(|| (Vec::new(), true));
                    entry.0.push((priority, rule.id, keys));
                    entry.1 &= requires_non_ctor;
                }
                None => {
                    wildcard_entries[slot].push((
                        priority,
                        rule.id,
                        std::array::from_fn(|_| DiscriminationKey::Wildcard),
                    ));
                }
            }
        }

        let partitions = std::array::from_fn(|slot| {
            let by_head = if let Some(max_idx) = max_head[slot] {
                let mut dense: Vec<Option<RuleBucket>> = vec![None; max_idx + 1];
                for (head, (entries, all_non_ctor)) in std::mem::take(&mut head_entries[slot]) {
                    dense[head.index()] = Some(RuleBucket::build(entries, all_non_ctor));
                }
                dense.into_boxed_slice()
            } else {
                Box::new([])
            };
            let wildcard = std::mem::take(&mut wildcard_entries[slot]);
            let wildcard_bucket =
                (!wildcard.is_empty()).then(|| RuleBucket::build(wildcard, false));
            TheoryPartition {
                by_head,
                wildcard_bucket,
            }
        });

        Self {
            partitions,
            total_rules: rules.len(),
        }
    }

    /// Returns the total number of indexed rules across all theories.
    #[must_use]
    pub const fn rule_count(&self) -> usize {
        self.total_rules
    }

    /// Returns `true` when no rules are indexed.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.total_rules == 0
    }

    /// Looks up the raw [`RuleBucket`] for `(theory, head)` without recording consultation.
    #[must_use]
    pub fn bucket(&self, theory: TheoryKind, head: Option<SymbolId>) -> Option<&RuleBucket> {
        let partition = &self.partitions[theory_slot(theory)];
        match head {
            Some(sym) => partition.by_head.get(sym.index()).and_then(Option::as_ref),
            None => partition.wildcard_bucket.as_ref(),
        }
    }

    /// Returns `true` when any rule in `theory` could potentially match `term`.
    #[must_use]
    pub fn has_rules_for_term(&self, theory: TheoryKind, term: &Term) -> bool {
        let partition = &self.partitions[theory_slot(theory)];
        if partition.wildcard_bucket.is_some() {
            return true;
        }
        extract_head_symbol(term).is_some_and(|head| {
            partition
                .by_head
                .get(head.index())
                .and_then(Option::as_ref)
                .is_some()
        })
    }

    /// Looks up candidate priority groups for `(theory, head, arg0)`, ALWAYS recording each
    /// [`ConsultedBucket`] into `consulted_log` BEFORE applying [`DiscriminationKey`] narrowing.
    #[must_use]
    pub fn lookup_candidates<'a>(
        &'a self,
        theory: TheoryKind,
        head: Option<SymbolId>,
        arg0: Option<&Term>,
        mut consulted_log: Option<&mut Vec<ConsultedBucket>>,
    ) -> Vec<CandidateGroup<'a>> {
        let mut out = Vec::new();
        let _ = self.for_each_candidate_group(theory, head, arg0, |buckets, group| {
            if let Some(log) = consulted_log.as_deref_mut() {
                log.extend(buckets.iter());
            }
            if !group.is_empty() {
                out.push(group);
            }
            ControlFlow::Continue(())
        });
        out
    }

    /// Looks up candidate priority groups for `(theory, head, args)`, ALWAYS recording each
    /// [`ConsultedBucket`] into `consulted_log` BEFORE applying [`DiscriminationKey`] narrowing.
    #[must_use]
    pub fn lookup_candidates_for_args<'a>(
        &'a self,
        theory: TheoryKind,
        head: Option<SymbolId>,
        args: &[Term],
        mut consulted_log: Option<&mut Vec<ConsultedBucket>>,
    ) -> Vec<CandidateGroup<'a>> {
        let mut out = Vec::new();
        let _ = self.for_each_candidate_group_args(theory, head, args, |buckets, group| {
            if let Some(log) = consulted_log.as_deref_mut() {
                log.extend(buckets.iter());
            }
            if !group.is_empty() {
                out.push(group);
            }
            ControlFlow::Continue(())
        });
        out
    }

    /// Zero-allocation priority-group visitor delivering `(ConsultedBuckets, CandidateGroup)` in
    /// ascending priority order using optional first argument `arg0`.
    pub fn for_each_candidate_group<'a>(
        &'a self,
        theory: TheoryKind,
        head: Option<SymbolId>,
        arg0: Option<&Term>,
        visit: impl FnMut(ConsultedBuckets, CandidateGroup<'a>) -> ControlFlow<()>,
    ) -> ControlFlow<()> {
        let single_arg = arg0.map_or(&[][..], std::slice::from_ref);
        self.for_each_candidate_group_args(theory, head, single_arg, visit)
    }

    /// Zero-allocation priority-group visitor delivering `(ConsultedBuckets, CandidateGroup)` in
    /// ascending priority order using full application arguments `args`.
    ///
    /// Each priority is visited exactly once with the head-bucket and wildcard-bucket candidates
    /// at that priority. The [`ConsultedBuckets`] always carry the head bucket at every visited
    /// priority (when `head` is `Some`) and the wildcard bucket whenever a wildcard group exists
    /// at that priority, materialized BEFORE [`DiscriminationKey`] narrowing.
    #[expect(
        clippy::too_many_lines,
        reason = "zero-allocation head + wildcard priority-group merge loop"
    )]
    pub fn for_each_candidate_group_args<'a>(
        &'a self,
        theory: TheoryKind,
        head: Option<SymbolId>,
        args: &[Term],
        mut visit: impl FnMut(ConsultedBuckets, CandidateGroup<'a>) -> ControlFlow<()>,
    ) -> ControlFlow<()> {
        let partition = &self.partitions[theory_slot(theory)];
        let first_arg = args.first();

        if let Some(head_id) = head {
            let head_bucket = partition
                .by_head
                .get(head_id.index())
                .and_then(Option::as_ref);
            let head_groups = head_bucket.map_or(&[][..], RuleBucket::priority_groups);
            let skip_non_ctor = head_bucket.is_some_and(|b| {
                b.all_require_non_ctor_arg0 && first_arg.is_some_and(Term::is_constructor_like)
            });
            let wild_groups = partition
                .wildcard_bucket
                .as_ref()
                .map_or(&[][..], RuleBucket::priority_groups);

            let (mut hi, mut wi) = (0_usize, 0_usize);
            loop {
                let (hg, wg) = (head_groups.get(hi), wild_groups.get(wi));
                let priority = match (hg, wg) {
                    (Some(h), Some(w)) => h.priority.min(w.priority),
                    (Some(h), None) => h.priority,
                    (None, Some(w)) => w.priority,
                    (None, None) => break,
                };
                let head_now = hg.filter(|g| g.priority == priority);
                let wild_now = wg.filter(|g| g.priority == priority);
                hi += usize::from(head_now.is_some());
                wi += usize::from(wild_now.is_some());
                let priority_raw = u64::from(priority.raw());
                let buckets = ConsultedBuckets {
                    head: Some(ConsultedBucket::new(theory, head_id.raw(), priority_raw)),
                    wildcard: wild_now.map(|_| {
                        ConsultedBucket::new(theory, WILDCARD_HEAD_SYMBOL_INDEX, priority_raw)
                    }),
                };
                let head_rules = match head_now {
                    Some(g) if !skip_non_ctor => g.candidates_for_args(args),
                    _ => &[],
                };
                let wildcard_rules = wild_now.map_or(&[][..], |g| &g.rules[..]);
                let group = CandidateGroup {
                    priority,
                    head_rules,
                    wildcard_rules,
                };
                if visit(buckets, group).is_break() {
                    return ControlFlow::Break(());
                }
            }
            // Dispatch exhausted every priority group without matching: emit `EXHAUSTED_PRIORITY`
            // so adding ANY rule (including `[owise]` at prio 200) to `(theory, head_id)` triggers
            // re-execution during mutant pruning.
            let exhausted = ConsultedBucket::new(theory, head_id.raw(), EXHAUSTED_PRIORITY);
            let _ = visit(
                ConsultedBuckets {
                    head: Some(exhausted),
                    wildcard: None,
                },
                CandidateGroup {
                    priority: RulePriority::OWISE,
                    head_rules: &[],
                    wildcard_rules: &[],
                },
            );
        } else {
            if let Some(wildcard) = &partition.wildcard_bucket {
                for group in wildcard.priority_groups() {
                    let consulted = ConsultedBucket::new(
                        theory,
                        WILDCARD_HEAD_SYMBOL_INDEX,
                        u64::from(group.priority.raw()),
                    );
                    if visit(
                        ConsultedBuckets {
                            head: None,
                            wildcard: Some(consulted),
                        },
                        CandidateGroup {
                            priority: group.priority,
                            head_rules: &[],
                            wildcard_rules: &group.rules,
                        },
                    )
                    .is_break()
                    {
                        return ControlFlow::Break(());
                    }
                }
            }
            let exhausted =
                ConsultedBucket::new(theory, WILDCARD_HEAD_SYMBOL_INDEX, EXHAUSTED_PRIORITY);
            let _ = visit(
                ConsultedBuckets {
                    head: None,
                    wildcard: Some(exhausted),
                },
                CandidateGroup {
                    priority: RulePriority::OWISE,
                    head_rules: &[],
                    wildcard_rules: &[],
                },
            );
        }

        ControlFlow::Continue(())
    }
}

fn term_rigidly_requires_non_constructor(root: &Term) -> bool {
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        match node.kind() {
            TermKind::As { pattern, .. } => stack.push(pattern),
            TermKind::Injection { child, .. } => stack.push(child),
            TermKind::Application { symbol, args } => {
                if symbol.is_hooked() {
                    // Hooked collection constructors (LIST/SET/MAP unit/element/concat) match
                    // constructor-like BuiltinList/BuiltinSet/BuiltinMap subjects.
                    continue;
                }
                if symbol.is_function() || symbol.is_macro() || !symbol.is_constructor() {
                    return true;
                }
                if !symbol.is_overloaded() {
                    stack.extend(args.iter());
                }
            }
            _ => {}
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::{
        CompiledRule, DiscriminationKey, EXHAUSTED_PRIORITY, RuleId, RuleIndex, RulePriority,
    };
    use crate::native::symbol::{DefinitionEpoch, SymbolFlags, SymbolTable};
    use crate::native::term::Term;
    use crate::request::{ConsultedBucket, TheoryKind};

    #[test]
    fn discrimination_tree_narrows_literals_and_constructors_while_symbolic_vars_visit_all() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(1));
        let sort_int = table.intern_sort("SortInt").id();
        let sort_custom = table.intern_sort("SortToken").id();

        let eval_fn = table.intern_symbol("eval", &[sort_int], sort_int, SymbolFlags::FUNCTION, None);
        let ctor_a = table.intern_symbol("ctorA", &[], sort_int, SymbolFlags::CONSTRUCTOR, None);
        let ctor_b = table.intern_symbol("ctorB", &[], sort_int, SymbolFlags::CONSTRUCTOR, None);
        let ov_ctor = table.intern_symbol(
            "ovCtor",
            &[],
            sort_int,
            SymbolFlags::CONSTRUCTOR | SymbolFlags::OVERLOADED,
            None,
        );

        let rules = [
            CompiledRule::new(
                RuleId::new(0),
                TheoryKind::Function,
                Term::application(eval_fn.clone(), [Term::int_literal(sort_int, 0_i64)]),
                Term::int_literal(sort_int, 10_i64),
            ),
            CompiledRule::new(
                RuleId::new(1),
                TheoryKind::Function,
                Term::application(eval_fn.clone(), [Term::int_literal(sort_int, 1_i64)]),
                Term::int_literal(sort_int, 20_i64),
            ),
            CompiledRule::new(
                RuleId::new(2),
                TheoryKind::Function,
                Term::application(eval_fn.clone(), [Term::application(ctor_a.clone(), [])]),
                Term::int_literal(sort_int, 30_i64),
            ),
            CompiledRule::new(
                RuleId::new(3),
                TheoryKind::Function,
                Term::application(eval_fn.clone(), [Term::domain_value(sort_custom, "alpha")]),
                Term::int_literal(sort_int, 40_i64),
            ),
            CompiledRule::new(
                RuleId::new(4),
                TheoryKind::Function,
                Term::application(eval_fn.clone(), [Term::element_variable(0, sort_int)]),
                Term::int_literal(sort_int, 99_i64),
            )
            .with_otherwise(true),
        ];

        let index = RuleIndex::build(&rules);
        assert_eq!(index.rule_count(), 5);

        let query = |arg: &Term| {
            index.lookup_candidates(TheoryKind::Function, Some(eval_fn.id()), Some(arg), None)
        };

        let groups_zero = query(&Term::int_literal(sort_int, 0_i64));
        assert_eq!(groups_zero.len(), 2);
        assert_eq!(groups_zero[0].priority, RulePriority::DEFAULT);
        assert_eq!(groups_zero[0].head_rules, &[RuleId::new(0)]);
        assert_eq!(groups_zero[1].priority, RulePriority::OWISE);
        assert_eq!(groups_zero[1].head_rules, &[RuleId::new(4)]);

        assert_eq!(query(&Term::application(ctor_a, []))[0].head_rules, &[RuleId::new(2)]);

        let groups_b = query(&Term::application(ctor_b, []));
        assert_eq!(groups_b.len(), 1);
        assert_eq!(groups_b[0].head_rules, &[RuleId::new(4)]);

        assert_eq!(
            query(&Term::domain_value(sort_custom, "alpha"))[0].head_rules,
            &[RuleId::new(3)]
        );

        let sym_x = Term::element_variable(1, sort_int);
        assert_eq!(DiscriminationKey::from_term(&sym_x), DiscriminationKey::Wildcard);
        let groups_sym = query(&sym_x);
        assert_eq!(
            groups_sym[0].head_rules,
            &[RuleId::new(0), RuleId::new(1), RuleId::new(2), RuleId::new(3)]
        );
        assert_eq!(groups_sym[1].head_rules, &[RuleId::new(4)]);

        assert_eq!(
            DiscriminationKey::from_term(&Term::application(ov_ctor, [])),
            DiscriminationKey::Wildcard
        );
    }

    #[test]
    fn consulted_bucket_is_recorded_before_discrimination_narrowing() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(2));
        let sort_int = table.intern_sort("SortInt").id();
        let f = table.intern_symbol("f", &[sort_int], sort_int, SymbolFlags::FUNCTION, None);

        let r0 = CompiledRule::new(
            RuleId::new(0),
            TheoryKind::Function,
            Term::application(f.clone(), [Term::int_literal(sort_int, 7_i64)]),
            Term::int_literal(sort_int, 1_i64),
        )
        .with_priority(RulePriority::new(25));

        let index = RuleIndex::build(&[r0]);
        let unmatched = Term::int_literal(sort_int, 99_i64);
        let mut log = Vec::new();
        let candidates = index.lookup_candidates(
            TheoryKind::Function,
            Some(f.id()),
            Some(&unmatched),
            Some(&mut log),
        );
        assert!(candidates.is_empty());
        assert_eq!(
            log,
            vec![
                ConsultedBucket::new(TheoryKind::Function, f.id().raw(), 25),
                ConsultedBucket::new(TheoryKind::Function, f.id().raw(), EXHAUSTED_PRIORITY),
            ]
        );

        let g = table.intern_symbol("g", &[sort_int], sort_int, SymbolFlags::FUNCTION, None);
        let mut missing_log = Vec::new();
        let missing = index.lookup_candidates(
            TheoryKind::Function,
            Some(g.id()),
            Some(&unmatched),
            Some(&mut missing_log),
        );
        assert!(missing.is_empty());
        assert_eq!(
            missing_log,
            vec![ConsultedBucket::new(
                TheoryKind::Function,
                g.id().raw(),
                EXHAUSTED_PRIORITY,
            )]
        );
    }

    #[test]
    fn multi_position_and_inj_transparent_discrimination_narrows_soundly() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(9));
        let sort_op = table.intern_sort("SortOp").id();
        let sort_other = table.intern_sort("SortOther").id();
        let sort_kitem = table.intern_sort("SortKItem").id();
        let sort_int = table.intern_sort("SortInt").id();

        let step_fn = table.intern_symbol(
            "step",
            &[sort_int, sort_kitem],
            sort_int,
            SymbolFlags::FUNCTION,
            None,
        );
        let op_add = table.intern_symbol("ADD", &[], sort_op, SymbolFlags::CONSTRUCTOR, None);
        let op_sub = table.intern_symbol("SUB", &[], sort_op, SymbolFlags::CONSTRUCTOR, None);
        let op_other =
            table.intern_symbol("OTHER", &[], sort_other, SymbolFlags::CONSTRUCTOR, None);
        let ov_op = table.intern_symbol(
            "OV",
            &[],
            sort_op,
            SymbolFlags::CONSTRUCTOR | SymbolFlags::OVERLOADED,
            None,
        );

        let x = Term::element_variable(0, sort_int);
        let r_add = CompiledRule::new(
            RuleId::new(10),
            TheoryKind::Function,
            Term::application(
                step_fn.clone(),
                [
                    x.clone(),
                    Term::injection(sort_op, sort_kitem, Term::application(op_add.clone(), [])),
                ],
            ),
            Term::int_literal(sort_int, 1),
        );
        let r_sub = CompiledRule::new(
            RuleId::new(11),
            TheoryKind::Function,
            Term::application(
                step_fn.clone(),
                [
                    x.clone(),
                    Term::injection(sort_op, sort_kitem, Term::application(op_sub.clone(), [])),
                ],
            ),
            Term::int_literal(sort_int, 2),
        );
        let r_ov = CompiledRule::new(
            RuleId::new(12),
            TheoryKind::Function,
            Term::application(
                step_fn.clone(),
                [
                    x.clone(),
                    Term::injection(sort_op, sort_kitem, Term::application(ov_op.clone(), [])),
                ],
            ),
            Term::int_literal(sort_int, 3),
        );
        let index = RuleIndex::build(&[r_add, r_sub, r_ov]);

        // Arg0 is a variable in all rules; index must choose arg1 and look through `inj{SortOp, SortKItem}`.
        let query_add = [
            Term::int_literal(sort_int, 42),
            Term::injection(sort_op, sort_kitem, Term::application(op_add, [])),
        ];
        let groups = index.lookup_candidates_for_args(
            TheoryKind::Function,
            Some(step_fn.id()),
            &query_add,
            None,
        );
        assert_eq!(groups.len(), 1);
        // Must include r_add (exact match) AND r_ov (wildcard because overloaded), excluding r_sub!
        assert_eq!(groups[0].head_rules, &[RuleId::new(10), RuleId::new(12)]);

        // Different `from` sort `SortOther` must NOT match `SortOp` exact buckets (only wildcard r_ov).
        let query_other = [
            Term::int_literal(sort_int, 42),
            Term::injection(sort_other, sort_kitem, Term::application(op_other, [])),
        ];
        let other_groups = index.lookup_candidates_for_args(
            TheoryKind::Function,
            Some(step_fn.id()),
            &query_other,
            None,
        );
        assert_eq!(other_groups.len(), 1);
        assert_eq!(other_groups[0].head_rules, &[RuleId::new(12)]);
    }

    #[test]
    fn equal_priority_head_and_wildcard_groups_are_merged_with_both_buckets() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(11));
        let sort_int = table.intern_sort("SortInt").id();
        let f = table.intern_symbol("f", &[sort_int], sort_int, SymbolFlags::FUNCTION, None);
        let x = Term::element_variable(0, sort_int);

        let head_rule = CompiledRule::new(
            RuleId::new(0),
            TheoryKind::Rewrite,
            Term::application(f.clone(), [x.clone()]),
            Term::int_literal(sort_int, 1),
        );
        let wildcard_rule = CompiledRule::new(
            RuleId::new(1),
            TheoryKind::Rewrite,
            x.clone(),
            Term::int_literal(sort_int, 2),
        );
        let wildcard_late = CompiledRule::new(
            RuleId::new(2),
            TheoryKind::Rewrite,
            x.clone(),
            Term::int_literal(sort_int, 3),
        )
        .with_priority(RulePriority::new(70));
        assert_eq!(head_rule.effective_priority(), wildcard_rule.effective_priority());
        let index = RuleIndex::build(&[head_rule, wildcard_rule, wildcard_late]);

        let mut log = Vec::new();
        let subject = [Term::int_literal(sort_int, 5)];
        let groups = index.lookup_candidates_for_args(
            TheoryKind::Rewrite,
            Some(f.id()),
            &subject,
            Some(&mut log),
        );
        assert_eq!(groups.len(), 2);
        let default_prio = RulePriority::DEFAULT;
        assert_eq!(groups[0].priority, default_prio);
        assert_eq!(groups[0].head_rules, &[RuleId::new(0)]);
        assert_eq!(groups[0].wildcard_rules, &[RuleId::new(1)]);
        assert_eq!(
            groups[0].rules().collect::<Vec<_>>(),
            vec![RuleId::new(0), RuleId::new(1)]
        );
        assert!(groups[1].head_rules.is_empty());
        assert_eq!(groups[1].wildcard_rules, &[RuleId::new(2)]);

        let default_raw = u64::from(default_prio.raw());
        assert_eq!(
            log,
            vec![
                ConsultedBucket::new(TheoryKind::Rewrite, f.id().raw(), default_raw),
                ConsultedBucket::new(
                    TheoryKind::Rewrite,
                    super::WILDCARD_HEAD_SYMBOL_INDEX,
                    default_raw
                ),
                ConsultedBucket::new(TheoryKind::Rewrite, f.id().raw(), 70),
                ConsultedBucket::new(TheoryKind::Rewrite, super::WILDCARD_HEAD_SYMBOL_INDEX, 70),
                ConsultedBucket::new(TheoryKind::Rewrite, f.id().raw(), EXHAUSTED_PRIORITY),
            ]
        );
    }
}
