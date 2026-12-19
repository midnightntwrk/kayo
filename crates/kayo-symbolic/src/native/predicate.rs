//! Compact symbolic predicates with `Arc::ptr_eq` fast path, cached hashes,
//! iterative stack-safe destruction, DAG walkers, and [`PatternState`] configurations.

use std::fmt;
use std::hash::{Hash, Hasher};
use std::ops::ControlFlow;
use std::sync::{Arc, OnceLock};

use rustc_hash::{FxHashSet, FxHasher};

use crate::native::symbol::SortId;
use crate::native::term::{Term, TermKind};

const VISITED_PAIR_THRESHOLD: usize = 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct PredAddr(usize);

/// Boxed payload for [`PredicateKind::NotExistsTerm`]: `\not{S}(\exists{S}(vars..., term))`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NotExistsTermPayload {
    /// Bound element variables `(var_id, sort)` in outer-to-inner order.
    pub vars: Box<[(u32, SortId)]>,
    /// Negated term pattern.
    pub term: Term,
}

/// Boxed payload for [`PredicateKind::Meet`]: `\ceil{S, S}(\and{S}(\exists{S}(lhs_vars..., lhs), subject))`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MeetPayload {
    /// Bound element variables of `lhs` in outer-to-inner order.
    pub lhs_vars: Box<[(u32, SortId)]>,
    /// Left-hand side pattern of the rule.
    pub lhs: Term,
    /// Subject configuration term.
    pub subject: Term,
}

/// Structural payload of a compact symbolic [`Predicate`].
#[derive(Clone, Debug)]
pub enum PredicateKind {
    /// Tautological predicate `\top`.
    True,
    /// Unsatisfiable predicate `\bottom`.
    False,
    /// Equality predicate `\equals(left, right)`.
    Equals(Term, Term),
    /// Definedness predicate `\ceil(term)`.
    Ceil(Term),
    /// Membership predicate `\in(element, container)`.
    In(Term, Term),
    /// Logical negation `\not(inner)`.
    Not(Predicate),
    /// Pattern negation `\not(term)` in predicate position (non-rewritability complement guard).
    NotTerm(Term),
    /// Existentially bound pattern negation `\not(\exists vars. term)` (non-ground cut guard).
    NotExistsTerm(Box<NotExistsTermPayload>),
    /// Matching-logic meet predicate `\ceil(\and(\exists lhs_vars. lhs, subject))` (branch guard).
    Meet(Box<MeetPayload>),
    /// Logical conjunction `\and(conjuncts...)`.
    And(Box<[Predicate]>),
    /// Logical disjunction `\or(disjuncts...)`.
    Or(Box<[Predicate]>),
    /// Logical implication `\implies(antecedent, consequent)`.
    Implies(Predicate, Predicate),
    /// Existential quantification `\exists(var_id:sort, body)`.
    Exists {
        /// Bound element variable identifier.
        var_id: u32,
        /// Bound element variable sort.
        sort: SortId,
        /// Quantified body predicate.
        body: Predicate,
    },
}

impl PredicateKind {
    const fn has_predicate_children(&self) -> bool {
        match self {
            Self::True
            | Self::False
            | Self::Equals(_, _)
            | Self::Ceil(_)
            | Self::In(_, _)
            | Self::NotTerm(_)
            | Self::NotExistsTerm(_)
            | Self::Meet(_) => false,
            Self::Not(_) | Self::Implies(_, _) | Self::Exists { .. } => true,
            Self::And(items) | Self::Or(items) => !items.is_empty(),
        }
    }

    fn detach_children(&mut self, work: &mut Vec<Predicate>) {
        if !self.has_predicate_children() {
            return;
        }
        let taken = std::mem::replace(self, Self::True);
        match taken {
            Self::Not(inner) | Self::Exists { body: inner, .. } => work.push(inner),
            Self::And(items) | Self::Or(items) => work.extend(Vec::from(items)),
            Self::Implies(left, right) => {
                work.push(left);
                work.push(right);
            }
            Self::True
            | Self::False
            | Self::Equals(_, _)
            | Self::Ceil(_)
            | Self::In(_, _)
            | Self::NotTerm(_)
            | Self::NotExistsTerm(_)
            | Self::Meet(_) => {}
        }
    }
}

/// Compact heap payload stored behind [`Predicate`].
#[derive(Debug)]
pub struct PredicateData {
    hash: u64,
    kind: PredicateKind,
}

const _: () = assert!(std::mem::size_of::<PredicateData>() <= 48);

/// Immutable, reference-counted symbolic predicate with `Arc::ptr_eq` fast equality and cached hash.
#[derive(Clone)]
pub struct Predicate(Arc<PredicateData>);

impl Predicate {
    /// Constructs a [`Predicate`] from a [`PredicateKind`], caching its structural hash in one pass.
    #[must_use]
    pub fn new(kind: PredicateKind) -> Self {
        let hash = compute_predicate_hash(&kind);
        Self(Arc::new(PredicateData { hash, kind }))
    }

    /// Constructs the tautological predicate `\top` (cached in a process-wide singleton).
    #[must_use]
    pub fn truth() -> Self {
        static TRUTH: OnceLock<Predicate> = OnceLock::new();
        TRUTH.get_or_init(|| Self::new(PredicateKind::True)).clone()
    }

    /// Constructs the unsatisfiable predicate `\bottom` (cached in a process-wide singleton).
    #[must_use]
    pub fn falsity() -> Self {
        static FALSITY: OnceLock<Predicate> = OnceLock::new();
        FALSITY
            .get_or_init(|| Self::new(PredicateKind::False))
            .clone()
    }

    /// Constructs an equality predicate `\equals(left, right)`.
    #[must_use]
    pub fn equals(left: Term, right: Term) -> Self {
        Self::new(PredicateKind::Equals(left, right))
    }

    /// Constructs a definedness predicate `\ceil(term)`.
    #[must_use]
    pub fn ceil(term: Term) -> Self {
        Self::new(PredicateKind::Ceil(term))
    }

    /// Constructs a membership predicate `\in(element, container)`.
    #[must_use]
    pub fn membership(element: Term, container: Term) -> Self {
        Self::new(PredicateKind::In(element, container))
    }

    /// Constructs a negated predicate `\not(inner)`.
    #[must_use]
    #[expect(
        clippy::should_implement_trait,
        reason = "associated constructor mirroring Predicate::and/or"
    )]
    pub fn not(inner: Self) -> Self {
        Self::new(PredicateKind::Not(inner))
    }

    /// Constructs a negated term pattern `\not(term)` in predicate position.
    #[must_use]
    pub fn not_term(term: Term) -> Self {
        Self::new(PredicateKind::NotTerm(term))
    }

    /// Constructs a non-rewritability cut `\not(\exists vars. term)`.
    #[must_use]
    pub fn not_exists_term(vars: impl Into<Box<[(u32, SortId)]>>, term: Term) -> Self {
        let vars = vars.into();
        if vars.is_empty() {
            Self::not_term(term)
        } else {
            Self::new(PredicateKind::NotExistsTerm(Box::new(
                NotExistsTermPayload { vars, term },
            )))
        }
    }

    /// Constructs a matching-logic meet predicate `\ceil(\and(\exists lhs_vars. lhs, subject))`.
    #[must_use]
    pub fn meet(
        lhs_vars: impl Into<Box<[(u32, SortId)]>>,
        lhs: Term,
        subject: Term,
    ) -> Self {
        Self::new(PredicateKind::Meet(Box::new(MeetPayload {
            lhs_vars: lhs_vars.into(),
            lhs,
            subject,
        })))
    }

    /// Constructs a conjunction `\and(conjuncts...)`.
    #[must_use]
    pub fn and(conjuncts: impl Into<Box<[Self]>>) -> Self {
        Self::new(PredicateKind::And(conjuncts.into()))
    }

    /// Constructs a disjunction `\or(disjuncts...)`.
    #[must_use]
    pub fn or(disjuncts: impl Into<Box<[Self]>>) -> Self {
        Self::new(PredicateKind::Or(disjuncts.into()))
    }

    /// Constructs an implication `\implies(antecedent, consequent)`.
    #[must_use]
    pub fn implies(antecedent: Self, consequent: Self) -> Self {
        Self::new(PredicateKind::Implies(antecedent, consequent))
    }

    /// Constructs an existential quantifier `\exists(var_id:sort, body)`.
    #[must_use]
    pub fn exists(var_id: u32, sort: SortId, body: Self) -> Self {
        Self::new(PredicateKind::Exists { var_id, sort, body })
    }

    /// Returns `true` when `self` and `other` share the exact same underlying allocation.
    #[must_use]
    pub fn ptr_eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }

    /// Returns the cached `u64` structural hash.
    #[must_use]
    pub fn cached_hash(&self) -> u64 {
        self.0.hash
    }

    /// Returns the underlying [`PredicateKind`].
    #[must_use]
    pub fn kind(&self) -> &PredicateKind {
        &self.0.kind
    }

    /// Returns `true` when this predicate is `PredicateKind::True`.
    #[must_use]
    pub fn is_true(&self) -> bool {
        matches!(self.0.kind, PredicateKind::True)
    }

    /// Returns `true` when this predicate is `PredicateKind::False`.
    #[must_use]
    pub fn is_false(&self) -> bool {
        matches!(self.0.kind, PredicateKind::False)
    }

    fn node_addr(&self) -> PredAddr {
        PredAddr(Arc::as_ptr(&self.0).addr())
    }

    /// Visits every unique reachable predicate node once in preorder (`O(|V| + |E|)` on DAGs).
    pub fn visit_predicates(
        &self,
        visitor: &mut dyn FnMut(&Self) -> ControlFlow<()>,
    ) -> ControlFlow<()> {
        let mut visited = FxHashSet::default();
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            if !visited.insert(node.node_addr()) {
                continue;
            }
            if visitor(node).is_break() {
                return ControlFlow::Break(());
            }
            push_direct_predicates_rev(node, &mut stack);
        }
        ControlFlow::Continue(())
    }

    /// Visits every unique reachable [`Term`] occurring anywhere in this predicate (`O(|V| + |E|)`).
    pub fn visit_terms(
        &self,
        visitor: &mut dyn FnMut(&Term) -> ControlFlow<()>,
    ) -> ControlFlow<()> {
        let mut visited_terms = FxHashSet::default();
        self.visit_predicates(&mut |pred| match pred.kind() {
            PredicateKind::Equals(left, right) | PredicateKind::In(left, right) => {
                if left
                    .visit_terms_with_seen(&mut visited_terms, visitor)
                    .is_break()
                {
                    return ControlFlow::Break(());
                }
                right.visit_terms_with_seen(&mut visited_terms, visitor)
            }
            PredicateKind::Ceil(term) | PredicateKind::NotTerm(term) => {
                term.visit_terms_with_seen(&mut visited_terms, visitor)
            }
            PredicateKind::NotExistsTerm(payload) => payload
                .term
                .visit_terms_with_seen(&mut visited_terms, visitor),
            PredicateKind::Meet(payload) => {
                if payload
                    .lhs
                    .visit_terms_with_seen(&mut visited_terms, visitor)
                    .is_break()
                {
                    return ControlFlow::Break(());
                }
                payload
                    .subject
                    .visit_terms_with_seen(&mut visited_terms, visitor)
            }
            PredicateKind::True
            | PredicateKind::False
            | PredicateKind::Not(_)
            | PredicateKind::And(_)
            | PredicateKind::Or(_)
            | PredicateKind::Implies(_, _)
            | PredicateKind::Exists { .. } => ControlFlow::Continue(()),
        })
    }
}

impl Default for Predicate {
    fn default() -> Self {
        Self::truth()
    }
}

impl Drop for Predicate {
    fn drop(&mut self) {
        let Some(data) = Arc::get_mut(&mut self.0) else {
            return;
        };
        if !data.kind.has_predicate_children() {
            return;
        }
        let mut work = Vec::new();
        data.kind.detach_children(&mut work);
        while let Some(mut child) = work.pop() {
            if let Some(child_data) = Arc::get_mut(&mut child.0) {
                child_data.kind.detach_children(&mut work);
            }
        }
    }
}

impl PartialEq for Predicate {
    fn eq(&self, other: &Self) -> bool {
        if Arc::ptr_eq(&self.0, &other.0) {
            return true;
        }
        if self.0.hash != other.0.hash {
            return false;
        }
        predicates_structurally_equal(self, other)
    }
}

impl Eq for Predicate {}

impl Hash for Predicate {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.0.hash);
    }
}

impl fmt::Debug for Predicate {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Predicate").field(&self.0.kind).finish()
    }
}

/// Compact symbolic configuration pairing a [`Term`], path-condition [`Predicate`], and substitution.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct PatternState {
    /// Symbolic configuration term.
    pub term: Term,
    /// Path condition constraining symbolic variables in `term`.
    pub predicate: Predicate,
    /// Variable-identifier substitution bindings.
    pub substitution: Vec<(u32, Term)>,
}

impl PatternState {
    /// Creates a symbolic configuration from a term, predicate, and substitution.
    #[must_use]
    pub const fn new(
        term: Term,
        predicate: Predicate,
        substitution: Vec<(u32, Term)>,
    ) -> Self {
        Self {
            term,
            predicate,
            substitution,
        }
    }

    /// Creates an unconstrained symbolic configuration from `term`.
    #[must_use]
    pub fn from_term(term: Term) -> Self {
        Self {
            term,
            predicate: Predicate::truth(),
            substitution: Vec::new(),
        }
    }

    /// Replaces the path-condition predicate.
    #[must_use]
    pub fn with_predicate(mut self, predicate: Predicate) -> Self {
        self.predicate = predicate;
        self
    }

    /// Replaces the substitution bindings.
    #[must_use]
    pub fn with_substitution(mut self, substitution: Vec<(u32, Term)>) -> Self {
        self.substitution = substitution;
        self
    }

    /// Returns `true` when either the term is `\bottom` or the predicate is `False`.
    #[must_use]
    pub fn is_bottom(&self) -> bool {
        matches!(self.term.kind(), TermKind::Bottom { .. }) || self.predicate.is_false()
    }
}

fn push_direct_predicates_rev<'a>(pred: &'a Predicate, stack: &mut Vec<&'a Predicate>) {
    match pred.kind() {
        PredicateKind::True
        | PredicateKind::False
        | PredicateKind::Equals(_, _)
        | PredicateKind::Ceil(_)
        | PredicateKind::In(_, _)
        | PredicateKind::NotTerm(_)
        | PredicateKind::NotExistsTerm(_)
        | PredicateKind::Meet(_) => {}
        PredicateKind::Not(inner) | PredicateKind::Exists { body: inner, .. } => stack.push(inner),
        PredicateKind::And(items) | PredicateKind::Or(items) => {
            for item in items.iter().rev() {
                stack.push(item);
            }
        }
        PredicateKind::Implies(left, right) => {
            stack.push(right);
            stack.push(left);
        }
    }
}

fn predicates_structurally_equal(left: &Predicate, right: &Predicate) -> bool {
    let mut work = vec![(left, right)];
    let mut visited: Option<FxHashSet<(PredAddr, PredAddr)>> = None;
    let mut steps = 0_usize;

    while let Some((lhs, rhs)) = work.pop() {
        if Arc::ptr_eq(&lhs.0, &rhs.0) {
            continue;
        }
        if lhs.0.hash != rhs.0.hash {
            return false;
        }
        steps += 1;
        if steps > VISITED_PAIR_THRESHOLD {
            let seen = visited.get_or_insert_with(FxHashSet::default);
            if !seen.insert((lhs.node_addr(), rhs.node_addr())) {
                continue;
            }
        }
        if !match_and_enqueue_predicate_pair(lhs.kind(), rhs.kind(), &mut work) {
            return false;
        }
    }
    true
}

fn match_and_enqueue_predicate_pair<'a>(
    lhs: &'a PredicateKind,
    rhs: &'a PredicateKind,
    work: &mut Vec<(&'a Predicate, &'a Predicate)>,
) -> bool {
    match (lhs, rhs) {
        (PredicateKind::True, PredicateKind::True)
        | (PredicateKind::False, PredicateKind::False) => true,
        (PredicateKind::Equals(la, ra), PredicateKind::Equals(lb, rb))
        | (PredicateKind::In(la, ra), PredicateKind::In(lb, rb)) => la == lb && ra == rb,
        (PredicateKind::Ceil(a), PredicateKind::Ceil(b))
        | (PredicateKind::NotTerm(a), PredicateKind::NotTerm(b)) => a == b,
        (PredicateKind::NotExistsTerm(a), PredicateKind::NotExistsTerm(b)) => a == b,
        (PredicateKind::Meet(a), PredicateKind::Meet(b)) => a == b,
        (PredicateKind::Not(a), PredicateKind::Not(b)) => {
            work.push((a, b));
            true
        }
        (PredicateKind::And(aa), PredicateKind::And(ab))
        | (PredicateKind::Or(aa), PredicateKind::Or(ab)) => {
            if aa.len() != ab.len() {
                return false;
            }
            for (a, b) in aa.iter().zip(ab.iter()).rev() {
                work.push((a, b));
            }
            true
        }
        (PredicateKind::Implies(la, ra), PredicateKind::Implies(lb, rb)) => {
            work.push((ra, rb));
            work.push((la, lb));
            true
        }
        (
            PredicateKind::Exists {
                var_id: va,
                sort: sa,
                body: ba,
            },
            PredicateKind::Exists {
                var_id: vb,
                sort: sb,
                body: bb,
            },
        ) => {
            if va != vb || sa != sb {
                return false;
            }
            work.push((ba, bb));
            true
        }
        _ => false,
    }
}

fn compute_predicate_hash(kind: &PredicateKind) -> u64 {
    let mut hasher = FxHasher::default();
    match kind {
        PredicateKind::True => 0_u8.hash(&mut hasher),
        PredicateKind::False => 1_u8.hash(&mut hasher),
        PredicateKind::Equals(left, right) => {
            2_u8.hash(&mut hasher);
            left.cached_hash().hash(&mut hasher);
            right.cached_hash().hash(&mut hasher);
        }
        PredicateKind::Ceil(term) => {
            3_u8.hash(&mut hasher);
            term.cached_hash().hash(&mut hasher);
        }
        PredicateKind::In(left, right) => {
            4_u8.hash(&mut hasher);
            left.cached_hash().hash(&mut hasher);
            right.cached_hash().hash(&mut hasher);
        }
        PredicateKind::Not(inner) => {
            5_u8.hash(&mut hasher);
            inner.cached_hash().hash(&mut hasher);
        }
        PredicateKind::NotTerm(term) => {
            10_u8.hash(&mut hasher);
            term.cached_hash().hash(&mut hasher);
        }
        PredicateKind::NotExistsTerm(payload) => {
            11_u8.hash(&mut hasher);
            payload.vars.hash(&mut hasher);
            payload.term.cached_hash().hash(&mut hasher);
        }
        PredicateKind::Meet(payload) => {
            12_u8.hash(&mut hasher);
            payload.lhs_vars.hash(&mut hasher);
            payload.lhs.cached_hash().hash(&mut hasher);
            payload.subject.cached_hash().hash(&mut hasher);
        }
        PredicateKind::And(items) => {
            6_u8.hash(&mut hasher);
            items.len().hash(&mut hasher);
            for item in items.as_ref() {
                item.cached_hash().hash(&mut hasher);
            }
        }
        PredicateKind::Or(items) => {
            7_u8.hash(&mut hasher);
            items.len().hash(&mut hasher);
            for item in items.as_ref() {
                item.cached_hash().hash(&mut hasher);
            }
        }
        PredicateKind::Implies(left, right) => {
            8_u8.hash(&mut hasher);
            left.cached_hash().hash(&mut hasher);
            right.cached_hash().hash(&mut hasher);
        }
        PredicateKind::Exists { var_id, sort, body } => {
            9_u8.hash(&mut hasher);
            var_id.hash(&mut hasher);
            sort.hash(&mut hasher);
            body.cached_hash().hash(&mut hasher);
        }
    }
    hasher.finish()
}
