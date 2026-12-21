//! Fast, strictly-symbolic iterative term matching, compact inline substitutions,
//! and ground-skipping `Arc`-sharing substitution application.

use std::ops::ControlFlow;
use std::sync::Arc;

use rustc_hash::{FxHashMap, FxHashSet};

use crate::native::collections::{PersistentMap, PersistentSet};
use crate::native::predicate::{Predicate, PredicateKind};
use crate::native::simplify::PollTracker;
use crate::native::symbol::{CollectionRole, SortId, Symbol, SymbolTable};
use crate::native::term::{Term, TermKind};
use crate::request::StopReason;

const MEMO_THRESHOLD: usize = 16;

/// Compact inline variable substitution optimized for typical 1–8 variable rules without heap map
/// allocation.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Substitution {
    bindings: Vec<(u32, Term)>,
}

impl Substitution {
    /// Creates an empty substitution.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            bindings: Vec::new(),
        }
    }

    /// Creates an empty substitution with preallocated binding capacity.
    #[must_use]
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            bindings: Vec::with_capacity(capacity),
        }
    }

    /// Wraps an existing `(var_id, Term)` binding vector.
    #[must_use]
    pub const fn from_bindings(bindings: Vec<(u32, Term)>) -> Self {
        Self { bindings }
    }

    /// Returns `true` when no variable bindings are present.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.bindings.is_empty()
    }

    /// Returns the number of bound variables.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.bindings.len()
    }

    /// Looks up the bound [`Term`] for `var_id` via linear scan over the compact inline slice.
    #[must_use]
    pub fn get(&self, var_id: u32) -> Option<&Term> {
        for (id, term) in &self.bindings {
            if *id == var_id {
                return Some(term);
            }
        }
        None
    }

    /// Inserts or replaces the binding for `var_id`, returning the previous [`Term`] if any.
    pub fn insert(&mut self, var_id: u32, value: Term) -> Option<Term> {
        for (id, existing) in &mut self.bindings {
            if *id == var_id {
                return Some(std::mem::replace(existing, value));
            }
        }
        self.bindings.push((var_id, value));
        None
    }

    /// Removes the binding for `var_id`, returning its [`Term`] if present.
    pub fn remove(&mut self, var_id: u32) -> Option<Term> {
        let pos = self.bindings.iter().position(|(id, _)| *id == var_id)?;
        Some(self.bindings.swap_remove(pos).1)
    }

    /// Borrows the underlying `(var_id, Term)` slice.
    #[must_use]
    pub fn entries(&self) -> &[(u32, Term)] {
        &self.bindings
    }

    /// Consumes the substitution and returns its raw `(var_id, Term)` bindings.
    #[must_use]
    pub fn into_vec(self) -> Vec<(u32, Term)> {
        self.bindings
    }

    /// Returns a cloned substitution omitting `var_id` (used when entering `\exists` binders).
    #[must_use]
    pub fn without_var(&self, var_id: u32) -> Self {
        let mut filtered = Vec::with_capacity(self.bindings.len());
        for (id, term) in &self.bindings {
            if *id != var_id {
                filtered.push((*id, term.clone()));
            }
        }
        Self { bindings: filtered }
    }
}

impl IntoIterator for Substitution {
    type Item = (u32, Term);
    type IntoIter = std::vec::IntoIter<(u32, Term)>;

    fn into_iter(self) -> Self::IntoIter {
        self.bindings.into_iter()
    }
}

impl Substitution {
    /// Iterates over the `(variable_id, term)` bindings in insertion order.
    pub fn iter(&self) -> std::slice::Iter<'_, (u32, Term)> {
        self.bindings.iter()
    }
}

impl<'a> IntoIterator for &'a Substitution {
    type Item = &'a (u32, Term);
    type IntoIter = std::slice::Iter<'a, (u32, Term)>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// Result of strictly-symbolic pattern matching.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MatchOutcome {
    /// Pattern matched the subject directly under `substitution` and optional definedness
    /// `side_condition`.
    Matched {
        /// Variable bindings produced by the match.
        substitution: Substitution,
        /// Additional definedness side condition (usually `Predicate::truth()`).
        side_condition: Predicate,
    },
    /// Pattern is provably disjoint from the subject under all valuations.
    NoMatch,
    /// Subject contains symbolic variables or stuck calls that could match under `guard`.
    SymbolicBranch {
        /// Partial or complete variable bindings collected alongside the guard.
        substitution: Substitution,
        /// Residual symbolic equality/definedness guard required for the match to hold.
        guard: Predicate,
    },
}

impl MatchOutcome {
    /// Returns `true` when matching succeeded unconditionally (modulo definedness).
    #[must_use]
    pub const fn is_matched(&self) -> bool {
        matches!(self, Self::Matched { .. })
    }

    /// Returns `true` when pattern and subject are provably disjoint.
    #[must_use]
    pub const fn is_no_match(&self) -> bool {
        matches!(self, Self::NoMatch)
    }

    /// Returns `true` when matching produced a conditional symbolic branch.
    #[must_use]
    pub const fn is_symbolic_branch(&self) -> bool {
        matches!(self, Self::SymbolicBranch { .. })
    }
}

/// Conjoins zero, one, or many predicates into a normalized [`Predicate`].
#[must_use]
pub fn conjoin_predicates(mut predicates: Vec<Predicate>) -> Predicate {
    predicates.retain(|pred| !pred.is_true());
    if predicates.iter().any(Predicate::is_false) {
        return Predicate::falsity();
    }
    match predicates.len() {
        0 => Predicate::truth(),
        1 => predicates.pop().unwrap_or_else(Predicate::truth),
        _ => Predicate::and(predicates),
    }
}

#[derive(Clone)]
enum SubjRef<'a> {
    Borrowed(&'a Term),
    Owned(Term),
}

impl SubjRef<'_> {
    fn as_term(&self) -> &Term {
        match self {
            Self::Borrowed(t) => t,
            Self::Owned(t) => t,
        }
    }
}

#[derive(Clone)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "matcher state tracks orthogonal flags (overloaded, branching, symbolic guard, memory exceeded)"
)]
struct MatchState<'a> {
    check_overloaded: bool,
    allow_branching: bool,
    symbol_table: &'a SymbolTable,
    substitution: Substitution,
    side_conditions: Vec<Predicate>,
    deferred: Vec<(Term, &'a Term)>,
    has_symbolic_guard: bool,
    work: Vec<(&'a Term, SubjRef<'a>, bool)>,
    pending_branches: Vec<MatchState<'a>>,
    alloc_bytes: u64,
    max_remaining_bytes: Option<u64>,
    memory_exceeded: bool,
}

const MAX_AC_BRANCHES: usize = 64;

fn k_permutation_count_exceeds(n: usize, k: usize, cap: usize) -> bool {
    let mut count = 1_usize;
    for i in 0..k {
        count = count.saturating_mul(n.saturating_sub(i));
        if count > cap {
            return true;
        }
    }
    false
}

impl<'a> MatchState<'a> {
    fn new(
        check_overloaded: bool,
        symbol_table: &'a SymbolTable,
        max_remaining_bytes: Option<u64>,
    ) -> Self {
        Self {
            check_overloaded,
            allow_branching: false,
            symbol_table,
            substitution: Substitution::new(),
            side_conditions: Vec::new(),
            deferred: Vec::new(),
            has_symbolic_guard: false,
            work: Vec::new(),
            pending_branches: Vec::new(),
            alloc_bytes: 0,
            max_remaining_bytes,
            memory_exceeded: false,
        }
    }

    fn new_branching(
        check_overloaded: bool,
        symbol_table: &'a SymbolTable,
        max_remaining_bytes: Option<u64>,
    ) -> Self {
        let mut s = Self::new(check_overloaded, symbol_table, max_remaining_bytes);
        s.allow_branching = true;
        s
    }

    fn charge_alloc_bytes(&mut self, bytes: u64) -> bool {
        let next = self.alloc_bytes.saturating_add(bytes);
        if let Some(limit) = self.max_remaining_bytes
            && next > limit
        {
            self.alloc_bytes = next;
            self.memory_exceeded = true;
            return false;
        }
        self.alloc_bytes = next;
        true
    }

    fn try_clone_terms(&mut self, slice: &[Term]) -> Option<Vec<Term>> {
        let bytes = u64::try_from(slice.len())
            .unwrap_or(u64::MAX)
            .saturating_mul(std::mem::size_of::<Term>() as u64);
        if !self.charge_alloc_bytes(bytes) {
            return None;
        }
        let mut out = Vec::new();
        if out.try_reserve_exact(slice.len()).is_err() {
            self.memory_exceeded = true;
            return None;
        }
        out.extend(slice.iter().cloned());
        Some(out)
    }

    fn try_alloc_pairs(&mut self, len: usize) -> Option<Vec<(Term, Term)>> {
        let bytes = u64::try_from(len)
            .unwrap_or(u64::MAX)
            .saturating_mul(std::mem::size_of::<(Term, Term)>() as u64);
        if !self.charge_alloc_bytes(bytes) {
            return None;
        }
        let mut out = Vec::new();
        if out.try_reserve_exact(len).is_err() {
            self.memory_exceeded = true;
            return None;
        }
        Some(out)
    }

    fn fork_without_queue(&self) -> Self {
        Self {
            check_overloaded: self.check_overloaded,
            allow_branching: self.allow_branching,
            symbol_table: self.symbol_table,
            substitution: self.substitution.clone(),
            side_conditions: self.side_conditions.clone(),
            deferred: self.deferred.clone(),
            has_symbolic_guard: self.has_symbolic_guard,
            work: self.work.clone(),
            pending_branches: Vec::new(),
            alloc_bytes: self.alloc_bytes,
            max_remaining_bytes: self.max_remaining_bytes,
            memory_exceeded: self.memory_exceeded,
        }
    }

    fn defer_eq(&mut self, subj: Term, pat: &'a Term) {
        self.has_symbolic_guard = true;
        self.deferred.push((subj, pat));
    }

    fn step(&mut self, pat: &'a Term, subj_ref: SubjRef<'a>, is_root: bool) -> bool {
        if let TermKind::As {
            var_id,
            sort,
            pattern,
        } = pat.kind()
        {
            if !self.match_pattern_variable(*var_id, *sort, false, subj_ref.as_term()) {
                return false;
            }
            self.work.push((pattern, subj_ref, is_root));
            return true;
        }
        let subj = subj_ref.as_term();
        if let TermKind::Variable { id, sort, is_set } = pat.kind() {
            return self.match_pattern_variable(*id, *sort, *is_set, subj);
        }

        if let TermKind::Variable { is_set, .. } = subj.kind() {
            if pat.sort() != subj.sort() {
                return false;
            }
            if matches!(pat.kind(), TermKind::Bottom { .. }) && !*is_set {
                return false;
            }
            self.defer_eq(subj.clone(), pat);
            return true;
        }

        match (pat.kind(), subj.kind()) {
            (TermKind::Bool(a), TermKind::Bool(b)) => a == b,
            (TermKind::Int(a), TermKind::Int(b)) => a == b,
            (TermKind::String(a), TermKind::String(b)) => Arc::ptr_eq(a, b) || a == b,
            (TermKind::Bytes(a), TermKind::Bytes(b)) => Arc::ptr_eq(a, b) || a == b,
            (
                TermKind::DomainValue {
                    sort: sa,
                    value: va,
                },
                TermKind::DomainValue {
                    sort: sb,
                    value: vb,
                },
            ) => {
                sa == sb
                    && (Arc::ptr_eq(va, vb)
                        || va == vb
                        || (self.symbol_table.sort_hook_name(*sa) == Some("FLOAT.Float")
                            && kayo_hooks::FloatLiteral::parse(va).is_ok_and(|la| {
                                kayo_hooks::FloatLiteral::parse(vb)
                                    .is_ok_and(|lb| la.semantic_eq(&lb))
                            })))
            }
            (TermKind::Bottom { sort: sa }, TermKind::Bottom { sort: sb }) => sa == sb,
            _ => self.match_compound(pat, &subj_ref, is_root),
        }
    }

    fn match_compound(&mut self, pat: &'a Term, subj_ref: &SubjRef<'a>, is_root: bool) -> bool {
        match subj_ref {
            SubjRef::Borrowed(subj) => self.match_compound_borrowed(pat, subj, is_root),
            SubjRef::Owned(subj_owned) => self.match_compound_owned(pat, subj_owned, is_root),
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "compound term matcher covering applications, injections, and collections"
    )]
    fn match_compound_borrowed(&mut self, pat: &'a Term, subj: &'a Term, is_root: bool) -> bool {
        match (pat.kind(), subj.kind()) {
            (
                TermKind::Application {
                    symbol: psym,
                    args: pargs,
                },
                TermKind::Application {
                    symbol: ssym,
                    args: sargs,
                },
            ) => self.match_applications_borrowed((pat, psym, pargs), (subj, ssym, sargs), is_root),
            (
                TermKind::Application {
                    symbol: psym,
                    args: pargs,
                },
                TermKind::BuiltinList {
                    sort: ss,
                    items: si,
                },
            ) => self.match_app_against_list(pat, psym, pargs, subj, *ss, si),
            (
                TermKind::Application {
                    symbol: psym,
                    args: pargs,
                },
                TermKind::BuiltinSet {
                    sort: ss,
                    elements: se,
                },
            ) => self.match_app_against_set(pat, psym, pargs, subj, *ss, se),
            (
                TermKind::Application {
                    symbol: psym,
                    args: pargs,
                },
                TermKind::BuiltinMap {
                    sort: ss,
                    entries: se,
                },
            ) => self.match_app_against_map(pat, psym, pargs, subj, *ss, se),
            (
                TermKind::Injection {
                    from: pf,
                    to: pt,
                    child: pc,
                },
                TermKind::Injection {
                    from: sf,
                    to: st,
                    child: sc,
                },
            ) => self.match_injections_borrowed(pat, *pf, *pt, pc, subj, *sf, *st, sc),
            (
                TermKind::Injection { child: pc, .. },
                TermKind::Application { symbol: ssym, .. },
            ) if self.check_overloaded && ssym.is_overloaded() => {
                self.match_overloaded_injection_app(pc, SubjRef::Borrowed(subj), ssym)
            }
            (
                TermKind::Application { symbol: psym, .. },
                TermKind::Injection { child: sc, .. },
            ) if self.check_overloaded && psym.is_overloaded() => {
                self.match_overloaded_app_injection(pat, SubjRef::Borrowed(sc), psym)
            }
            (
                TermKind::BuiltinList {
                    sort: ps,
                    items: pi,
                },
                TermKind::BuiltinList {
                    sort: ss,
                    items: si,
                },
            ) => {
                if ps != ss || pi.len() != si.len() {
                    return false;
                }
                for (p, s) in pi.iter().zip(si.iter()).rev() {
                    self.work.push((p, SubjRef::Borrowed(s), false));
                }
                true
            }
            (
                TermKind::BuiltinSet {
                    sort: ps,
                    elements: pe,
                },
                TermKind::BuiltinSet {
                    sort: ss,
                    elements: se,
                },
            ) => self.match_builtin_set(pat, subj, *ps, pe, *ss, se, true),
            (
                TermKind::BuiltinMap {
                    sort: ps,
                    entries: pe,
                },
                TermKind::BuiltinMap {
                    sort: ss,
                    entries: se,
                },
            ) => self.match_builtin_map(pat, subj, *ps, pe, *ss, se, true),
            (_, TermKind::Application { symbol: ssym, .. })
                if !is_root && pat.sort() == subj.sort() && !ssym.is_pure_constructor() =>
            {
                self.defer_eq(subj.clone(), pat);
                true
            }
            _ => false,
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "owned-subject compound term matcher mirroring borrowed fast path"
    )]
    fn match_compound_owned(&mut self, pat: &'a Term, subj: &Term, is_root: bool) -> bool {
        match (pat.kind(), subj.kind()) {
            (
                TermKind::Application {
                    symbol: psym,
                    args: pargs,
                },
                TermKind::Application {
                    symbol: ssym,
                    args: sargs,
                },
            ) => self.match_applications_owned((pat, psym, pargs), (subj, ssym, sargs), is_root),
            (
                TermKind::Application {
                    symbol: psym,
                    args: pargs,
                },
                TermKind::BuiltinList {
                    sort: ss,
                    items: si,
                },
            ) => self.match_app_against_list(pat, psym, pargs, subj, *ss, si),
            (
                TermKind::Application {
                    symbol: psym,
                    args: pargs,
                },
                TermKind::BuiltinSet {
                    sort: ss,
                    elements: se,
                },
            ) => self.match_app_against_set(pat, psym, pargs, subj, *ss, se),
            (
                TermKind::Application {
                    symbol: psym,
                    args: pargs,
                },
                TermKind::BuiltinMap {
                    sort: ss,
                    entries: se,
                },
            ) => self.match_app_against_map(pat, psym, pargs, subj, *ss, se),
            (
                TermKind::Injection {
                    from: pf,
                    to: pt,
                    child: pc,
                },
                TermKind::Injection {
                    from: sf,
                    to: st,
                    child: sc,
                },
            ) => self.match_injections_owned(pat, *pf, *pt, pc, subj, *sf, *st, sc),
            (
                TermKind::Injection { child: pc, .. },
                TermKind::Application { symbol: ssym, .. },
            ) if self.check_overloaded && ssym.is_overloaded() => {
                self.match_overloaded_injection_app(pc, SubjRef::Owned(subj.clone()), ssym)
            }
            (
                TermKind::Application { symbol: psym, .. },
                TermKind::Injection { child: sc, .. },
            ) if self.check_overloaded && psym.is_overloaded() => {
                self.match_overloaded_app_injection(pat, SubjRef::Owned(sc.clone()), psym)
            }
            (
                TermKind::BuiltinList {
                    sort: ps,
                    items: pi,
                },
                TermKind::BuiltinList {
                    sort: ss,
                    items: si,
                },
            ) => {
                if ps != ss || pi.len() != si.len() {
                    return false;
                }
                for (p, s) in pi.iter().zip(si.iter()).rev() {
                    self.work.push((p, SubjRef::Owned(s.clone()), false));
                }
                true
            }
            (
                TermKind::BuiltinSet {
                    sort: ps,
                    elements: pe,
                },
                TermKind::BuiltinSet {
                    sort: ss,
                    elements: se,
                },
            ) => self.match_builtin_set(pat, subj, *ps, pe, *ss, se, false),
            (
                TermKind::BuiltinMap {
                    sort: ps,
                    entries: pe,
                },
                TermKind::BuiltinMap {
                    sort: ss,
                    entries: se,
                },
            ) => self.match_builtin_map(pat, subj, *ps, pe, *ss, se, false),
            (_, TermKind::Application { symbol: ssym, .. })
                if !is_root && pat.sort() == subj.sort() && !ssym.is_pure_constructor() =>
            {
                self.defer_eq(subj.clone(), pat);
                true
            }
            _ => false,
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "internal injection matcher destructuring both injection nodes"
    )]
    fn match_injections_borrowed(
        &mut self,
        pat: &'a Term,
        pf: SortId,
        pt: SortId,
        pc: &'a Term,
        subj: &'a Term,
        sf: SortId,
        st: SortId,
        sc: &'a Term,
    ) -> bool {
        if pt != st {
            return false;
        }
        if pf == sf {
            self.work.push((pc, SubjRef::Borrowed(sc), false));
            return true;
        }
        if self.symbol_table.is_strict_subsort(sf, pf) {
            let lifted = Term::injection(sf, pf, sc.clone());
            self.work.push((pc, SubjRef::Owned(lifted), false));
            return true;
        }
        if (!sc.is_ground() || !sc.is_constructor_like())
            && self.symbol_table.have_common_subsort(pf, sf)
        {
            self.defer_eq(subj.clone(), pat);
            return true;
        }
        false
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "internal injection matcher destructuring both injection nodes"
    )]
    fn match_injections_owned(
        &mut self,
        pat: &'a Term,
        pf: SortId,
        pt: SortId,
        pc: &'a Term,
        subj: &Term,
        sf: SortId,
        st: SortId,
        sc: &Term,
    ) -> bool {
        if pt != st {
            return false;
        }
        if pf == sf {
            self.work.push((pc, SubjRef::Owned(sc.clone()), false));
            return true;
        }
        if self.symbol_table.is_strict_subsort(sf, pf) {
            let lifted = Term::injection(sf, pf, sc.clone());
            self.work.push((pc, SubjRef::Owned(lifted), false));
            return true;
        }
        if (!sc.is_ground() || !sc.is_constructor_like())
            && self.symbol_table.have_common_subsort(pf, sf)
        {
            self.defer_eq(subj.clone(), pat);
            return true;
        }
        false
    }

    #[expect(
        clippy::too_many_lines,
        reason = "list pattern matching with prefix, suffix, and frame branching"
    )]
    fn match_app_against_list(
        &mut self,
        pat: &'a Term,
        psym: &Symbol,
        pargs: &'a [Term],
        subj: &Term,
        ss: SortId,
        si: &[Term],
    ) -> bool {
        let Some(role) = self.symbol_table.collection_role(psym.id()) else {
            return false;
        };
        match role {
            CollectionRole::ListUnit(ps) => ps == ss && pargs.is_empty() && si.is_empty(),
            CollectionRole::ListElement(ps) => {
                if ps != ss || pargs.len() != 1 || si.len() != 1 {
                    return false;
                }
                self.work
                    .push((&pargs[0], SubjRef::Owned(si[0].clone()), false));
                true
            }
            CollectionRole::ListConcat(ps) => {
                if ps != ss {
                    return false;
                }
                let mut list_parts: Vec<ListPatPart<'a>> = Vec::new();
                flatten_list_pattern(pat, self.symbol_table, &mut list_parts);
                let mut rest_idx: Option<usize> = None;
                for (idx, part) in list_parts.iter().enumerate() {
                    if matches!(part, ListPatPart::List(_)) {
                        if rest_idx.is_some() {
                            if si.is_empty() {
                                for p in &list_parts {
                                    match p {
                                        ListPatPart::Item(_) => return false,
                                        ListPatPart::List(lp) => {
                                            self.work.push((
                                                lp,
                                                SubjRef::Owned(Term::builtin_list(ss, [])),
                                                false,
                                            ));
                                        }
                                    }
                                }
                                return true;
                            }
                            if self.allow_branching && si.len() <= 16 {
                                let list_indices: Vec<usize> = list_parts
                                    .iter()
                                    .enumerate()
                                    .filter_map(|(i, p)| matches!(p, ListPatPart::List(_)).then_some(i))
                                    .collect();
                                if list_indices.len() == 2 {
                                    let i0 = list_indices[0];
                                    let i1 = list_indices[1];
                                    let fixed_before = i0;
                                    let fixed_mid = i1 - i0 - 1;
                                    let fixed_after = list_parts.len() - i1 - 1;
                                    let total_fixed = fixed_before + fixed_mid + fixed_after;
                                    if si.len() < total_fixed {
                                        return false;
                                    }
                                    let free_len = si.len() - total_fixed;
                                    let mut branches: Vec<Vec<(&'a Term, SubjRef<'a>, bool)>> =
                                        Vec::with_capacity(free_len + 1);
                                    for l0 in 0..=free_len {
                                        let mut ops = Vec::with_capacity(list_parts.len());
                                        let mid_start = fixed_before + l0;
                                        let l1_start = mid_start + fixed_mid;
                                        let l1_end = si.len() - fixed_after;
                                        for (off, part) in list_parts[i1 + 1..].iter().enumerate().rev() {
                                            if let ListPatPart::Item(p) = part {
                                                ops.push((*p, SubjRef::Owned(si[l1_end + off].clone()), false));
                                            }
                                        }
                                        if let ListPatPart::List(lp1) = list_parts[i1] {
                                            ops.push((
                                                lp1,
                                                SubjRef::Owned(Term::builtin_list(ss, si[l1_start..l1_end].to_vec())),
                                                false,
                                            ));
                                        }
                                        for (off, part) in list_parts[i0 + 1..i1].iter().enumerate().rev() {
                                            if let ListPatPart::Item(p) = part {
                                                ops.push((*p, SubjRef::Owned(si[mid_start + off].clone()), false));
                                            }
                                        }
                                        if let ListPatPart::List(lp0) = list_parts[i0] {
                                            ops.push((
                                                lp0,
                                                SubjRef::Owned(Term::builtin_list(ss, si[fixed_before..mid_start].to_vec())),
                                                false,
                                            ));
                                        }
                                        for (off, part) in list_parts[..i0].iter().enumerate().rev() {
                                            if let ListPatPart::Item(p) = part {
                                                ops.push((*p, SubjRef::Owned(si[off].clone()), false));
                                            }
                                        }
                                        branches.push(ops);
                                    }
                                    let first = branches.remove(0);
                                    for ops in branches {
                                        let mut forked = self.fork_without_queue();
                                        forked.work.extend(ops);
                                        self.pending_branches.push(forked);
                                    }
                                    self.work.extend(first);
                                    return true;
                                }
                            }
                            self.defer_eq(subj.clone(), pat);
                            return true;
                        }
                        rest_idx = Some(idx);
                    }
                }
                match rest_idx {
                    None => {
                        if list_parts.len() != si.len() {
                            return false;
                        }
                        for (part, item) in list_parts.iter().zip(si.iter()).rev() {
                            if let ListPatPart::Item(p) = part {
                                self.work.push((p, SubjRef::Owned(item.clone()), false));
                            }
                        }
                        true
                    }
                    Some(mid) => {
                        let prefix_len = mid;
                        let suffix_len = list_parts.len() - mid - 1;
                        if si.len() < prefix_len + suffix_len {
                            return false;
                        }
                        let rest_end = si.len() - suffix_len;
                        for (offset, part) in list_parts[mid + 1..].iter().enumerate().rev() {
                            if let ListPatPart::Item(p) = part {
                                self.work.push((
                                    p,
                                    SubjRef::Owned(si[rest_end + offset].clone()),
                                    false,
                                ));
                            }
                        }
                        if let ListPatPart::List(rest_pat) = list_parts[mid] {
                            let Some(rest_vec) = self.try_clone_terms(&si[prefix_len..rest_end])
                            else {
                                return false;
                            };
                            let rest_term = Term::builtin_list(ss, rest_vec);
                            self.work
                                .push((rest_pat, SubjRef::Owned(rest_term), false));
                        }
                        for (offset, part) in list_parts[..mid].iter().enumerate().rev() {
                            if let ListPatPart::Item(p) = part {
                                self.work
                                    .push((p, SubjRef::Owned(si[offset].clone()), false));
                            }
                        }
                        true
                    }
                }
            }
            _ => false,
        }
    }

    fn match_app_against_set(
        &mut self,
        pat: &'a Term,
        psym: &Symbol,
        pargs: &'a [Term],
        subj: &Term,
        ss: SortId,
        se: &PersistentSet,
    ) -> bool {
        let Some(role) = self.symbol_table.collection_role(psym.id()) else {
            return false;
        };
        match role {
            CollectionRole::SetUnit(ps) => ps == ss && pargs.is_empty() && se.is_empty(),
            CollectionRole::SetElement(ps) => {
                if ps != ss || pargs.len() != 1 || se.len() != 1 {
                    return false;
                }
                let s0 = se.iter().next().expect("single set element");
                self.work
                    .push((&pargs[0], SubjRef::Owned(s0.clone()), false));
                true
            }
            CollectionRole::SetConcat(ps) => {
                if ps != ss {
                    return false;
                }
                let mut elem_pats = Vec::new();
                let mut rest_pats = Vec::new();
                flatten_set_pattern(pat, self.symbol_table, &mut elem_pats, &mut rest_pats);
                let se_vec = se.to_vec();
                if rest_pats.is_empty() {
                    return self.match_set_elements(pat, subj, &elem_pats, None, ss, &se_vec);
                }
                if rest_pats.len() == 1 {
                    return self.match_set_elements(
                        pat,
                        subj,
                        &elem_pats,
                        Some(rest_pats[0]),
                        ss,
                        &se_vec,
                    );
                }
                if rest_pats.len() == 2
                    && elem_pats.is_empty()
                    && self.allow_branching
                    && se.len() <= 6
                {
                    let count = 1_usize << se.len();
                    let mut branches = Vec::with_capacity(count);
                    for mask in 0..count {
                        let mut left = Vec::new();
                        let mut right = Vec::new();
                        for (i, item) in se.iter().enumerate() {
                            if (mask & (1 << i)) != 0 {
                                left.push(item.clone());
                            } else {
                                right.push(item.clone());
                            }
                        }
                        branches.push((
                            Term::builtin_set(ss, left),
                            Term::builtin_set(ss, right),
                        ));
                    }
                    let (first_l, first_r) = branches.remove(0);
                    for (bl, br) in branches {
                        let mut forked = self.fork_without_queue();
                        forked.work.push((rest_pats[1], SubjRef::Owned(br), false));
                        forked.work.push((rest_pats[0], SubjRef::Owned(bl), false));
                        self.pending_branches.push(forked);
                    }
                    self.work.push((rest_pats[1], SubjRef::Owned(first_r), false));
                    self.work.push((rest_pats[0], SubjRef::Owned(first_l), false));
                    return true;
                }
                self.defer_eq(subj.clone(), pat);
                true
            }
            _ => false,
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "handles MAP.unit, MAP.element, and MAP.concat O(log N) ground-key and AC-frame matching"
    )]
    fn match_app_against_map(
        &mut self,
        pat: &'a Term,
        psym: &Symbol,
        pargs: &'a [Term],
        subj: &Term,
        ss: SortId,
        se: &PersistentMap,
    ) -> bool {
        let Some(role) = self.symbol_table.collection_role(psym.id()) else {
            return false;
        };
        match role {
            CollectionRole::MapUnit(ps) => ps == ss && pargs.is_empty() && se.is_empty(),
            CollectionRole::MapElement(ps) => {
                if ps != ss || pargs.len() != 2 || se.len() != 1 {
                    return false;
                }
                let (sk, sv) = se.iter().next().expect("single map entry");
                self.work
                    .push((&pargs[1], SubjRef::Owned(sv.clone()), false));
                self.work
                    .push((&pargs[0], SubjRef::Owned(sk.clone()), false));
                true
            }
            CollectionRole::MapConcat(ps) => {
                if ps != ss {
                    return false;
                }
                let mut entry_pats = Vec::new();
                let mut rest_pats = Vec::new();
                flatten_map_pattern(pat, self.symbol_table, &mut entry_pats, &mut rest_pats);
                // Fast O(log N) path for `(Key |-> Val) Rest` when `se` is a validated B-tree
                // and all entry keys are ground canonical keys!
                if se.is_validated_distinct()
                    && rest_pats.len() <= 1
                    && !entry_pats.is_empty()
                    && entry_pats.iter().all(|(k, _)| {
                        k.is_ground()
                            && k.is_constructor_like()
                            && k.is_ceil_free()
                            && !k.contains_overloaded()
                    })
                {
                    if rest_pats.is_empty() && entry_pats.len() != se.len() {
                        return false;
                    }
                    let mut remaining = se.clone();
                    let mut matched_vals: Vec<(&'a Term, Term)> = Vec::with_capacity(entry_pats.len());
                    for (pk, pv) in &entry_pats {
                        let Some((next_rem, val)) = remaining.tree_remove(pk) else {
                            return false;
                        };
                        remaining = next_rem;
                        matched_vals.push((pv, val));
                    }
                    if let Some(rest_pat) = rest_pats.first() {
                        self.work.push((
                            rest_pat,
                            SubjRef::Owned(Term::builtin_map_persistent(ss, remaining)),
                            false,
                        ));
                    }
                    for (pv, sv) in matched_vals.into_iter().rev() {
                        self.work.push((pv, SubjRef::Owned(sv), false));
                    }
                    return true;
                }
                let se_vec = se.to_vec();
                if rest_pats.is_empty() {
                    return self.match_map_entries(pat, subj, &entry_pats, None, ss, &se_vec);
                }
                if rest_pats.len() == 1 {
                    return self.match_map_entries(
                        pat,
                        subj,
                        &entry_pats,
                        Some(rest_pats[0]),
                        ss,
                        &se_vec,
                    );
                }
                if rest_pats.len() == 2
                    && entry_pats.is_empty()
                    && self.allow_branching
                    && se.len() <= 6
                {
                    let count = 1_usize << se.len();
                    let mut branches = Vec::with_capacity(count);
                    for mask in 0..count {
                        let mut left = Vec::new();
                        let mut right = Vec::new();
                        for (i, item) in se.iter().enumerate() {
                            if (mask & (1 << i)) != 0 {
                                left.push(item.clone());
                            } else {
                                right.push(item.clone());
                            }
                        }
                        branches.push((
                            Term::builtin_map(ss, left),
                            Term::builtin_map(ss, right),
                        ));
                    }
                    let (first_l, first_r) = branches.remove(0);
                    for (bl, br) in branches {
                        let mut forked = self.fork_without_queue();
                        forked.work.push((rest_pats[1], SubjRef::Owned(br), false));
                        forked.work.push((rest_pats[0], SubjRef::Owned(bl), false));
                        self.pending_branches.push(forked);
                    }
                    self.work.push((rest_pats[1], SubjRef::Owned(first_r), false));
                    self.work.push((rest_pats[0], SubjRef::Owned(first_l), false));
                    return true;
                }
                self.defer_eq(subj.clone(), pat);
                true
            }
            _ => false,
        }
    }

    fn resolve_known_key<'b>(&'b self, pat: &'b Term) -> Option<&'b Term> {
        if pat.is_ground() && pat.is_constructor_like() {
            return Some(pat);
        }
        if let TermKind::Variable { id, .. } = pat.kind()
            && let Some(bound) = self.substitution.get(*id)
            && bound.is_ground()
            && bound.is_constructor_like()
        {
            return Some(bound);
        }
        None
    }

    #[expect(
        clippy::too_many_lines,
        reason = "AC set element matching with frame and multi-branch enumeration"
    )]
    fn match_set_elements(
        &mut self,
        pat: &'a Term,
        subj: &Term,
        elem_pats: &[&'a Term],
        rest_pat: Option<&'a Term>,
        ss: SortId,
        se: &[Term],
    ) -> bool {
        if rest_pat.is_none() && elem_pats.len() != se.len() {
            return false;
        }
        if se.len() < elem_pats.len() {
            return false;
        }
        let mut used = vec![false; se.len()];
        let mut unmatched = Vec::new();
        for &p_elem in elem_pats {
            if let Some(known) = self.resolve_known_key(p_elem) {
                if let Some(idx) = se
                    .iter()
                    .enumerate()
                    .position(|(i, s)| !used[i] && s == known)
                {
                    used[idx] = true;
                } else if se
                    .iter()
                    .enumerate()
                    .all(|(i, s)| used[i] || (s.is_ground() && s.is_constructor_like()))
                {
                    return false;
                } else {
                    unmatched.push(p_elem);
                }
            } else {
                unmatched.push(p_elem);
            }
        }
        if unmatched.is_empty() {
            if let Some(rest) = rest_pat {
                let rem_len = used.iter().filter(|&&u| !u).count();
                let bytes = u64::try_from(rem_len)
                    .unwrap_or(u64::MAX)
                    .saturating_mul(std::mem::size_of::<Term>() as u64);
                if !self.charge_alloc_bytes(bytes) {
                    return false;
                }
                let mut remaining = Vec::new();
                if remaining.try_reserve_exact(rem_len).is_err() {
                    self.memory_exceeded = true;
                    return false;
                }
                for (i, s) in se.iter().enumerate() {
                    if !used[i] {
                        remaining.push(s.clone());
                    }
                }
                self.work
                    .push((rest, SubjRef::Owned(Term::builtin_set(ss, remaining)), false));
            }
            return true;
        }
        if unmatched.len() == 1 {
            let remaining_indices: Vec<usize> = used
                .iter()
                .enumerate()
                .filter_map(|(i, &u)| (!u).then_some(i))
                .collect();
            if remaining_indices.len() == 1 {
                self.work
                    .push((unmatched[0], SubjRef::Owned(se[remaining_indices[0]].clone()), false));
                if let Some(rest) = rest_pat {
                    self.work
                        .push((rest, SubjRef::Owned(Term::builtin_set(ss, Vec::new())), false));
                }
                return true;
            }
        }
        if !unmatched.is_empty() && (unmatched.len() == 1 || se.len() <= 8) {
            let remaining_indices: Vec<usize> = used
                .iter()
                .enumerate()
                .filter_map(|(i, &u)| (!u).then_some(i))
                .collect();
            if remaining_indices.len() >= unmatched.len() {
                let truncates = if unmatched.len() == 1 {
                    self.allow_branching && remaining_indices.len() > MAX_AC_BRANCHES
                } else {
                    k_permutation_count_exceeds(
                        remaining_indices.len(),
                        unmatched.len(),
                        MAX_AC_BRANCHES,
                    )
                };
                if truncates {
                    self.defer_eq(subj.clone(), pat);
                    return true;
                }
                let mut assignments: Vec<Vec<usize>> = Vec::new();
                if unmatched.len() == 1 {
                    for &idx in &remaining_indices {
                        assignments.push(vec![idx]);
                    }
                } else {
                    let mut current = Vec::with_capacity(unmatched.len());
                    enumerate_k_permutations(
                        &remaining_indices,
                        unmatched.len(),
                        &mut current,
                        &mut assignments,
                        MAX_AC_BRANCHES,
                    );
                }
                if !assignments.is_empty() {
                    let first = assignments.remove(0);
                    for choice in assignments {
                        let mut forked = self.fork_without_queue();
                        if let Some(rest) = rest_pat {
                            let rest_elems: Vec<Term> = remaining_indices
                                .iter()
                                .filter(|idx| !choice.contains(idx))
                                .map(|&i| se[i].clone())
                                .collect();
                            forked.work.push((
                                rest,
                                SubjRef::Owned(Term::builtin_set(ss, rest_elems)),
                                false,
                            ));
                        }
                        for (p_elem, &idx) in unmatched.iter().zip(choice.iter()).rev() {
                            forked.work.push((p_elem, SubjRef::Owned(se[idx].clone()), false));
                        }
                        self.pending_branches.push(forked);
                    }
                    if let Some(rest) = rest_pat {
                        let rest_elems: Vec<Term> = remaining_indices
                            .iter()
                            .filter(|idx| !first.contains(idx))
                            .map(|&i| se[i].clone())
                            .collect();
                        self.work.push((
                            rest,
                            SubjRef::Owned(Term::builtin_set(ss, rest_elems)),
                            false,
                        ));
                    }
                    for (p_elem, &idx) in unmatched.iter().zip(first.iter()).rev() {
                        self.work.push((p_elem, SubjRef::Owned(se[idx].clone()), false));
                    }
                    return true;
                }
            }
        }
        self.defer_eq(subj.clone(), pat);
        true
    }

    #[expect(
        clippy::too_many_lines,
        reason = "AC map entry matching with frame and multi-branch enumeration"
    )]
    fn match_map_entries(
        &mut self,
        pat: &'a Term,
        subj: &Term,
        entry_pats: &[(&'a Term, &'a Term)],
        rest_pat: Option<&'a Term>,
        ss: SortId,
        se: &[(Term, Term)],
    ) -> bool {
        if rest_pat.is_none() && entry_pats.len() != se.len() {
            return false;
        }
        if se.len() < entry_pats.len() {
            return false;
        }
        let mut used = vec![false; se.len()];
        let mut unmatched = Vec::new();
        for &(pk, pv) in entry_pats {
            if let Some(known) = self.resolve_known_key(pk) {
                if let Some(idx) = se
                    .iter()
                    .enumerate()
                    .position(|(i, (sk, _))| !used[i] && sk == known)
                {
                    used[idx] = true;
                    self.work
                        .push((pv, SubjRef::Owned(se[idx].1.clone()), false));
                } else if se
                    .iter()
                    .enumerate()
                    .all(|(i, (sk, _))| used[i] || (sk.is_ground() && sk.is_constructor_like()))
                {
                    return false;
                } else {
                    unmatched.push((pk, pv));
                }
            } else {
                unmatched.push((pk, pv));
            }
        }
        if unmatched.is_empty() {
            if let Some(rest) = rest_pat {
                let rem_len = used.iter().filter(|&&u| !u).count();
                let Some(mut remaining) = self.try_alloc_pairs(rem_len) else {
                    return false;
                };
                for (i, kv) in se.iter().enumerate() {
                    if !used[i] {
                        remaining.push(kv.clone());
                    }
                }
                self.work
                    .push((rest, SubjRef::Owned(Term::builtin_map(ss, remaining)), false));
            }
            return true;
        }
        if unmatched.len() == 1 {
            let remaining_indices: Vec<usize> = used
                .iter()
                .enumerate()
                .filter_map(|(i, &u)| (!u).then_some(i))
                .collect();
            if remaining_indices.len() == 1 {
                let idx = remaining_indices[0];
                self.work
                    .push((unmatched[0].1, SubjRef::Owned(se[idx].1.clone()), false));
                self.work
                    .push((unmatched[0].0, SubjRef::Owned(se[idx].0.clone()), false));
                if let Some(rest) = rest_pat {
                    self.work
                        .push((rest, SubjRef::Owned(Term::builtin_map(ss, Vec::new())), false));
                }
                return true;
            }
        }
        if !unmatched.is_empty() && (unmatched.len() == 1 || se.len() <= 8) {
            let remaining_indices: Vec<usize> = used
                .iter()
                .enumerate()
                .filter_map(|(i, &u)| (!u).then_some(i))
                .collect();
            if remaining_indices.len() >= unmatched.len() {
                let truncates = if unmatched.len() == 1 {
                    self.allow_branching && remaining_indices.len() > MAX_AC_BRANCHES
                } else {
                    k_permutation_count_exceeds(
                        remaining_indices.len(),
                        unmatched.len(),
                        MAX_AC_BRANCHES,
                    )
                };
                if truncates {
                    self.defer_eq(subj.clone(), pat);
                    return true;
                }
                let mut assignments: Vec<Vec<usize>> = Vec::new();
                if unmatched.len() == 1 {
                    for &idx in &remaining_indices {
                        assignments.push(vec![idx]);
                    }
                } else {
                    let mut current = Vec::with_capacity(unmatched.len());
                    enumerate_k_permutations(
                        &remaining_indices,
                        unmatched.len(),
                        &mut current,
                        &mut assignments,
                        MAX_AC_BRANCHES,
                    );
                }
                if !assignments.is_empty() {
                    let first = assignments.remove(0);
                    for choice in assignments {
                        let mut forked = self.fork_without_queue();
                        if let Some(rest) = rest_pat {
                            let rest_entries: Vec<(Term, Term)> = remaining_indices
                                .iter()
                                .filter(|idx| !choice.contains(idx))
                                .map(|&i| se[i].clone())
                                .collect();
                            forked.work.push((
                                rest,
                                SubjRef::Owned(Term::builtin_map(ss, rest_entries)),
                                false,
                            ));
                        }
                        for (&(pk, pv), &idx) in unmatched.iter().zip(choice.iter()).rev() {
                            forked.work.push((pv, SubjRef::Owned(se[idx].1.clone()), false));
                            forked.work.push((pk, SubjRef::Owned(se[idx].0.clone()), false));
                        }
                        self.pending_branches.push(forked);
                    }
                    if let Some(rest) = rest_pat {
                        let rest_entries: Vec<(Term, Term)> = remaining_indices
                            .iter()
                            .filter(|idx| !first.contains(idx))
                            .map(|&i| se[i].clone())
                            .collect();
                        self.work.push((
                            rest,
                            SubjRef::Owned(Term::builtin_map(ss, rest_entries)),
                            false,
                        ));
                    }
                    for (&(pk, pv), &idx) in unmatched.iter().zip(first.iter()).rev() {
                        self.work.push((pv, SubjRef::Owned(se[idx].1.clone()), false));
                        self.work.push((pk, SubjRef::Owned(se[idx].0.clone()), false));
                    }
                    return true;
                }
            }
        }
        self.defer_eq(subj.clone(), pat);
        true
    }

    fn match_pattern_variable(
        &mut self,
        id: u32,
        sort: SortId,
        is_set: bool,
        subj: &Term,
    ) -> bool {
        if sort != subj.sort() {
            return false;
        }
        if !is_set && matches!(subj.kind(), TermKind::Bottom { .. }) {
            return false;
        }
        if let Some(existing) = self.substitution.get(id) {
            if existing.ptr_eq(subj)
                || (existing.cached_hash() == subj.cached_hash() && existing == subj)
            {
                return true;
            }
            if !is_set
                && existing.is_ground()
                && subj.is_ground()
                && existing.is_constructor_like()
                && subj.is_constructor_like()
            {
                return false;
            }
            self.has_symbolic_guard = true;
            self.side_conditions
                .push(Predicate::equals(existing.clone(), subj.clone()));
            return true;
        }
        if !is_set && !subj.is_ceil_free() {
            self.side_conditions.push(Predicate::ceil(subj.clone()));
        }
        self.substitution.insert(id, subj.clone());
        true
    }

    fn match_applications_borrowed(
        &mut self,
        pat_app: (&'a Term, &Symbol, &'a [Term]),
        subj_app: (&'a Term, &Symbol, &'a [Term]),
        is_root: bool,
    ) -> bool {
        let (pat, psym, pargs) = pat_app;
        let (subj, ssym, sargs) = subj_app;
        if let Some((coll_sort, kind)) = self.shared_collection_app_kind(psym, ssym) {
            return self.match_symbolic_collection_apps(pat, subj, coll_sort, kind);
        }
        if psym == ssym {
            if pargs.len() != sargs.len() {
                return false;
            }
            if !is_root
                && !psym.is_constructor()
                && !psym.is_injective()
                && !pargs
                    .iter()
                    .zip(sargs.iter())
                    .all(|(p, s)| matches!(p.kind(), TermKind::Variable { .. }) || p == s)
            {
                self.defer_eq(subj.clone(), pat);
                return true;
            }
            for (p, s) in pargs.iter().zip(sargs.iter()).rev() {
                self.work.push((p, SubjRef::Borrowed(s), false));
            }
            return true;
        }

        if self.check_overloaded
            && psym.is_overloaded()
            && ssym.is_overloaded()
            && psym.epoch() == self.symbol_table.epoch()
            && ssym.epoch() == self.symbol_table.epoch()
            && psym.name() == ssym.name()
            && pargs.len() == sargs.len()
        {
            for (p, s) in pargs.iter().zip(sargs.iter()).rev() {
                self.work.push((p, SubjRef::Borrowed(s), false));
            }
            return true;
        }

        if self.symbol_table.are_symbols_apart(psym.id(), ssym.id()) {
            return false;
        }

        if !is_root && pat.sort() == subj.sort() && !ssym.is_pure_constructor() {
            self.defer_eq(subj.clone(), pat);
            return true;
        }

        false
    }

    fn match_applications_owned(
        &mut self,
        pat_app: (&'a Term, &Symbol, &'a [Term]),
        subj_app: (&Term, &Symbol, &[Term]),
        is_root: bool,
    ) -> bool {
        let (pat, psym, pargs) = pat_app;
        let (subj, ssym, sargs) = subj_app;
        if let Some((coll_sort, kind)) = self.shared_collection_app_kind(psym, ssym) {
            return self.match_symbolic_collection_apps(pat, subj, coll_sort, kind);
        }
        if psym == ssym {
            if pargs.len() != sargs.len() {
                return false;
            }
            if !is_root
                && !psym.is_constructor()
                && !psym.is_injective()
                && !pargs
                    .iter()
                    .zip(sargs.iter())
                    .all(|(p, s)| matches!(p.kind(), TermKind::Variable { .. }) || p == s)
            {
                self.defer_eq(subj.clone(), pat);
                return true;
            }
            for (p, s) in pargs.iter().zip(sargs.iter()).rev() {
                self.work.push((p, SubjRef::Owned(s.clone()), false));
            }
            return true;
        }

        if self.check_overloaded
            && psym.is_overloaded()
            && ssym.is_overloaded()
            && psym.epoch() == self.symbol_table.epoch()
            && ssym.epoch() == self.symbol_table.epoch()
            && psym.name() == ssym.name()
            && pargs.len() == sargs.len()
        {
            for (p, s) in pargs.iter().zip(sargs.iter()).rev() {
                self.work.push((p, SubjRef::Owned(s.clone()), false));
            }
            return true;
        }

        if self.symbol_table.are_symbols_apart(psym.id(), ssym.id()) {
            return false;
        }

        if !is_root && pat.sort() == subj.sort() && !ssym.is_pure_constructor() {
            self.defer_eq(subj.clone(), pat);
            return true;
        }

        false
    }

    fn shared_collection_app_kind(
        &self,
        psym: &Symbol,
        ssym: &Symbol,
    ) -> Option<(SortId, SymbolicCollKind)> {
        let p_role = self.symbol_table.collection_role(psym.id())?;
        let s_role = self.symbol_table.collection_role(ssym.id())?;
        let (ps, pk) = collection_role_sort_and_kind(p_role);
        let (ss, sk) = collection_role_sort_and_kind(s_role);
        (ps == ss && pk == sk).then_some((ps, pk))
    }

    #[expect(
        clippy::too_many_lines,
        reason = "A/AC/unit collection matching across symbolic-frame List, Set, and Map applications"
    )]
    fn match_symbolic_collection_apps(
        &mut self,
        pat: &'a Term,
        subj: &Term,
        coll_sort: SortId,
        kind: SymbolicCollKind,
    ) -> bool {
        match kind {
            SymbolicCollKind::List => {
                let mut pat_atoms: Vec<ListPatAtom<'a>> = Vec::new();
                flatten_list_pat_atoms(pat, coll_sort, self.symbol_table, &mut pat_atoms);
                let mut subj_atoms: Vec<ListSubjAtom> = Vec::new();
                flatten_list_subj_atoms(subj, coll_sort, self.symbol_table, &mut subj_atoms);

                let mut p_start = 0_usize;
                let mut p_end = pat_atoms.len();
                let mut s_start = 0_usize;
                let mut s_end = subj_atoms.len();

                while p_start < p_end && s_start < s_end {
                    match (&pat_atoms[p_start], &subj_atoms[s_start]) {
                        (ListPatAtom::Elem(pe), ListSubjAtom::Elem(se)) => {
                            self.work.push((pe, SubjRef::Owned(se.clone()), false));
                            p_start += 1;
                            s_start += 1;
                        }
                        _ => break,
                    }
                }
                while p_end > p_start && s_end > s_start {
                    match (&pat_atoms[p_end - 1], &subj_atoms[s_end - 1]) {
                        (ListPatAtom::Elem(pe), ListSubjAtom::Elem(se)) => {
                            self.work.push((pe, SubjRef::Owned(se.clone()), false));
                            p_end -= 1;
                            s_end -= 1;
                        }
                        _ => break,
                    }
                }

                let rem_p = &pat_atoms[p_start..p_end];
                let rem_s = &subj_atoms[s_start..s_end];
                if rem_p.is_empty() && rem_s.is_empty() {
                    return true;
                }
                if rem_p.len() == 1
                    && let ListPatAtom::Frame(pf) = rem_p[0]
                {
                    let rebuilt = rebuild_list_from_atoms(
                        coll_sort,
                        rem_s,
                        self.symbol_table,
                    );
                    self.work.push((pf, SubjRef::Owned(rebuilt), false));
                    return true;
                }
                if rem_p.is_empty() && rem_s.iter().all(|a| matches!(a, ListSubjAtom::Elem(_))) {
                    return false;
                }
                self.defer_eq(subj.clone(), pat);
                true
            }
            SymbolicCollKind::Set => {
                let mut pat_elems: Vec<&'a Term> = Vec::new();
                let mut pat_frames: Vec<&'a Term> = Vec::new();
                flatten_set_pat_atoms(
                    pat,
                    coll_sort,
                    self.symbol_table,
                    &mut pat_elems,
                    &mut pat_frames,
                );
                let mut subj_elems: Vec<Term> = Vec::new();
                let mut subj_frames: Vec<Term> = Vec::new();
                flatten_set_subj_atoms(
                    subj,
                    coll_sort,
                    self.symbol_table,
                    &mut subj_elems,
                    &mut subj_frames,
                );

                if pat_frames.len() <= 1 && pat_elems.len() == 1 && !subj_elems.is_empty() {
                    let pe = pat_elems[0];
                    let rest_pat = pat_frames.first().copied();
                    // Try matching `pe` against each concrete subject element (AC!).
                    // When `subj_frames` is non-empty and branching is allowed, also add a
                    // symbolic-guard branch for the case where `pe` matches inside `subj_frames`.
                    if self.allow_branching && !subj_frames.is_empty() {
                        let mut sym_fork = self.fork_without_queue();
                        sym_fork.defer_eq(subj.clone(), pat);
                        self.pending_branches.push(sym_fork);
                    }
                    for choice_idx in 1..subj_elems.len() {
                        let mut forked = self.fork_without_queue();
                        if let Some(rest) = rest_pat {
                            let rem = rebuild_set_from_atoms(
                                coll_sort,
                                &subj_elems,
                                Some(choice_idx),
                                &subj_frames,
                                self.symbol_table,
                            );
                            forked.work.push((rest, SubjRef::Owned(rem), false));
                        } else if subj_elems.len() != 1 || !subj_frames.is_empty() {
                            continue;
                        }
                        forked
                            .work
                            .push((pe, SubjRef::Owned(subj_elems[choice_idx].clone()), false));
                        self.pending_branches.push(forked);
                    }
                    if let Some(rest) = rest_pat {
                        let rem = rebuild_set_from_atoms(
                            coll_sort,
                            &subj_elems,
                            Some(0),
                            &subj_frames,
                            self.symbol_table,
                        );
                        self.work.push((rest, SubjRef::Owned(rem), false));
                    } else if subj_elems.len() != 1 || !subj_frames.is_empty() {
                        self.defer_eq(subj.clone(), pat);
                        return true;
                    }
                    self.work
                        .push((pe, SubjRef::Owned(subj_elems[0].clone()), false));
                    return true;
                }
                self.defer_eq(subj.clone(), pat);
                true
            }
            SymbolicCollKind::Map => {
                let mut pat_entries: Vec<(&'a Term, &'a Term)> = Vec::new();
                let mut pat_frames: Vec<&'a Term> = Vec::new();
                flatten_map_pat_atoms(
                    pat,
                    coll_sort,
                    self.symbol_table,
                    &mut pat_entries,
                    &mut pat_frames,
                );
                let mut subj_entries: Vec<(Term, Term)> = Vec::new();
                let mut subj_frames: Vec<Term> = Vec::new();
                flatten_map_subj_atoms(
                    subj,
                    coll_sort,
                    self.symbol_table,
                    &mut subj_entries,
                    &mut subj_frames,
                );

                if pat_frames.len() <= 1 && pat_entries.len() == 1 && !subj_entries.is_empty() {
                    let (pk, pv) = pat_entries[0];
                    let rest_pat = pat_frames.first().copied();
                    if self.allow_branching && !subj_frames.is_empty() {
                        let mut sym_fork = self.fork_without_queue();
                        sym_fork.defer_eq(subj.clone(), pat);
                        self.pending_branches.push(sym_fork);
                    }
                    for choice_idx in 1..subj_entries.len() {
                        let mut forked = self.fork_without_queue();
                        if let Some(rest) = rest_pat {
                            let rem = rebuild_map_from_atoms(
                                coll_sort,
                                &subj_entries,
                                Some(choice_idx),
                                &subj_frames,
                                self.symbol_table,
                            );
                            forked.work.push((rest, SubjRef::Owned(rem), false));
                        } else if subj_entries.len() != 1 || !subj_frames.is_empty() {
                            continue;
                        }
                        forked
                            .work
                            .push((pv, SubjRef::Owned(subj_entries[choice_idx].1.clone()), false));
                        forked
                            .work
                            .push((pk, SubjRef::Owned(subj_entries[choice_idx].0.clone()), false));
                        self.pending_branches.push(forked);
                    }
                    if let Some(rest) = rest_pat {
                        let rem = rebuild_map_from_atoms(
                            coll_sort,
                            &subj_entries,
                            Some(0),
                            &subj_frames,
                            self.symbol_table,
                        );
                        self.work.push((rest, SubjRef::Owned(rem), false));
                    } else if subj_entries.len() != 1 || !subj_frames.is_empty() {
                        self.defer_eq(subj.clone(), pat);
                        return true;
                    }
                    self.work
                        .push((pv, SubjRef::Owned(subj_entries[0].1.clone()), false));
                    self.work
                        .push((pk, SubjRef::Owned(subj_entries[0].0.clone()), false));
                    return true;
                }
                self.defer_eq(subj.clone(), pat);
                true
            }
        }
    }

    fn match_overloaded_injection_app(
        &mut self,
        pc: &'a Term,
        subj: SubjRef<'a>,
        ssym: &Symbol,
    ) -> bool {
        if let TermKind::Application { symbol: psym, .. } = pc.kind()
            && psym.is_overloaded()
            && psym.epoch() == self.symbol_table.epoch()
            && ssym.epoch() == self.symbol_table.epoch()
            && psym.name() == ssym.name()
            && psym.arity() == ssym.arity()
        {
            self.work.push((pc, subj, false));
            return true;
        }
        false
    }

    fn match_overloaded_app_injection(
        &mut self,
        pat: &'a Term,
        sc: SubjRef<'a>,
        psym: &Symbol,
    ) -> bool {
        if let TermKind::Application { symbol: ssym, .. } = sc.as_term().kind()
            && ssym.is_overloaded()
            && psym.epoch() == self.symbol_table.epoch()
            && ssym.epoch() == self.symbol_table.epoch()
            && psym.name() == ssym.name()
            && psym.arity() == ssym.arity()
        {
            self.work.push((pat, sc, false));
            return true;
        }
        false
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "internal set matcher destructuring both sets"
    )]
    fn match_builtin_set(
        &mut self,
        pat: &'a Term,
        subj: &Term,
        ps: SortId,
        pe: &'a PersistentSet,
        ss: SortId,
        se: &PersistentSet,
        _borrowed: bool,
    ) -> bool {
        if ps != ss || pe.len() != se.len() {
            return false;
        }
        if pe.is_empty() {
            return true;
        }
        if pe.len() == 1 {
            let p0 = pe.iter().next().expect("single set pattern");
            let s0 = se.iter().next().expect("single set subject");
            self.work.push((p0, SubjRef::Owned(s0.clone()), false));
            return true;
        }
        let pats: Vec<&'a Term> = pe.iter().collect();
        let subj_vec = se.to_vec();
        self.match_set_elements(pat, subj, &pats, None, ss, &subj_vec)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "internal map matcher destructuring both maps"
    )]
    fn match_builtin_map(
        &mut self,
        pat: &'a Term,
        subj: &Term,
        ps: SortId,
        pe: &'a PersistentMap,
        ss: SortId,
        se: &PersistentMap,
        _borrowed: bool,
    ) -> bool {
        if ps != ss || pe.len() != se.len() {
            return false;
        }
        if pe.is_empty() {
            return true;
        }
        if pe.len() == 1 {
            let (pk, pv) = pe.iter().next().expect("single map pattern");
            let (sk, sv) = se.iter().next().expect("single map subject");
            self.work.push((pv, SubjRef::Owned(sv.clone()), false));
            self.work.push((pk, SubjRef::Owned(sk.clone()), false));
            return true;
        }
        let pats: Vec<(&'a Term, &'a Term)> = pe.iter().map(|(k, v)| (k, v)).collect();
        let subj_vec = se.to_vec();
        self.match_map_entries(pat, subj, &pats, None, ss, &subj_vec)
    }
}

enum ListPatPart<'a> {
    Item(&'a Term),
    List(&'a Term),
}

fn flatten_list_pattern<'a>(
    root: &'a Term,
    table: &SymbolTable,
    out: &mut Vec<ListPatPart<'a>>,
) {
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        match node.kind() {
            TermKind::BuiltinList { items, .. } => {
                for item in items {
                    out.push(ListPatPart::Item(item));
                }
            }
            TermKind::Application { symbol, args } => match table.collection_role(symbol.id()) {
                Some(CollectionRole::ListUnit(_)) => {}
                Some(CollectionRole::ListElement(_)) if args.len() == 1 => {
                    out.push(ListPatPart::Item(&args[0]));
                }
                Some(CollectionRole::ListConcat(_)) if args.len() == 2 => {
                    stack.push(&args[1]);
                    stack.push(&args[0]);
                }
                _ => out.push(ListPatPart::List(node)),
            },
            _ => out.push(ListPatPart::List(node)),
        }
    }
}

fn flatten_set_pattern<'a>(
    root: &'a Term,
    table: &SymbolTable,
    elems: &mut Vec<&'a Term>,
    rest: &mut Vec<&'a Term>,
) {
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        match node.kind() {
            TermKind::BuiltinSet { elements, .. } => {
                elems.extend(elements.iter());
            }
            TermKind::Application { symbol, args } => match table.collection_role(symbol.id()) {
                Some(CollectionRole::SetUnit(_)) => {}
                Some(CollectionRole::SetElement(_)) if args.len() == 1 => {
                    elems.push(&args[0]);
                }
                Some(CollectionRole::SetConcat(_)) if args.len() == 2 => {
                    stack.push(&args[1]);
                    stack.push(&args[0]);
                }
                _ => rest.push(node),
            },
            _ => rest.push(node),
        }
    }
}

fn flatten_map_pattern<'a>(
    root: &'a Term,
    table: &SymbolTable,
    entries: &mut Vec<(&'a Term, &'a Term)>,
    rest: &mut Vec<&'a Term>,
) {
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        match node.kind() {
            TermKind::BuiltinMap { entries: items, .. } => {
                for (k, v) in items {
                    entries.push((k, v));
                }
            }
            TermKind::Application { symbol, args } => match table.collection_role(symbol.id()) {
                Some(CollectionRole::MapUnit(_)) => {}
                Some(CollectionRole::MapElement(_)) if args.len() == 2 => {
                    entries.push((&args[0], &args[1]));
                }
                Some(CollectionRole::MapConcat(_)) if args.len() == 2 => {
                    stack.push(&args[1]);
                    stack.push(&args[0]);
                }
                _ => rest.push(node),
            },
            _ => rest.push(node),
        }
    }
}

/// Strictly-symbolic iterative pattern matcher.
///
/// Uses `Term::ptr_eq`, cached hashes, and 1-bit `TermFlags::CONTAINS_OVERLOADED` /
/// `TermFlags::IS_CEIL_FREE` skips while remaining 100% sound on symbolic terms with free
/// variables, non-linear occurrences, and stuck function calls.
#[must_use]
pub fn match_term(pattern: &Term, subject: &Term, symbol_table: &SymbolTable) -> MatchOutcome {
    match_term_inner(pattern, subject, symbol_table, None).0
}

/// Strictly-symbolic iterative pattern matcher that enforces `polls`'s memory budget on
/// collection-slicing allocations.
///
/// # Errors
/// Returns [`StopReason::MemoryLimit`] if slicing a builtin collection exceeds the configured
/// memory budget or host allocation fails.
pub fn match_term_tracked(
    pattern: &Term,
    subject: &Term,
    symbol_table: &SymbolTable,
    polls: &mut PollTracker,
) -> Result<MatchOutcome, StopReason> {
    let remaining = polls.remaining_memory_bytes();
    let (outcome, alloc_bytes, memory_exceeded) =
        match_term_inner(pattern, subject, symbol_table, remaining);
    if memory_exceeded {
        let _ = polls.charge_memory(alloc_bytes.max(1), "pattern match collection slice");
        if polls.stop_reason() != Some(StopReason::MemoryLimit) {
            polls.record_stop_with_detail(
                StopReason::MemoryLimit,
                format!("pattern match collection slice failed to allocate {alloc_bytes} bytes"),
            );
        }
        return Err(StopReason::MemoryLimit);
    }
    if alloc_bytes > 0 {
        polls.charge_memory(alloc_bytes, "pattern match collection slice")?;
    }
    Ok(outcome)
}

fn match_term_inner(
    pattern: &Term,
    subject: &Term,
    symbol_table: &SymbolTable,
    max_remaining_bytes: Option<u64>,
) -> (MatchOutcome, u64, bool) {
    if pattern.is_ground() && pattern.ptr_eq(subject) {
        return (
            MatchOutcome::Matched {
                substitution: Substitution::new(),
                side_condition: Predicate::truth(),
            },
            0,
            false,
        );
    }

    let check_overloaded = pattern.contains_overloaded() || subject.contains_overloaded();
    if root_heads_disjoint(pattern, subject, symbol_table, check_overloaded) {
        return (MatchOutcome::NoMatch, 0, false);
    }

    let mut initial_state = MatchState::new(check_overloaded, symbol_table, max_remaining_bytes);
    if !initial_state.step(pattern, SubjRef::Borrowed(subject), true) {
        return (
            MatchOutcome::NoMatch,
            initial_state.alloc_bytes,
            initial_state.memory_exceeded,
        );
    }
    let mut active = vec![initial_state];
    let mut total_alloc = 0_u64;
    let mut any_mem_exceeded = false;
    while let Some(mut state) = active.pop() {
        let mut ok = true;
        while let Some((pat, subj, is_root)) = state.work.pop() {
            if pat.is_ground() && pat.ptr_eq(subj.as_term()) {
                continue;
            }
            if !state.step(pat, subj, is_root) {
                ok = false;
                break;
            }
            if !state.pending_branches.is_empty() {
                for branch in state.pending_branches.drain(..).rev() {
                    active.push(branch);
                }
            }
        }
        for branch in state.pending_branches.drain(..).rev() {
            active.push(branch);
        }
        total_alloc = total_alloc.saturating_add(state.alloc_bytes);
        any_mem_exceeded |= state.memory_exceeded;
        if any_mem_exceeded {
            return (MatchOutcome::NoMatch, total_alloc, true);
        }
        if ok {
            return (finish_state(state, subject), total_alloc, false);
        }
    }
    (MatchOutcome::NoMatch, total_alloc, any_mem_exceeded)
}

fn root_heads_disjoint(
    pattern: &Term,
    subject: &Term,
    symbol_table: &SymbolTable,
    check_overloaded: bool,
) -> bool {
    !check_overloaded
        && matches!(
            (pattern.kind(), subject.kind()),
            (
                TermKind::Application {
                    symbol: psym,
                    args: pargs,
                },
                TermKind::Application {
                    symbol: ssym,
                    args: sargs,
                },
            ) if (psym != ssym || pargs.len() != sargs.len())
                && symbol_table.collection_role(psym.id()).is_none()
                && symbol_table.collection_role(ssym.id()).is_none()
        )
}

fn finish_state(mut state: MatchState<'_>, subject: &Term) -> MatchOutcome {
    let deferred = std::mem::take(&mut state.deferred);
    for (subj, pat) in deferred {
        let instantiated = apply_substitution(pat, &state.substitution, state.symbol_table);
        state
            .side_conditions
            .push(Predicate::equals(subj, instantiated));
    }
    let guard = conjoin_predicates(state.side_conditions);
    debug_assert!(
        bound_vars_eliminated(&guard, &state.substitution, subject),
        "match guard retains a free occurrence of a variable bound by the match substitution"
    );
    if state.has_symbolic_guard {
        MatchOutcome::SymbolicBranch {
            substitution: state.substitution,
            guard,
        }
    } else {
        MatchOutcome::Matched {
            substitution: state.substitution,
            side_condition: guard,
        }
    }
}

fn bound_vars_eliminated(guard: &Predicate, substitution: &Substitution, subject: &Term) -> bool {
    if substitution.is_empty() || guard.is_true() {
        return true;
    }
    let mut subject_vars: FxHashSet<u32> = FxHashSet::default();
    let _ = subject.visit_terms(&mut |sub| {
        if let TermKind::Variable { id, .. } = sub.kind() {
            subject_vars.insert(*id);
        }
        ControlFlow::Continue(())
    });
    let mut eliminated = true;
    let _ = guard.visit_terms(&mut |sub| {
        if let TermKind::Variable { id, .. } = sub.kind()
            && substitution.get(*id).is_some()
            && !subject_vars.contains(id)
        {
            eliminated = false;
            return ControlFlow::Break(());
        }
        ControlFlow::Continue(())
    });
    eliminated
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SymbolicCollKind {
    List,
    Set,
    Map,
}

enum ListPatAtom<'a> {
    Elem(&'a Term),
    Frame(&'a Term),
}

enum ListSubjAtom {
    Elem(Term),
    Frame(Term),
}

const fn collection_role_sort_and_kind(role: CollectionRole) -> (SortId, SymbolicCollKind) {
    match role {
        CollectionRole::ListUnit(s)
        | CollectionRole::ListElement(s)
        | CollectionRole::ListConcat(s) => (s, SymbolicCollKind::List),
        CollectionRole::SetUnit(s)
        | CollectionRole::SetElement(s)
        | CollectionRole::SetConcat(s) => (s, SymbolicCollKind::Set),
        CollectionRole::MapUnit(s)
        | CollectionRole::MapElement(s)
        | CollectionRole::MapConcat(s) => (s, SymbolicCollKind::Map),
    }
}

fn flatten_list_pat_atoms<'a>(
    term: &'a Term,
    coll_sort: SortId,
    table: &SymbolTable,
    out: &mut Vec<ListPatAtom<'a>>,
) {
    match term.kind() {
        TermKind::Application { symbol, args } => match table.collection_role(symbol.id()) {
            Some(CollectionRole::ListUnit(s)) if s == coll_sort && args.is_empty() => {}
            Some(CollectionRole::ListElement(s)) if s == coll_sort && args.len() == 1 => {
                out.push(ListPatAtom::Elem(&args[0]));
            }
            Some(CollectionRole::ListConcat(s)) if s == coll_sort && args.len() == 2 => {
                flatten_list_pat_atoms(&args[0], coll_sort, table, out);
                flatten_list_pat_atoms(&args[1], coll_sort, table, out);
            }
            _ => out.push(ListPatAtom::Frame(term)),
        },
        TermKind::BuiltinList { sort, items } if *sort == coll_sort => {
            for item in items {
                out.push(ListPatAtom::Elem(item));
            }
        }
        _ => out.push(ListPatAtom::Frame(term)),
    }
}

fn flatten_list_subj_atoms(
    term: &Term,
    coll_sort: SortId,
    table: &SymbolTable,
    out: &mut Vec<ListSubjAtom>,
) {
    match term.kind() {
        TermKind::Application { symbol, args } => match table.collection_role(symbol.id()) {
            Some(CollectionRole::ListUnit(s)) if s == coll_sort && args.is_empty() => {}
            Some(CollectionRole::ListElement(s)) if s == coll_sort && args.len() == 1 => {
                out.push(ListSubjAtom::Elem(args[0].clone()));
            }
            Some(CollectionRole::ListConcat(s)) if s == coll_sort && args.len() == 2 => {
                flatten_list_subj_atoms(&args[0], coll_sort, table, out);
                flatten_list_subj_atoms(&args[1], coll_sort, table, out);
            }
            _ => out.push(ListSubjAtom::Frame(term.clone())),
        },
        TermKind::BuiltinList { sort, items } if *sort == coll_sort => {
            for item in items {
                out.push(ListSubjAtom::Elem(item.clone()));
            }
        }
        _ => out.push(ListSubjAtom::Frame(term.clone())),
    }
}

fn rebuild_list_from_atoms(
    coll_sort: SortId,
    atoms: &[ListSubjAtom],
    table: &SymbolTable,
) -> Term {
    if atoms.is_empty() {
        return Term::builtin_list(coll_sort, Vec::new());
    }
    if atoms.iter().all(|a| matches!(a, ListSubjAtom::Elem(_))) {
        let items: Vec<Term> = atoms
            .iter()
            .filter_map(|a| match a {
                ListSubjAtom::Elem(e) => Some(e.clone()),
                ListSubjAtom::Frame(_) => None,
            })
            .collect();
        return Term::builtin_list(coll_sort, items);
    }
    let syms = table.collection_symbols(coll_sort);
    let concat_sym = syms.and_then(|cs| table.symbol_by_name(cs.concat.as_ref()));
    let elem_sym = syms.and_then(|cs| table.symbol_by_name(cs.element.as_ref()));
    let mut parts: Vec<Term> = Vec::with_capacity(atoms.len());
    for atom in atoms {
        match atom {
            ListSubjAtom::Frame(f) => parts.push(f.clone()),
            ListSubjAtom::Elem(e) => {
                if let Some(es) = elem_sym {
                    parts.push(Term::application(es.clone(), vec![e.clone()]));
                } else {
                    parts.push(Term::builtin_list(coll_sort, vec![e.clone()]));
                }
            }
        }
    }
    let Some(csym) = concat_sym else {
        return parts.into_iter().next().unwrap_or_else(|| Term::builtin_list(coll_sort, Vec::new()));
    };
    let mut iter = parts.into_iter();
    let Some(first) = iter.next() else {
        return Term::builtin_list(coll_sort, Vec::new());
    };
    iter.fold(first, |acc, next| {
        Term::application(csym.clone(), vec![acc, next])
    })
}

fn flatten_set_pat_atoms<'a>(
    term: &'a Term,
    coll_sort: SortId,
    table: &SymbolTable,
    elems: &mut Vec<&'a Term>,
    frames: &mut Vec<&'a Term>,
) {
    match term.kind() {
        TermKind::Application { symbol, args } => match table.collection_role(symbol.id()) {
            Some(CollectionRole::SetUnit(s)) if s == coll_sort && args.is_empty() => {}
            Some(CollectionRole::SetElement(s)) if s == coll_sort && args.len() == 1 => {
                elems.push(&args[0]);
            }
            Some(CollectionRole::SetConcat(s)) if s == coll_sort && args.len() == 2 => {
                flatten_set_pat_atoms(&args[0], coll_sort, table, elems, frames);
                flatten_set_pat_atoms(&args[1], coll_sort, table, elems, frames);
            }
            _ => frames.push(term),
        },
        TermKind::BuiltinSet { sort, elements } if *sort == coll_sort => {
            for e in elements {
                elems.push(e);
            }
        }
        _ => frames.push(term),
    }
}

fn flatten_set_subj_atoms(
    term: &Term,
    coll_sort: SortId,
    table: &SymbolTable,
    elems: &mut Vec<Term>,
    frames: &mut Vec<Term>,
) {
    match term.kind() {
        TermKind::Application { symbol, args } => match table.collection_role(symbol.id()) {
            Some(CollectionRole::SetUnit(s)) if s == coll_sort && args.is_empty() => {}
            Some(CollectionRole::SetElement(s)) if s == coll_sort && args.len() == 1 => {
                elems.push(args[0].clone());
            }
            Some(CollectionRole::SetConcat(s)) if s == coll_sort && args.len() == 2 => {
                flatten_set_subj_atoms(&args[0], coll_sort, table, elems, frames);
                flatten_set_subj_atoms(&args[1], coll_sort, table, elems, frames);
            }
            _ => frames.push(term.clone()),
        },
        TermKind::BuiltinSet { sort, elements } if *sort == coll_sort => {
            elems.extend(elements.iter().cloned());
        }
        _ => frames.push(term.clone()),
    }
}

fn rebuild_set_from_atoms(
    coll_sort: SortId,
    elems: &[Term],
    skip_elem: Option<usize>,
    frames: &[Term],
    table: &SymbolTable,
) -> Term {
    let rem_elems: Vec<Term> = elems
        .iter()
        .enumerate()
        .filter(|(i, _)| Some(*i) != skip_elem)
        .map(|(_, e)| e.clone())
        .collect();
    if frames.is_empty() {
        return Term::builtin_set(coll_sort, rem_elems);
    }
    let syms = table.collection_symbols(coll_sort);
    let concat_sym = syms.and_then(|cs| table.symbol_by_name(cs.concat.as_ref()));
    let elem_sym = syms.and_then(|cs| table.symbol_by_name(cs.element.as_ref()));
    let mut parts: Vec<Term> = Vec::with_capacity(rem_elems.len() + frames.len());
    for e in rem_elems {
        if let Some(es) = elem_sym {
            parts.push(Term::application(es.clone(), vec![e]));
        } else {
            parts.push(Term::builtin_set(coll_sort, vec![e]));
        }
    }
    parts.extend(frames.iter().cloned());
    let Some(csym) = concat_sym else {
        return parts
            .into_iter()
            .next()
            .unwrap_or_else(|| Term::builtin_set(coll_sort, Vec::new()));
    };
    let mut iter = parts.into_iter();
    let Some(first) = iter.next() else {
        return Term::builtin_set(coll_sort, Vec::new());
    };
    iter.fold(first, |acc, next| {
        Term::application(csym.clone(), vec![acc, next])
    })
}

fn flatten_map_pat_atoms<'a>(
    term: &'a Term,
    coll_sort: SortId,
    table: &SymbolTable,
    entries: &mut Vec<(&'a Term, &'a Term)>,
    frames: &mut Vec<&'a Term>,
) {
    match term.kind() {
        TermKind::Application { symbol, args } => match table.collection_role(symbol.id()) {
            Some(CollectionRole::MapUnit(s)) if s == coll_sort && args.is_empty() => {}
            Some(CollectionRole::MapElement(s)) if s == coll_sort && args.len() == 2 => {
                entries.push((&args[0], &args[1]));
            }
            Some(CollectionRole::MapConcat(s)) if s == coll_sort && args.len() == 2 => {
                flatten_map_pat_atoms(&args[0], coll_sort, table, entries, frames);
                flatten_map_pat_atoms(&args[1], coll_sort, table, entries, frames);
            }
            _ => frames.push(term),
        },
        TermKind::BuiltinMap { sort, entries: es } if *sort == coll_sort => {
            for (k, v) in es {
                entries.push((k, v));
            }
        }
        _ => frames.push(term),
    }
}

fn flatten_map_subj_atoms(
    term: &Term,
    coll_sort: SortId,
    table: &SymbolTable,
    entries: &mut Vec<(Term, Term)>,
    frames: &mut Vec<Term>,
) {
    match term.kind() {
        TermKind::Application { symbol, args } => match table.collection_role(symbol.id()) {
            Some(CollectionRole::MapUnit(s)) if s == coll_sort && args.is_empty() => {}
            Some(CollectionRole::MapElement(s)) if s == coll_sort && args.len() == 2 => {
                entries.push((args[0].clone(), args[1].clone()));
            }
            Some(CollectionRole::MapConcat(s)) if s == coll_sort && args.len() == 2 => {
                flatten_map_subj_atoms(&args[0], coll_sort, table, entries, frames);
                flatten_map_subj_atoms(&args[1], coll_sort, table, entries, frames);
            }
            _ => frames.push(term.clone()),
        },
        TermKind::BuiltinMap { sort, entries: es } if *sort == coll_sort => {
            entries.extend(es.iter().cloned());
        }
        _ => frames.push(term.clone()),
    }
}

fn rebuild_map_from_atoms(
    coll_sort: SortId,
    entries: &[(Term, Term)],
    skip_entry: Option<usize>,
    frames: &[Term],
    table: &SymbolTable,
) -> Term {
    let rem_entries: Vec<(Term, Term)> = entries
        .iter()
        .enumerate()
        .filter(|(i, _)| Some(*i) != skip_entry)
        .map(|(_, e)| e.clone())
        .collect();
    if frames.is_empty() {
        return Term::builtin_map(coll_sort, rem_entries);
    }
    let syms = table.collection_symbols(coll_sort);
    let concat_sym = syms.and_then(|cs| table.symbol_by_name(cs.concat.as_ref()));
    let elem_sym = syms.and_then(|cs| table.symbol_by_name(cs.element.as_ref()));
    let mut parts: Vec<Term> = Vec::with_capacity(rem_entries.len() + frames.len());
    for (k, v) in rem_entries {
        if let Some(es) = elem_sym {
            parts.push(Term::application(es.clone(), vec![k, v]));
        } else {
            parts.push(Term::builtin_map(coll_sort, vec![(k, v)]));
        }
    }
    parts.extend(frames.iter().cloned());
    let Some(csym) = concat_sym else {
        return parts
            .into_iter()
            .next()
            .unwrap_or_else(|| Term::builtin_map(coll_sort, Vec::new()));
    };
    let mut iter = parts.into_iter();
    let Some(first) = iter.next() else {
        return Term::builtin_map(coll_sort, Vec::new());
    };
    iter.fold(first, |acc, next| {
        Term::application(csym.clone(), vec![acc, next])
    })
}

fn enumerate_k_permutations(
    pool: &[usize],
    k: usize,
    current: &mut Vec<usize>,
    out: &mut Vec<Vec<usize>>,
    cap: usize,
) {
    if out.len() >= cap {
        return;
    }
    if current.len() == k {
        out.push(current.clone());
        return;
    }
    for &item in pool {
        if !current.contains(&item) {
            current.push(item);
            enumerate_k_permutations(pool, k, current, out, cap);
            current.pop();
            if out.len() >= cap {
                return;
            }
        }
    }
}

/// Strictly-symbolic pattern matcher that enumerates all non-deterministic AC collection and
/// list-frame match branches against concrete collections while preserving symbolic guards.
#[must_use]
pub fn match_term_all(
    pattern: &Term,
    subject: &Term,
    symbol_table: &SymbolTable,
) -> Vec<MatchOutcome> {
    match_term_all_inner(pattern, subject, symbol_table, None, true).0
}

/// Strictly-symbolic multi-branch pattern matcher that enforces `polls`'s memory budget on
/// collection-slicing allocations.
///
/// # Errors
/// Returns [`StopReason::MemoryLimit`] if slicing a builtin collection exceeds the configured
/// memory budget or host allocation fails.
pub fn match_term_all_tracked(
    pattern: &Term,
    subject: &Term,
    symbol_table: &SymbolTable,
    polls: &mut PollTracker,
) -> Result<Vec<MatchOutcome>, StopReason> {
    match_term_outcomes_tracked(pattern, subject, symbol_table, polls, true)
}

/// Returns every candidate outcome of the non-splitting matcher used by [`match_term`].
///
/// Collection positions that [`match_term_all_tracked`] would split into extra branches are
/// covered by a deferred whole-collection equality instead, so the union of the returned guards
/// covers every match of `pattern` against `subject`.
///
/// # Errors
/// Returns [`StopReason::MemoryLimit`] if slicing a builtin collection exceeds the configured
/// memory budget or host allocation fails.
pub fn match_term_candidates_tracked(
    pattern: &Term,
    subject: &Term,
    symbol_table: &SymbolTable,
    polls: &mut PollTracker,
) -> Result<Vec<MatchOutcome>, StopReason> {
    match_term_outcomes_tracked(pattern, subject, symbol_table, polls, false)
}

fn match_term_outcomes_tracked(
    pattern: &Term,
    subject: &Term,
    symbol_table: &SymbolTable,
    polls: &mut PollTracker,
    allow_branching: bool,
) -> Result<Vec<MatchOutcome>, StopReason> {
    let remaining = polls.remaining_memory_bytes();
    let (outcomes, alloc_bytes, memory_exceeded) =
        match_term_all_inner(pattern, subject, symbol_table, remaining, allow_branching);
    if memory_exceeded {
        let _ = polls.charge_memory(alloc_bytes.max(1), "rewrite pattern match collection slice");
        if polls.stop_reason() != Some(StopReason::MemoryLimit) {
            polls.record_stop_with_detail(
                StopReason::MemoryLimit,
                format!(
                    "rewrite pattern match collection slice failed to allocate {alloc_bytes} bytes"
                ),
            );
        }
        return Err(StopReason::MemoryLimit);
    }
    if alloc_bytes > 0 {
        polls.charge_memory(alloc_bytes, "rewrite pattern match collection slice")?;
    }
    Ok(outcomes)
}

fn match_term_all_inner(
    pattern: &Term,
    subject: &Term,
    symbol_table: &SymbolTable,
    max_remaining_bytes: Option<u64>,
    allow_branching: bool,
) -> (Vec<MatchOutcome>, u64, bool) {
    if pattern.is_ground() && pattern.ptr_eq(subject) {
        return (
            vec![MatchOutcome::Matched {
                substitution: Substitution::new(),
                side_condition: Predicate::truth(),
            }],
            0,
            false,
        );
    }

    let check_overloaded = pattern.contains_overloaded() || subject.contains_overloaded();
    if root_heads_disjoint(pattern, subject, symbol_table, check_overloaded) {
        return (Vec::new(), 0, false);
    }

    let mut initial = if allow_branching {
        MatchState::new_branching(check_overloaded, symbol_table, max_remaining_bytes)
    } else {
        MatchState::new(check_overloaded, symbol_table, max_remaining_bytes)
    };
    if !initial.step(pattern, SubjRef::Borrowed(subject), true) {
        return (Vec::new(), initial.alloc_bytes, initial.memory_exceeded);
    }

    let mut total_alloc = initial.alloc_bytes;
    let mut queue = Vec::new();
    queue.push(initial);
    let mut outcomes = Vec::new();

    while let Some(mut state) = queue.pop() {
        let prev_alloc = state.alloc_bytes;
        let mut ok = true;
        while let Some((pat, subj, is_root)) = state.work.pop() {
            if pat.is_ground() && pat.ptr_eq(subj.as_term()) {
                continue;
            }
            if !state.step(pat, subj, is_root) {
                ok = false;
                break;
            }
            if !state.pending_branches.is_empty() {
                queue.append(&mut state.pending_branches);
            }
        }
        total_alloc = total_alloc.saturating_add(state.alloc_bytes.saturating_sub(prev_alloc));
        if state.memory_exceeded {
            return (Vec::new(), total_alloc, true);
        }
        if !state.pending_branches.is_empty() {
            queue.append(&mut state.pending_branches);
        }
        if ok {
            outcomes.push(finish_state(state, subject));
        }
    }

    (outcomes, total_alloc, false)
}

fn term_addr(term: &Term) -> usize {
    std::ptr::from_ref(term.kind()).addr()
}

enum SubstTermFrame<'a> {
    Application {
        original: &'a Term,
        symbol: &'a Symbol,
        args: &'a [Term],
        next_idx: usize,
        built: Vec<Term>,
        changed: bool,
    },
    BuiltinList {
        original: &'a Term,
        sort: SortId,
        items: &'a [Term],
        next_idx: usize,
        built: Vec<Term>,
        changed: bool,
    },
    BuiltinSet {
        original: &'a Term,
        sort: SortId,
        elements: Vec<&'a Term>,
        next_idx: usize,
        built: Vec<Term>,
        changed: bool,
    },
    BuiltinMap {
        original: &'a Term,
        sort: SortId,
        entries: Vec<&'a (Term, Term)>,
        next_idx: usize,
        pending_key: Option<Term>,
        built: Vec<(Term, Term)>,
        changed: bool,
    },
    Injection {
        original: &'a Term,
        from: SortId,
        to: SortId,
    },
}

enum DescendTerm<'a> {
    Leaf(Term),
    Push(SubstTermFrame<'a>, &'a Term),
}

fn descend_subst_term<'a>(node: &'a Term, substitution: &Substitution) -> DescendTerm<'a> {
    match node.kind() {
        TermKind::Variable { id, .. } => DescendTerm::Leaf(
            substitution
                .get(*id)
                .cloned()
                .unwrap_or_else(|| node.clone()),
        ),
        TermKind::Bool(_)
        | TermKind::Int(_)
        | TermKind::String(_)
        | TermKind::Bytes(_)
        | TermKind::DomainValue { .. }
        | TermKind::Bottom { .. } => DescendTerm::Leaf(node.clone()),
        TermKind::Application { symbol, args } => {
            if args.is_empty() {
                return DescendTerm::Leaf(node.clone());
            }
            DescendTerm::Push(
                SubstTermFrame::Application {
                    original: node,
                    symbol,
                    args,
                    next_idx: 1,
                    built: Vec::with_capacity(args.len()),
                    changed: false,
                },
                &args[0],
            )
        }
        TermKind::BuiltinList { sort, items } => {
            if items.is_empty() {
                return DescendTerm::Leaf(node.clone());
            }
            DescendTerm::Push(
                SubstTermFrame::BuiltinList {
                    original: node,
                    sort: *sort,
                    items,
                    next_idx: 1,
                    built: Vec::with_capacity(items.len()),
                    changed: false,
                },
                &items[0],
            )
        }
        TermKind::BuiltinSet { sort, elements } => {
            if elements.is_empty() {
                return DescendTerm::Leaf(node.clone());
            }
            let refs: Vec<&'a Term> = elements.iter().collect();
            let first = refs[0];
            DescendTerm::Push(
                SubstTermFrame::BuiltinSet {
                    original: node,
                    sort: *sort,
                    elements: refs,
                    next_idx: 1,
                    built: Vec::with_capacity(elements.len()),
                    changed: false,
                },
                first,
            )
        }
        TermKind::BuiltinMap { sort, entries } => {
            if entries.is_empty() {
                return DescendTerm::Leaf(node.clone());
            }
            let refs: Vec<&'a (Term, Term)> = entries.iter().collect();
            let first = &refs[0].0;
            DescendTerm::Push(
                SubstTermFrame::BuiltinMap {
                    original: node,
                    sort: *sort,
                    entries: refs,
                    next_idx: 0,
                    pending_key: None,
                    built: Vec::with_capacity(entries.len()),
                    changed: false,
                },
                first,
            )
        }
        TermKind::Injection { from, to, child } => DescendTerm::Push(
            SubstTermFrame::Injection {
                original: node,
                from: *from,
                to: *to,
            },
            child,
        ),
        TermKind::As { pattern, .. } => descend_subst_term(pattern, substitution),
    }
}

/// Applies `substitution` to `term` iteratively with `O(1)` ground-subterm skips and `Arc::ptr_eq`
/// subtree sharing.
#[must_use]
pub fn apply_substitution(
    term: &Term,
    substitution: &Substitution,
    _symbol_table: &SymbolTable,
) -> Term {
    if substitution.is_empty() || term.is_ground() {
        return term.clone();
    }

    let mut stack: Vec<SubstTermFrame<'_>> = Vec::new();
    let mut memo: Option<FxHashMap<usize, Term>> = None;
    let mut visited_count = 0_usize;
    let mut current = term;

    loop {
        let resolved: Term = 'descend: loop {
            if current.is_ground() {
                break 'descend current.clone();
            }
            if let Some(cache) = &memo
                && let Some(hit) = cache.get(&term_addr(current))
            {
                break 'descend hit.clone();
            }
            visited_count += 1;
            match descend_subst_term(current, substitution) {
                DescendTerm::Leaf(leaf) => break 'descend leaf,
                DescendTerm::Push(frame, next_child) => {
                    stack.push(frame);
                    current = next_child;
                }
            }
        };

        let mut finished = resolved;
        loop {
            let Some(frame) = stack.last_mut() else {
                return finished;
            };
            match advance_subst_frame(frame, finished) {
                FrameStep::NextChild(next_child) => {
                    current = next_child;
                    break;
                }
                FrameStep::Complete(orig_addr, rebuilt) => {
                    stack.pop();
                    if visited_count > MEMO_THRESHOLD {
                        memo.get_or_insert_with(FxHashMap::default)
                            .insert(orig_addr, rebuilt.clone());
                    }
                    finished = rebuilt;
                }
            }
        }
    }
}

enum FrameStep<'a> {
    NextChild(&'a Term),
    Complete(usize, Term),
}

fn step_slice_frame<'a>(
    source: &'a [Term],
    next_idx: &mut usize,
    built: &mut Vec<Term>,
    changed: &mut bool,
    child_result: Term,
) -> Option<&'a Term> {
    *changed |= !child_result.ptr_eq(&source[*next_idx - 1]);
    built.push(child_result);
    if *next_idx < source.len() {
        let next = &source[*next_idx];
        *next_idx += 1;
        Some(next)
    } else {
        None
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "advances every iterative TermKind substitution frame without recursion"
)]
fn advance_subst_frame<'a>(frame: &mut SubstTermFrame<'a>, child_result: Term) -> FrameStep<'a> {
    match frame {
        SubstTermFrame::Application {
            original,
            symbol,
            args,
            next_idx,
            built,
            changed,
        } => {
            if let Some(next) = step_slice_frame(args, next_idx, built, changed, child_result) {
                return FrameStep::NextChild(next);
            }
            let rebuilt = if *changed {
                Term::application((*symbol).clone(), std::mem::take(built))
            } else {
                (*original).clone()
            };
            FrameStep::Complete(term_addr(original), rebuilt)
        }
        SubstTermFrame::BuiltinList {
            original,
            sort,
            items,
            next_idx,
            built,
            changed,
        } => {
            if let Some(next) = step_slice_frame(items, next_idx, built, changed, child_result) {
                return FrameStep::NextChild(next);
            }
            let rebuilt = if *changed {
                Term::builtin_list(*sort, std::mem::take(built))
            } else {
                (*original).clone()
            };
            FrameStep::Complete(term_addr(original), rebuilt)
        }
        SubstTermFrame::BuiltinSet {
            original,
            sort,
            elements,
            next_idx,
            built,
            changed,
        } => {
            *changed |= !child_result.ptr_eq(elements[*next_idx - 1]);
            built.push(child_result);
            if *next_idx < elements.len() {
                let next = elements[*next_idx];
                *next_idx += 1;
                return FrameStep::NextChild(next);
            }
            let rebuilt = if *changed {
                Term::builtin_set(*sort, std::mem::take(built))
            } else {
                (*original).clone()
            };
            FrameStep::Complete(term_addr(original), rebuilt)
        }
        SubstTermFrame::BuiltinMap {
            original,
            sort,
            entries,
            next_idx,
            pending_key,
            built,
            changed,
        } => {
            if let Some(key) = pending_key.take() {
                let (orig_k, orig_v) = entries[*next_idx];
                *changed |= !key.ptr_eq(orig_k) || !child_result.ptr_eq(orig_v);
                built.push((key, child_result));
                *next_idx += 1;
                if *next_idx < entries.len() {
                    FrameStep::NextChild(&entries[*next_idx].0)
                } else {
                    let rebuilt = if *changed {
                        Term::builtin_map(*sort, std::mem::take(built))
                    } else {
                        (*original).clone()
                    };
                    FrameStep::Complete(term_addr(original), rebuilt)
                }
            } else {
                *pending_key = Some(child_result);
                FrameStep::NextChild(&entries[*next_idx].1)
            }
        }
        SubstTermFrame::Injection { original, from, to } => {
            let orig_child_same = matches!(
                original.kind(),
                TermKind::Injection { child, .. } if child_result.ptr_eq(child)
            );
            let rebuilt = if orig_child_same {
                (*original).clone()
            } else {
                Term::injection(*from, *to, child_result)
            };
            FrameStep::Complete(term_addr(original), rebuilt)
        }
    }
}

enum SubstPredFrame<'a> {
    Not {
        original: &'a Predicate,
    },
    And {
        original: &'a Predicate,
        items: &'a [Predicate],
        next_idx: usize,
        built: Vec<Predicate>,
        changed: bool,
    },
    Or {
        original: &'a Predicate,
        items: &'a [Predicate],
        next_idx: usize,
        built: Vec<Predicate>,
        changed: bool,
    },
    Implies {
        original: &'a Predicate,
        right: &'a Predicate,
        left_result: Option<Predicate>,
    },
    Exists {
        original: &'a Predicate,
        var_id: u32,
        sort: SortId,
        saved_subst: Option<Substitution>,
    },
}

enum DescendPred<'a> {
    Leaf(Predicate),
    Push(SubstPredFrame<'a>, &'a Predicate),
}

#[expect(
    clippy::too_many_lines,
    reason = "predicate substitution descent covers every PredicateKind variant iteratively"
)]
fn descend_subst_pred<'a>(
    node: &'a Predicate,
    active_subst: &mut Substitution,
    symbol_table: &SymbolTable,
) -> DescendPred<'a> {
    match node.kind() {
        PredicateKind::True | PredicateKind::False => DescendPred::Leaf(node.clone()),
        PredicateKind::Equals(left, right) => {
            let nl = apply_substitution(left, active_subst, symbol_table);
            let nr = apply_substitution(right, active_subst, symbol_table);
            if nl.ptr_eq(left) && nr.ptr_eq(right) {
                DescendPred::Leaf(node.clone())
            } else {
                DescendPred::Leaf(Predicate::equals(nl, nr))
            }
        }
        PredicateKind::Ceil(term) => {
            let nt = apply_substitution(term, active_subst, symbol_table);
            if nt.ptr_eq(term) {
                DescendPred::Leaf(node.clone())
            } else {
                DescendPred::Leaf(Predicate::ceil(nt))
            }
        }
        PredicateKind::In(elem, container) => {
            let ne = apply_substitution(elem, active_subst, symbol_table);
            let nc = apply_substitution(container, active_subst, symbol_table);
            if ne.ptr_eq(elem) && nc.ptr_eq(container) {
                DescendPred::Leaf(node.clone())
            } else {
                DescendPred::Leaf(Predicate::membership(ne, nc))
            }
        }
        PredicateKind::Not(inner) => {
            DescendPred::Push(SubstPredFrame::Not { original: node }, inner)
        }
        PredicateKind::NotTerm(term) => {
            let nt = apply_substitution(term, active_subst, symbol_table);
            if nt.ptr_eq(term) {
                DescendPred::Leaf(node.clone())
            } else {
                DescendPred::Leaf(Predicate::not_term(nt))
            }
        }
        PredicateKind::NotExistsTerm(payload) => {
            let mut scoped = active_subst.clone();
            for &(v, _) in payload.vars.as_ref() {
                scoped = scoped.without_var(v);
            }
            let nt = apply_substitution(&payload.term, &scoped, symbol_table);
            if nt.ptr_eq(&payload.term) {
                DescendPred::Leaf(node.clone())
            } else {
                DescendPred::Leaf(Predicate::not_exists_term(payload.vars.clone(), nt))
            }
        }
        PredicateKind::Meet(payload) => {
            let mut scoped = active_subst.clone();
            for &(v, _) in payload.lhs_vars.as_ref() {
                scoped = scoped.without_var(v);
            }
            let nl = apply_substitution(&payload.lhs, &scoped, symbol_table);
            let ns = apply_substitution(&payload.subject, active_subst, symbol_table);
            if nl.ptr_eq(&payload.lhs) && ns.ptr_eq(&payload.subject) {
                DescendPred::Leaf(node.clone())
            } else {
                DescendPred::Leaf(Predicate::meet(payload.lhs_vars.clone(), nl, ns))
            }
        }
        PredicateKind::And(items) => {
            if items.is_empty() {
                return DescendPred::Leaf(node.clone());
            }
            DescendPred::Push(
                SubstPredFrame::And {
                    original: node,
                    items,
                    next_idx: 1,
                    built: Vec::with_capacity(items.len()),
                    changed: false,
                },
                &items[0],
            )
        }
        PredicateKind::Or(items) => {
            if items.is_empty() {
                return DescendPred::Leaf(node.clone());
            }
            DescendPred::Push(
                SubstPredFrame::Or {
                    original: node,
                    items,
                    next_idx: 1,
                    built: Vec::with_capacity(items.len()),
                    changed: false,
                },
                &items[0],
            )
        }
        PredicateKind::Implies(left, right) => DescendPred::Push(
            SubstPredFrame::Implies {
                original: node,
                right,
                left_result: None,
            },
            left,
        ),
        PredicateKind::Exists { var_id, sort, body } => {
            let saved_subst = if active_subst.get(*var_id).is_some() {
                let narrowed = active_subst.without_var(*var_id);
                Some(std::mem::replace(active_subst, narrowed))
            } else {
                None
            };
            DescendPred::Push(
                SubstPredFrame::Exists {
                    original: node,
                    var_id: *var_id,
                    sort: *sort,
                    saved_subst,
                },
                body,
            )
        }
    }
}

/// Applies `substitution` to `predicate` iteratively while respecting `\exists` variable shadowing.
#[must_use]
pub fn apply_substitution_predicate(
    predicate: &Predicate,
    substitution: &Substitution,
    symbol_table: &SymbolTable,
) -> Predicate {
    if substitution.is_empty() || predicate.is_true() || predicate.is_false() {
        return predicate.clone();
    }

    let mut stack: Vec<SubstPredFrame<'_>> = Vec::new();
    let mut active_subst = substitution.clone();
    let mut current = predicate;

    loop {
        let resolved: Predicate = 'descend: loop {
            if active_subst.is_empty() {
                break 'descend current.clone();
            }
            match descend_subst_pred(current, &mut active_subst, symbol_table) {
                DescendPred::Leaf(leaf) => break 'descend leaf,
                DescendPred::Push(frame, next_child) => {
                    stack.push(frame);
                    current = next_child;
                }
            }
        };

        let mut finished = resolved;
        loop {
            let Some(frame) = stack.last_mut() else {
                return finished;
            };
            match advance_pred_frame(frame, finished, &mut active_subst) {
                PredFrameStep::Next(next) => {
                    current = next;
                    break;
                }
                PredFrameStep::Done(rebuilt) => {
                    stack.pop();
                    finished = rebuilt;
                }
            }
        }
    }
}

enum PredFrameStep<'a> {
    Next(&'a Predicate),
    Done(Predicate),
}

fn advance_pred_frame<'a>(
    frame: &mut SubstPredFrame<'a>,
    child_result: Predicate,
    active_subst: &mut Substitution,
) -> PredFrameStep<'a> {
    match frame {
        SubstPredFrame::Not { original } => {
            let same = matches!(
                original.kind(),
                PredicateKind::Not(inner) if child_result.ptr_eq(inner)
            );
            PredFrameStep::Done(if same {
                (*original).clone()
            } else {
                Predicate::not(child_result)
            })
        }
        SubstPredFrame::And {
            original,
            items,
            next_idx,
            built,
            changed,
        } => {
            let slice: &'a [Predicate] = items;
            *changed |= !child_result.ptr_eq(&slice[*next_idx - 1]);
            built.push(child_result);
            if *next_idx < slice.len() {
                let next = &slice[*next_idx];
                *next_idx += 1;
                PredFrameStep::Next(next)
            } else {
                let rebuilt = if *changed {
                    Predicate::and(std::mem::take(built))
                } else {
                    (*original).clone()
                };
                PredFrameStep::Done(rebuilt)
            }
        }
        SubstPredFrame::Or {
            original,
            items,
            next_idx,
            built,
            changed,
        } => {
            let slice: &'a [Predicate] = items;
            *changed |= !child_result.ptr_eq(&slice[*next_idx - 1]);
            built.push(child_result);
            if *next_idx < slice.len() {
                let next = &slice[*next_idx];
                *next_idx += 1;
                PredFrameStep::Next(next)
            } else {
                let rebuilt = if *changed {
                    Predicate::or(std::mem::take(built))
                } else {
                    (*original).clone()
                };
                PredFrameStep::Done(rebuilt)
            }
        }
        SubstPredFrame::Implies {
            original,
            right,
            left_result,
        } => {
            let right_ref: &'a Predicate = right;
            if let Some(left_done) = left_result.take() {
                let same = matches!(
                    original.kind(),
                    PredicateKind::Implies(orig_l, orig_r)
                        if left_done.ptr_eq(orig_l) && child_result.ptr_eq(orig_r)
                );
                PredFrameStep::Done(if same {
                    (*original).clone()
                } else {
                    Predicate::implies(left_done, child_result)
                })
            } else {
                *left_result = Some(child_result);
                PredFrameStep::Next(right_ref)
            }
        }
        SubstPredFrame::Exists {
            original,
            var_id,
            sort,
            saved_subst,
        } => {
            if let Some(prev) = saved_subst.take() {
                *active_subst = prev;
            }
            let same = matches!(
                original.kind(),
                PredicateKind::Exists { body, .. } if child_result.ptr_eq(body)
            );
            PredFrameStep::Done(if same {
                (*original).clone()
            } else {
                Predicate::exists(*var_id, *sort, child_result)
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        MatchOutcome, Substitution, apply_substitution, apply_substitution_predicate, match_term,
        match_term_all,
    };
    use crate::native::predicate::Predicate;
    use crate::native::symbol::{DefinitionEpoch, SymbolFlags, SymbolTable};
    use crate::native::term::{Term, TermKind};

    #[test]
    fn ground_and_symbolic_variable_matching_handles_nonlinear_variables() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(1));
        let sort_int = table.intern_sort("SortInt").id();
        let pair = table.intern_symbol(
            "pair",
            &[sort_int, sort_int],
            sort_int,
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let partial = table.intern_symbol(
            "divInt",
            &[sort_int, sort_int],
            sort_int,
            SymbolFlags::FUNCTION,
            None,
        );

        let one = Term::int_literal(sort_int, 1_i64);
        let two = Term::int_literal(sort_int, 2_i64);
        let x = Term::element_variable(0, sort_int);
        let y = Term::element_variable(1, sort_int);

        let ground_pair = Term::application(pair.clone(), [one.clone(), two.clone()]);
        assert_eq!(
            match_term(&ground_pair, &ground_pair, &table),
            MatchOutcome::Matched {
                substitution: Substitution::new(),
                side_condition: Predicate::truth(),
            }
        );

        let nonlinear_pat = Term::application(pair.clone(), [x.clone(), x.clone()]);
        let same_args = Term::application(pair.clone(), [one.clone(), one.clone()]);
        let diff_args = Term::application(pair.clone(), [one.clone(), two.clone()]);

        match match_term(&nonlinear_pat, &same_args, &table) {
            MatchOutcome::Matched {
                substitution,
                side_condition,
            } => {
                assert_eq!(substitution.get(0), Some(&one));
                assert!(side_condition.is_true());
            }
            other => panic!("expected Matched for pair(1, 1), got {other:?}"),
        }
        assert_eq!(
            match_term(&nonlinear_pat, &diff_args, &table),
            MatchOutcome::NoMatch
        );

        let sym_pair = Term::application(pair, [y.clone(), one.clone()]);
        match match_term(&nonlinear_pat, &sym_pair, &table) {
            MatchOutcome::SymbolicBranch {
                substitution,
                guard,
            } => {
                assert_eq!(substitution.get(0), Some(&y));
                assert_eq!(guard, Predicate::equals(y, one.clone()));
            }
            other => panic!("expected SymbolicBranch for pair(Y, 1), got {other:?}"),
        }

        let partial_call = Term::application(partial, [one, two]);
        assert!(!partial_call.is_ceil_free());
        match match_term(&x, &partial_call, &table) {
            MatchOutcome::Matched {
                substitution,
                side_condition,
            } => {
                assert_eq!(substitution.get(0), Some(&partial_call));
                assert_eq!(side_condition, Predicate::ceil(partial_call));
            }
            other => panic!("expected Matched with ceil side condition, got {other:?}"),
        }
    }

    #[test]
    fn deferred_guard_is_instantiated_with_the_final_substitution() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(4));
        let sort_int = table.intern_sort("SortInt").id();
        let f = table.intern_symbol(
            "f",
            &[sort_int, sort_int],
            sort_int,
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let c = table.intern_symbol("c", &[sort_int], sort_int, SymbolFlags::CONSTRUCTOR, None);

        let x = Term::element_variable(0, sort_int);
        let y = Term::element_variable(1, sort_int);
        let one = Term::int_literal(sort_int, 1_i64);
        let pattern = Term::application(
            f.clone(),
            [Term::application(c.clone(), [x.clone()]), x],
        );
        let subject = Term::application(f, [y.clone(), one.clone()]);
        let expected_guard = Predicate::equals(y, Term::application(c, [one.clone()]));

        let all = match_term_all(&pattern, &subject, &table);
        assert_eq!(all.len(), 1, "unexpected branch count: {all:?}");
        let single = match_term(&pattern, &subject, &table);
        for outcome in std::iter::once(single).chain(all) {
            match outcome {
                MatchOutcome::SymbolicBranch {
                    substitution,
                    guard,
                } => {
                    assert_eq!(substitution.get(0), Some(&one));
                    assert_eq!(guard, expected_guard);
                }
                other => panic!("expected SymbolicBranch for f(Y, 1), got {other:?}"),
            }
        }
    }

    #[test]
    fn apply_substitution_reuses_ground_subtrees_by_ptr_eq_and_respects_exists_shadowing() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(2));
        let sort_int = table.intern_sort("SortInt").id();
        let pair = table.intern_symbol(
            "pair",
            &[sort_int, sort_int],
            sort_int,
            SymbolFlags::CONSTRUCTOR,
            None,
        );

        let ground_subtree = Term::application(
            pair.clone(),
            [
                Term::int_literal(sort_int, 10_i64),
                Term::int_literal(sort_int, 20_i64),
            ],
        );
        let x = Term::element_variable(0, sort_int);
        let y = Term::element_variable(1, sort_int);
        let template = Term::application(pair, [ground_subtree.clone(), x.clone()]);

        let mut subst = Substitution::new();
        subst.insert(0, Term::int_literal(sort_int, 99_i64));
        subst.insert(1, Term::int_literal(sort_int, 77_i64));

        let ground_out = apply_substitution(&ground_subtree, &subst, &table);
        assert!(ground_out.ptr_eq(&ground_subtree));

        let instantiated = apply_substitution(&template, &subst, &table);
        match instantiated.kind() {
            TermKind::Application { args, .. } => {
                assert!(args[0].ptr_eq(&ground_subtree));
                assert_eq!(args[1], Term::int_literal(sort_int, 99_i64));
            }
            other => panic!("expected Application, got {other:?}"),
        }

        let pred = Predicate::exists(0, sort_int, Predicate::equals(x.clone(), y));
        let subst_pred = apply_substitution_predicate(&pred, &subst, &table);
        assert_eq!(
            subst_pred,
            Predicate::exists(
                0,
                sort_int,
                Predicate::equals(x, Term::int_literal(sort_int, 77_i64)),
            )
        );
    }

    #[test]
    fn overloaded_flag_skip_and_overloaded_coercion_matching() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(3));
        let sort_int = table.intern_sort("SortInt").id();
        let sort_kitem = table.intern_sort("SortKItem").id();

        let plain =
            table.intern_symbol("op", &[sort_int], sort_int, SymbolFlags::CONSTRUCTOR, None);
        let other = table.intern_symbol(
            "other",
            &[sort_int],
            sort_int,
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let ov_sub = table.intern_symbol(
            "ovAdd",
            &[sort_int],
            sort_int,
            SymbolFlags::CONSTRUCTOR | SymbolFlags::OVERLOADED,
            None,
        );
        let ov_super = table.intern_symbol(
            "ovAddSuper",
            &[sort_kitem],
            sort_kitem,
            SymbolFlags::CONSTRUCTOR | SymbolFlags::OVERLOADED,
            None,
        );

        let one = Term::int_literal(sort_int, 1_i64);
        let t_plain = Term::application(plain, [one.clone()]);
        let t_other = Term::application(other, [one.clone()]);
        assert!(!t_plain.contains_overloaded());
        assert!(!t_other.contains_overloaded());
        assert_eq!(
            match_term(&t_plain, &t_other, &table),
            MatchOutcome::NoMatch
        );

        let t_ov = Term::application(ov_sub, [one.clone()]);
        let t_ov_inj = Term::injection(sort_int, sort_kitem, t_ov.clone());
        let t_ov_super =
            Term::application(ov_super, [Term::injection(sort_int, sort_kitem, one)]);
        assert!(t_ov.contains_overloaded());
        assert!(t_ov_inj.contains_overloaded());
        assert!(match_term(&t_ov, &t_ov, &table).is_matched());
        assert_eq!(
            match_term(&t_ov_inj, &t_ov_super, &table),
            MatchOutcome::NoMatch
        );
    }
}
