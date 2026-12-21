//! Incremental critical-pair confluence checking scoped strictly to edited head symbols.

use std::ops::ControlFlow;
use std::sync::Arc;

use rustc_hash::{FxHashMap, FxHashSet};

use crate::native::index::{CompiledRule, RuleId};
use crate::native::matcher::{
    Substitution, apply_substitution, apply_substitution_predicate, conjoin_predicates,
};
use crate::native::predicate::{PatternState, Predicate};
use crate::native::rewrite::NativeTheory;
use crate::native::simplify::{KnowledgeVerdict, LazyKnowledge, Simplifier};
use crate::native::symbol::{SortId, Symbol, SymbolFlags, SymbolId, SymbolTable};
use crate::native::term::{Term, TermKind};
use crate::request::{
    CoverageConfig, ExecutionBudget, ReadingPolicy, StopReason, SymbolicError, TheoryKind,
};

/// Single overlapping pair of equational rules and the simplified results of both branches.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CriticalPair {
    /// First overlapping rule identifier.
    pub rule_a: RuleId,
    /// Second overlapping rule identifier.
    pub rule_b: RuleId,
    /// Head symbol of the overlapping rule bucket.
    pub head_symbol: SymbolId,
    /// Most general unifying overlap term instantiated from the two left-hand sides.
    pub overlap_term: Term,
    /// Normal form produced by applying `rule_a` and simplifying.
    pub left_result: Term,
    /// Normal form produced by applying `rule_b` and simplifying.
    pub right_result: Term,
    /// Whether `left_result` and `right_result` joined to identical normal forms.
    pub joinable: bool,
}

/// Summary produced by incremental critical-pair confluence checking.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConfluenceReport {
    /// Distinct head symbols checked during this pass in deterministic order.
    pub checked_symbols: Vec<SymbolId>,
    /// Non-joinable critical pairs discovered across [`Self::checked_symbols`].
    pub non_joinable_pairs: Vec<CriticalPair>,
    /// `true` when every discovered critical pair joined (`non_joinable_pairs.is_empty()`).
    pub is_confluent: bool,
}

/// Checks critical-pair confluence for a single head `symbol` within `theory`.
///
/// Only regular-priority (non-`[owise]`) equational rules indexed directly under `symbol` are
/// examined.
///
/// # Errors
/// Returns [`SymbolicError`] if simplification exceeds `budget` or encounters an engine error.
pub fn check_symbol_confluence(
    theory: &NativeTheory,
    symbol: SymbolId,
    budget: ExecutionBudget,
) -> Result<ConfluenceReport, SymbolicError> {
    check_incremental_confluence(theory, &[symbol], budget)
}

/// Incrementally checks critical-pair confluence ONLY for the distinct symbols listed in
/// `edited_symbols`, leaving untouched symbol buckets unexamined.
///
/// # Errors
/// Returns [`SymbolicError`] if simplification exceeds `budget` or encounters an engine error.
pub fn check_incremental_confluence(
    theory: &NativeTheory,
    edited_symbols: &[SymbolId],
    budget: ExecutionBudget,
) -> Result<ConfluenceReport, SymbolicError> {
    let mut seen = FxHashSet::default();
    let mut checked_symbols = Vec::with_capacity(edited_symbols.len());
    for &symbol in edited_symbols {
        if seen.insert(symbol) {
            checked_symbols.push(symbol);
        }
    }

    let mut checker = ConfluenceChecker {
        theory,
        simplifier: theory.simplifier(),
        budget,
        remaining_polls: budget.max_polls,
        non_joinable_pairs: Vec::new(),
    };

    for &symbol in &checked_symbols {
        checker.check_symbol(symbol)?;
    }

    let is_confluent = checker.non_joinable_pairs.is_empty();
    Ok(ConfluenceReport {
        checked_symbols,
        non_joinable_pairs: checker.non_joinable_pairs,
        is_confluent,
    })
}

struct ConfluenceChecker<'a> {
    theory: &'a NativeTheory,
    simplifier: Simplifier<'a>,
    budget: ExecutionBudget,
    remaining_polls: Option<u64>,
    non_joinable_pairs: Vec<CriticalPair>,
}

impl ConfluenceChecker<'_> {
    fn check_symbol(&mut self, symbol: SymbolId) -> Result<(), SymbolicError> {
        let is_commutative = self
            .theory
            .symbol_table
            .symbol(symbol)
            .is_some_and(|sym| sym.flags().contains(SymbolFlags::COMMUTATIVE));

        for theory_kind in [TheoryKind::Function, TheoryKind::Simplification] {
            let Some(bucket) = self.theory.equation_index.bucket(theory_kind, Some(symbol)) else {
                continue;
            };
            for group in bucket.priority_groups() {
                if group.priority.is_otherwise() {
                    continue;
                }
                let rule_ids = group.rules.as_ref();
                for (idx_a, &rule_a_id) in rule_ids.iter().enumerate() {
                    let Some(rule_a) = self.theory.rule(rule_a_id) else {
                        continue;
                    };
                    if rule_a.is_otherwise {
                        continue;
                    }
                    for &rule_b_id in &rule_ids[idx_a + 1..] {
                        let Some(rule_b) = self.theory.rule(rule_b_id) else {
                            continue;
                        };
                        if rule_b.is_otherwise {
                            continue;
                        }
                        if let Some(pair) =
                            self.check_rule_pair(symbol, is_commutative, rule_a, rule_b)?
                        {
                            self.non_joinable_pairs.push(pair);
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn check_rule_pair(
        &mut self,
        symbol: SymbolId,
        is_commutative: bool,
        rule_a: &CompiledRule,
        rule_b: &CompiledRule,
    ) -> Result<Option<CriticalPair>, SymbolicError> {
        let freshened_b = freshen_rule(rule_a, rule_b, &self.theory.symbol_table);

        if let Some(subst) = unify_terms(&rule_a.lhs, &freshened_b.lhs, &self.theory.symbol_table)
            && let Some(pair) = self.test_overlap(symbol, rule_a, &freshened_b, &subst)?
            && !pair.joinable
        {
            return Ok(Some(pair));
        }

        if is_commutative
            && let Some(swapped_lhs) = swap_binary_application(&freshened_b.lhs)
            && let Some(subst) = unify_terms(&rule_a.lhs, &swapped_lhs, &self.theory.symbol_table)
            && let Some(pair) = self.test_overlap(symbol, rule_a, &freshened_b, &subst)?
            && !pair.joinable
        {
            return Ok(Some(pair));
        }

        Ok(None)
    }

    fn test_overlap(
        &mut self,
        symbol: SymbolId,
        rule_a: &CompiledRule,
        rule_b: &CompiledRule,
        subst: &Substitution,
    ) -> Result<Option<CriticalPair>, SymbolicError> {
        let table = &self.theory.symbol_table;
        let req_a = apply_substitution_predicate(&rule_a.requires, subst, table);
        let req_b = apply_substitution_predicate(&rule_b.requires, subst, table);
        let combined_req = conjoin_predicates(vec![req_a.clone(), req_b.clone()]);
        if combined_req.is_false() {
            return Ok(None);
        }
        if !req_a.is_true() && !req_b.is_true() {
            let mut knowledge_a = LazyKnowledge::new(req_a.clone());
            if knowledge_a.check_predicate(&req_b) == KnowledgeVerdict::Refuted {
                return Ok(None);
            }
            let mut knowledge_b = LazyKnowledge::new(req_b);
            if knowledge_b.check_predicate(&req_a) == KnowledgeVerdict::Refuted {
                return Ok(None);
            }
        }

        let overlap_term = apply_substitution(&rule_a.lhs, subst, table);
        let raw_left = apply_substitution(&rule_a.rhs, subst, table);
        let raw_right = apply_substitution(&rule_b.rhs, subst, table);

        let left_result = self.simplify_branch(raw_left, &combined_req)?;
        let right_result = self.simplify_branch(raw_right, &combined_req)?;
        let joinable = left_result.ptr_eq(&right_result) || left_result == right_result;

        Ok(Some(CriticalPair {
            rule_a: rule_a.id,
            rule_b: rule_b.id,
            head_symbol: symbol,
            overlap_term,
            left_result,
            right_result,
            joinable,
        }))
    }

    fn simplify_branch(
        &mut self,
        term: Term,
        path_condition: &Predicate,
    ) -> Result<Term, SymbolicError> {
        let step_budget = ExecutionBudget {
            max_steps: self.budget.max_steps,
            max_polls: self.remaining_polls,
            max_memory_bytes: self.budget.max_memory_bytes,
            wall_deadline: self.budget.wall_deadline,
        };
        let state = PatternState::from_term(term).with_predicate(path_condition.clone());
        let outcome = self.simplifier.simplify_state(
            &state,
            ReadingPolicy::strict(),
            step_budget,
            CoverageConfig::default(),
        )?;
        if let Some(remaining) = self.remaining_polls.as_mut() {
            *remaining = remaining.saturating_sub(outcome.polls);
        }
        match outcome.stop_reason {
            StopReason::Finished | StopReason::OpenReading => Ok(outcome.state.term),
            StopReason::PollLimit
            | StopReason::StepLimit
            | StopReason::DeadlineExceeded
            | StopReason::HostRefused
            | StopReason::MemoryLimit
            | StopReason::Incomplete => {
                Err(SymbolicError::Engine(format!(
                    "incremental confluence check exceeded budget: {:?}",
                    outcome.stop_reason
                )))
            }
        }
    }
}

fn swap_binary_application(term: &Term) -> Option<Term> {
    if let TermKind::Application { symbol, args } = term.kind()
        && args.len() == 2
    {
        return Some(Term::application(
            symbol.clone(),
            [args[1].clone(), args[0].clone()],
        ));
    }
    None
}

fn max_variable_id_in_rule(rule: &CompiledRule) -> Option<u32> {
    let mut max_id: Option<u32> = None;
    let mut scan = |term: &Term| {
        if let TermKind::Variable { id, .. } = term.kind() {
            max_id = Some(max_id.map_or(*id, |current| current.max(*id)));
        }
        ControlFlow::Continue(())
    };
    let _ = rule.lhs.visit_terms(&mut scan);
    let _ = rule.rhs.visit_terms(&mut scan);
    let _ = rule.requires.visit_terms(&mut scan);
    let _ = rule.ensures.visit_terms(&mut scan);
    max_id
}

fn freshen_rule(
    rule_a: &CompiledRule,
    rule_b: &CompiledRule,
    table: &SymbolTable,
) -> CompiledRule {
    let offset = max_variable_id_in_rule(rule_a).map_or(0, |max_id| max_id.saturating_add(1));
    if offset == 0 {
        return rule_b.clone();
    }

    let mut vars: FxHashMap<u32, (SortId, bool)> = FxHashMap::default();
    let mut collect = |term: &Term| {
        if let TermKind::Variable { id, sort, is_set } = term.kind() {
            vars.entry(*id).or_insert((*sort, *is_set));
        }
        ControlFlow::Continue(())
    };
    let _ = rule_b.lhs.visit_terms(&mut collect);
    let _ = rule_b.rhs.visit_terms(&mut collect);
    let _ = rule_b.requires.visit_terms(&mut collect);
    let _ = rule_b.ensures.visit_terms(&mut collect);

    if vars.is_empty() {
        return rule_b.clone();
    }

    let mut rename = Substitution::with_capacity(vars.len());
    for (id, (sort, is_set)) in vars {
        rename.insert(id, Term::variable(id.saturating_add(offset), sort, is_set));
    }

    CompiledRule {
        id: rule_b.id,
        theory: rule_b.theory,
        priority: rule_b.priority,
        lhs: apply_substitution(&rule_b.lhs, &rename, table),
        rhs: apply_substitution(&rule_b.rhs, &rename, table),
        requires: apply_substitution_predicate(&rule_b.requires, &rename, table),
        ensures: apply_substitution_predicate(&rule_b.ensures, &rename, table),
        head_symbol: rule_b.head_symbol,
        is_otherwise: rule_b.is_otherwise,
        is_self_equation: rule_b.is_self_equation,
        label: rule_b.label.clone(),
        bytecode: None,
    }
}

fn unify_terms(left: &Term, right: &Term, table: &SymbolTable) -> Option<Substitution> {
    let mut subst = Substitution::new();
    let mut work = vec![(left.clone(), right.clone())];

    while let Some((raw_l, raw_r)) = work.pop() {
        let lhs = apply_substitution(&raw_l, &subst, table);
        let rhs = apply_substitution(&raw_r, &subst, table);

        if lhs.ptr_eq(&rhs) || (lhs.cached_hash() == rhs.cached_hash() && lhs == rhs) {
            continue;
        }

        if let TermKind::Variable { id, sort, is_set } = lhs.kind() {
            bind_unification_var(*id, *sort, *is_set, rhs, &mut subst, table)?;
            continue;
        }
        if let TermKind::Variable { id, sort, is_set } = rhs.kind() {
            bind_unification_var(*id, *sort, *is_set, lhs, &mut subst, table)?;
            continue;
        }

        decompose_unification_pair(&lhs, &rhs, table, &mut work)?;
    }

    Some(subst)
}

fn bind_unification_var(
    var_id: u32,
    var_sort: SortId,
    is_set: bool,
    target: Term,
    subst: &mut Substitution,
    table: &SymbolTable,
) -> Option<()> {
    if var_sort != target.sort() {
        return None;
    }
    if !is_set && matches!(target.kind(), TermKind::Bottom { .. }) {
        return None;
    }
    if occurs_in(var_id, &target) {
        return None;
    }

    let step = Substitution::from_bindings(vec![(var_id, target.clone())]);
    let mut updated = Vec::with_capacity(subst.len() + 1);
    for (existing_id, existing_term) in subst.entries() {
        updated.push((
            *existing_id,
            apply_substitution(existing_term, &step, table),
        ));
    }
    updated.push((var_id, target));
    *subst = Substitution::from_bindings(updated);
    Some(())
}

fn occurs_in(var_id: u32, term: &Term) -> bool {
    if term.is_ground() {
        return false;
    }
    term.visit_terms(&mut |node| {
        if matches!(node.kind(), TermKind::Variable { id, .. } if *id == var_id) {
            ControlFlow::Break(())
        } else {
            ControlFlow::Continue(())
        }
    })
    .is_break()
}

fn decompose_unification_pair(
    lhs: &Term,
    rhs: &Term,
    table: &SymbolTable,
    work: &mut Vec<(Term, Term)>,
) -> Option<()> {
    match (lhs.kind(), rhs.kind()) {
        (TermKind::Bool(a), TermKind::Bool(b)) => (a == b).then_some(()),
        (TermKind::Int(a), TermKind::Int(b)) => (a == b).then_some(()),
        (TermKind::String(a), TermKind::String(b)) => (Arc::ptr_eq(a, b) || a == b).then_some(()),
        (TermKind::Bytes(a), TermKind::Bytes(b)) => (Arc::ptr_eq(a, b) || a == b).then_some(()),
        (
            TermKind::DomainValue {
                sort: sa,
                value: va,
            },
            TermKind::DomainValue {
                sort: sb,
                value: vb,
            },
        ) => (sa == sb && (Arc::ptr_eq(va, vb) || va == vb)).then_some(()),
        (TermKind::Bottom { sort: sa }, TermKind::Bottom { sort: sb }) => (sa == sb).then_some(()),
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
            if !symbols_unifiable(sa, sb, table) || aa.len() != ab.len() {
                return None;
            }
            for (a, b) in aa.iter().zip(ab.iter()).rev() {
                work.push((a.clone(), b.clone()));
            }
            Some(())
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
        ) => {
            if fa != fb || ta != tb {
                return None;
            }
            work.push((ca.clone(), cb.clone()));
            Some(())
        }
        (
            TermKind::BuiltinList {
                sort: sa,
                items: ia,
            },
            TermKind::BuiltinList {
                sort: sb,
                items: ib,
            },
        ) => {
            if sa != sb || ia.len() != ib.len() {
                return None;
            }
            for (a, b) in ia.iter().zip(ib.iter()).rev() {
                work.push((a.clone(), b.clone()));
            }
            Some(())
        }
        _ => None,
    }
}

fn symbols_unifiable(left: &Symbol, right: &Symbol, table: &SymbolTable) -> bool {
    if left == right {
        return true;
    }
    left.is_overloaded()
        && right.is_overloaded()
        && left.epoch() == table.epoch()
        && right.epoch() == table.epoch()
        && left.name() == right.name()
        && left.arity() == right.arity()
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use kayo_hooks::lookup_hook;
    use kayo_kore::digest_bytes;

    use super::{check_incremental_confluence, check_symbol_confluence};
    use crate::native::index::{CompiledRule, RuleId};
    use crate::native::rewrite::NativeTheory;
    use crate::native::symbol::{DefinitionEpoch, SymbolFlags, SymbolTable};
    use crate::native::term::Term;
    use crate::request::{ExecutionBudget, TheoryKind};

    #[test]
    fn incremental_confluence_distinguishes_joinable_from_non_joinable_and_scopes_to_edited_symbols()
    {
        let mut table = SymbolTable::new(DefinitionEpoch::new(401));
        let sort_int = table.intern_sort("SortInt").id();
        let add_sym = table.intern_symbol(
            "addInt",
            &[sort_int, sort_int],
            sort_int,
            SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
            Some(lookup_hook("INT.add").expect("INT.add").id),
        );
        let joinable_fn = table.intern_symbol(
            "norm",
            &[sort_int],
            sort_int,
            SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
            None,
        );
        let conflicting_fn = table.intern_symbol(
            "ambig",
            &[sort_int],
            sort_int,
            SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
            None,
        );

        let x = Term::element_variable(0, sort_int);
        let zero = Term::int_literal(sort_int, 0_i64);
        let one = Term::int_literal(sort_int, 1_i64);
        let two = Term::int_literal(sort_int, 2_i64);

        let rules = vec![
            // Joinable critical pair on `norm`:
            // norm(0) = 1 + 0  and  norm(X) = X + 1 -> at overlap norm(0), both simplify to 1.
            CompiledRule::new(
                RuleId::new(0),
                TheoryKind::Function,
                Term::application(joinable_fn.clone(), [zero.clone()]),
                Term::application(add_sym.clone(), [one.clone(), zero.clone()]),
            ),
            CompiledRule::new(
                RuleId::new(1),
                TheoryKind::Function,
                Term::application(joinable_fn.clone(), [x.clone()]),
                Term::application(add_sym, [x.clone(), one.clone()]),
            ),
            // Non-joinable critical pair on `ambig`:
            // ambig(0) = 1  and  ambig(X) = 2 -> at overlap ambig(0), left=1 != right=2.
            CompiledRule::new(
                RuleId::new(2),
                TheoryKind::Function,
                Term::application(conflicting_fn.clone(), [zero.clone()]),
                one.clone(),
            ),
            CompiledRule::new(
                RuleId::new(3),
                TheoryKind::Function,
                Term::application(conflicting_fn.clone(), [x]),
                two.clone(),
            ),
        ];

        let theory = NativeTheory::new(
            Arc::new(table),
            rules,
            digest_bytes(b"confluence-test-theory"),
        );

        // Checking ONLY `norm` ignores the untouched conflict on `ambig`.
        let norm_report =
            check_symbol_confluence(&theory, joinable_fn.id(), ExecutionBudget::unbounded())
                .expect("joinable symbol check succeeds");
        assert!(norm_report.is_confluent);
        assert_eq!(norm_report.checked_symbols, vec![joinable_fn.id()]);
        assert!(norm_report.non_joinable_pairs.is_empty());

        // Checking `ambig` catches the non-joinable critical pair on `ambig(0)`.
        let conflict_report = check_incremental_confluence(
            &theory,
            &[conflicting_fn.id(), conflicting_fn.id()],
            ExecutionBudget::unbounded(),
        )
        .expect("conflicting symbol check succeeds");
        assert!(!conflict_report.is_confluent);
        assert_eq!(conflict_report.checked_symbols, vec![conflicting_fn.id()]);
        assert_eq!(conflict_report.non_joinable_pairs.len(), 1);
        let pair = &conflict_report.non_joinable_pairs[0];
        assert_eq!(pair.rule_a, RuleId::new(2));
        assert_eq!(pair.rule_b, RuleId::new(3));
        assert_eq!(pair.head_symbol, conflicting_fn.id());
        assert_eq!(pair.overlap_term, Term::application(conflicting_fn, [zero]));
        assert_eq!(pair.left_result, one);
        assert_eq!(pair.right_result, two);
        assert!(!pair.joinable);
    }

    #[test]
    fn otherwise_rules_do_not_produce_false_critical_pairs() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(402));
        let sort_int = table.intern_sort("SortInt").id();
        let dispatch = table.intern_symbol(
            "dispatch",
            &[sort_int],
            sort_int,
            SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
            None,
        );

        let rules = vec![
            CompiledRule::new(
                RuleId::new(0),
                TheoryKind::Function,
                Term::application(dispatch.clone(), [Term::int_literal(sort_int, 0_i64)]),
                Term::int_literal(sort_int, 10_i64),
            ),
            CompiledRule::new(
                RuleId::new(1),
                TheoryKind::Function,
                Term::application(dispatch.clone(), [Term::element_variable(0, sort_int)]),
                Term::int_literal(sort_int, 99_i64),
            )
            .with_otherwise(true),
        ];

        let theory = NativeTheory::new(
            Arc::new(table),
            rules,
            digest_bytes(b"confluence-owise-test"),
        );

        let report = check_symbol_confluence(&theory, dispatch.id(), ExecutionBudget::unbounded())
            .expect("owise check succeeds");
        assert!(report.is_confluent);
        assert!(report.non_joinable_pairs.is_empty());
    }
}
