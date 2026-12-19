//! Copy-on-write theory rule patching with sound fallback guards, incremental bucket
//! rebuilding, AC fast-path recomputation, and deterministic BLAKE3 digest updates.

use std::ops::ControlFlow;
use std::sync::Arc;

use blake3::Hasher;
use kayo_kore::ContentDigest;
use rustc_hash::FxHashSet;

use crate::native::index::{CompiledRule, RuleId, RuleIndex, WILDCARD_HEAD_SYMBOL_INDEX};
use crate::native::predicate::{Predicate, PredicateKind};
use crate::native::rewrite::NativeTheory;
use crate::native::symbol::{Symbol, SymbolFlags, SymbolId, SymbolTable};
use crate::native::term::{Term, TermKind};
use crate::request::{ConsultedBucket, TheoryKind};

const PATCHED_THEORY_DIGEST_DOMAIN: &[u8] = b"kayo-symbolic:v1:patched-native-theory";

const PROTECTED_SYMBOL_FLAGS: SymbolFlags = SymbolFlags::TOTAL
    .union(SymbolFlags::FUNCTIONAL)
    .union(SymbolFlags::INJECTIVE);

const GLOBAL_ALGEBRAIC_FLAGS: SymbolFlags = SymbolFlags::COMMUTATIVE
    .union(SymbolFlags::ASSOCIATIVE)
    .union(SymbolFlags::IDEMPOTENT)
    .union(SymbolFlags::OVERLOADED);

/// Single rule-level mutation requested against an existing [`NativeTheory`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TheoryRuleEdit {
    /// Replace the existing compiled rule identified by `rule_id` with `replacement`.
    Replace {
        /// Identifier of the rule to replace.
        rule_id: RuleId,
        /// Replacement compiled rule.
        replacement: CompiledRule,
    },
    /// Remove the existing compiled rule identified by `rule_id`.
    Remove {
        /// Identifier of the rule to remove.
        rule_id: RuleId,
    },
    /// Add a new compiled rule to the theory.
    Add(CompiledRule),
}

/// Reason a copy-on-write patch cannot be applied incrementally and requires full internalization.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TheoryPatchFallback {
    /// An edit withdraws `TOTAL`, `FUNCTIONAL`, or `INJECTIVE` from an existing symbol.
    SymbolPropertyWithdrawn(SymbolId),
    /// An edit changes a global attribute such as `[comm]` or `[smt-lemma]`.
    GlobalAttributeChanged(RuleId),
    /// A `Replace` or `Remove` edit targeted a [`RuleId`] absent from the base theory.
    UnknownRule(RuleId),
}

/// Result of attempting a copy-on-write patch on a [`NativeTheory`].
#[derive(Clone, Debug)]
pub enum TheoryPatchOutcome {
    /// Patch applied incrementally while sharing the base theory's `Arc<SymbolTable>`.
    Applied {
        /// Newly patched theory sharing immutable unchanged state with the base theory.
        patched: Box<NativeTheory>,
        /// Deterministically sorted distinct head symbols affected by the edits.
        edited_symbols: Vec<SymbolId>,
        /// Deterministically sorted rule buckets invalidated or modified by the edits.
        affected_buckets: Vec<ConsultedBucket>,
        /// Number of minimum-rank symbol buckets whose commutative/AC fast-path eligibility was
        /// recomputed.
        recomputed_ac_buckets: usize,
    },
    /// Incremental patching is unsound or unsupported for this edit; fall back to full
    /// internalization.
    FallbackRequired(TheoryPatchFallback),
}

/// Applies a batch of rule-level edits to `base` using copy-on-write sharing when sound.
///
/// Shares `base.symbol_table` via [`Arc::clone`] whenever symbol properties remain intact,
/// rejects edits that withdraw `TOTAL`/`FUNCTIONAL`/`INJECTIVE` or alter global `[comm]` /
/// `[smt-lemma]` properties, rebuilds only affected index partitions, recomputes minimum-rank
/// commutative/AC fast-path eligibility on edited symbols, and updates `definition_digest`
/// deterministically via BLAKE3.
#[must_use]
pub fn patch_native_theory(
    base: &NativeTheory,
    edits: &[TheoryRuleEdit],
) -> TheoryPatchOutcome {
    if edits.is_empty() {
        return TheoryPatchOutcome::Applied {
            patched: Box::new(base.clone()),
            edited_symbols: Vec::new(),
            affected_buckets: Vec::new(),
            recomputed_ac_buckets: 0,
        };
    }

    let mut acc = PatchAccumulator {
        working_rules: base.rules.to_vec(),
        edited_symbols: FxHashSet::default(),
        affected_buckets: FxHashSet::default(),
        touched_equations: false,
        touched_rewrites: false,
    };

    for edit in edits {
        if let Err(fallback) = acc.apply_edit(base, edit) {
            return TheoryPatchOutcome::FallbackRequired(fallback);
        }
    }

    let equation_index = if acc.touched_equations {
        let eq_rules: Vec<CompiledRule> = acc
            .working_rules
            .iter()
            .filter(|rule| rule.theory != TheoryKind::Rewrite)
            .cloned()
            .collect();
        RuleIndex::build(&eq_rules)
    } else {
        base.equation_index.clone()
    };

    let rewrite_index = if acc.touched_rewrites {
        let rw_rules: Vec<CompiledRule> = acc
            .working_rules
            .iter()
            .filter(|rule| rule.theory == TheoryKind::Rewrite)
            .cloned()
            .collect();
        RuleIndex::build(&rw_rules)
    } else {
        base.rewrite_index.clone()
    };

    let definition_digest = compute_patched_digest(base.definition_digest, &acc.working_rules);
    let patched = NativeTheory {
        symbol_table: Arc::clone(&base.symbol_table),
        rules: acc.working_rules.into(),
        equation_index,
        rewrite_index,
        definition_digest,
        unsupported_axioms: Arc::clone(&base.unsupported_axioms),
    };

    let mut edited_symbols: Vec<SymbolId> = acc.edited_symbols.into_iter().collect();
    edited_symbols.sort_unstable();

    let mut affected_buckets: Vec<ConsultedBucket> = acc.affected_buckets.into_iter().collect();
    affected_buckets.sort();

    let recomputed_ac_buckets = recompute_minimum_rank_ac_buckets(&patched, &affected_buckets);

    TheoryPatchOutcome::Applied {
        patched: Box::new(patched),
        edited_symbols,
        affected_buckets,
        recomputed_ac_buckets,
    }
}

/// Evaluates whether the minimum-rank priority group for `(theory_kind, symbol)` in `theory`
/// qualifies for the commutative/associative fast path.
#[must_use]
pub fn is_commutative_ac_fast_path_eligible(
    theory: &NativeTheory,
    theory_kind: TheoryKind,
    symbol: SymbolId,
) -> bool {
    let Some(sym) = theory.symbol_table.symbol(symbol) else {
        return false;
    };
    let flags = sym.flags();
    if sym.arity() != 2
        || !flags.intersects(SymbolFlags::COMMUTATIVE | SymbolFlags::ASSOCIATIVE)
    {
        return false;
    }

    let index = if theory_kind == TheoryKind::Rewrite {
        &theory.rewrite_index
    } else {
        &theory.equation_index
    };
    let Some(bucket) = index.bucket(theory_kind, Some(symbol)) else {
        return false;
    };
    let Some(min_rank_group) = bucket.priority_groups().first() else {
        return false;
    };
    if min_rank_group.priority.is_otherwise() || min_rank_group.rules.is_empty() {
        return false;
    }

    min_rank_group.rules.iter().all(|&rule_id| {
        theory.rule(rule_id).is_some_and(|rule| {
            rule.head_symbol == Some(symbol)
                && !rule.is_otherwise
                && rule.requires.is_true()
                && matches!(rule.lhs.kind(), TermKind::Application { args, .. } if args.len() == 2)
        })
    })
}

fn recompute_minimum_rank_ac_buckets(
    patched: &NativeTheory,
    affected_buckets: &[ConsultedBucket],
) -> usize {
    let mut checked_pairs = FxHashSet::default();
    let mut recomputed = 0_usize;

    for bucket in affected_buckets {
        if bucket.head_symbol_index == WILDCARD_HEAD_SYMBOL_INDEX {
            continue;
        }
        let symbol = SymbolId::new(bucket.head_symbol_index);
        if checked_pairs.insert((bucket.theory, symbol)) {
            let _ = is_commutative_ac_fast_path_eligible(patched, bucket.theory, symbol);
            recomputed += 1;
        }
    }

    recomputed
}

struct PatchAccumulator {
    working_rules: Vec<CompiledRule>,
    edited_symbols: FxHashSet<SymbolId>,
    affected_buckets: FxHashSet<ConsultedBucket>,
    touched_equations: bool,
    touched_rewrites: bool,
}

impl PatchAccumulator {
    fn apply_edit(
        &mut self,
        base: &NativeTheory,
        edit: &TheoryRuleEdit,
    ) -> Result<(), TheoryPatchFallback> {
        match edit {
            TheoryRuleEdit::Replace {
                rule_id,
                replacement,
            } => {
                let idx = find_rule_index(&self.working_rules, *rule_id)
                    .ok_or(TheoryPatchFallback::UnknownRule(*rule_id))?;
                let existing = self.working_rules[idx].clone();
                check_existing_rule_mutable(&existing)?;
                validate_rule_against_base(base, replacement)?;

                self.record_rule_touch(&existing);
                self.record_rule_touch(replacement);
                self.working_rules[idx] = replacement.clone();
                Ok(())
            }
            TheoryRuleEdit::Remove { rule_id } => {
                let idx = find_rule_index(&self.working_rules, *rule_id)
                    .ok_or(TheoryPatchFallback::UnknownRule(*rule_id))?;
                let existing = self.working_rules[idx].clone();
                check_existing_rule_mutable(&existing)?;

                self.record_rule_touch(&existing);
                self.working_rules.remove(idx);
                Ok(())
            }
            TheoryRuleEdit::Add(rule) => {
                validate_rule_against_base(base, rule)?;
                self.record_rule_touch(rule);
                self.working_rules.push(rule.clone());
                Ok(())
            }
        }
    }

    fn record_rule_touch(&mut self, rule: &CompiledRule) {
        if let Some(head) = rule.head_symbol {
            self.edited_symbols.insert(head);
        }
        self.affected_buckets.insert(rule_bucket(rule));
        if rule.theory == TheoryKind::Rewrite {
            self.touched_rewrites = true;
        } else {
            self.touched_equations = true;
        }
    }
}

fn find_rule_index(rules: &[CompiledRule], id: RuleId) -> Option<usize> {
    if let Some(rule) = rules.get(id.index())
        && rule.id == id
    {
        return Some(id.index());
    }
    rules.iter().position(|rule| rule.id == id)
}

fn rule_bucket(rule: &CompiledRule) -> ConsultedBucket {
    let head = rule
        .head_symbol
        .map_or(WILDCARD_HEAD_SYMBOL_INDEX, SymbolId::raw);
    ConsultedBucket::new(rule.theory, head, u64::from(rule.effective_priority().raw()))
}

fn check_existing_rule_mutable(rule: &CompiledRule) -> Result<(), TheoryPatchFallback> {
    if rule.theory == TheoryKind::Predicate || is_commutativity_axiom(rule) {
        return Err(TheoryPatchFallback::GlobalAttributeChanged(rule.id));
    }
    Ok(())
}

fn validate_rule_against_base(
    base: &NativeTheory,
    rule: &CompiledRule,
) -> Result<(), TheoryPatchFallback> {
    if rule.theory == TheoryKind::Predicate || is_commutativity_axiom(rule) {
        return Err(TheoryPatchFallback::GlobalAttributeChanged(rule.id));
    }

    let mut violation: Option<TheoryPatchFallback> = None;
    {
        let mut inspect_term = |term: &Term| {
            if let TermKind::Application { symbol, .. } = term.kind()
                && let Err(fallback) =
                    check_symbol_compatibility(&base.symbol_table, symbol, rule.id)
            {
                violation = Some(fallback);
                return ControlFlow::Break(());
            }
            ControlFlow::Continue(())
        };

        if rule.lhs.visit_terms(&mut inspect_term).is_continue()
            && rule.rhs.visit_terms(&mut inspect_term).is_continue()
            && rule.requires.visit_terms(&mut inspect_term).is_continue()
        {
            let _ = rule.ensures.visit_terms(&mut inspect_term);
        }
    }
    if let Some(fallback) = violation {
        return Err(fallback);
    }

    Ok(())
}

fn check_symbol_compatibility(
    base_table: &SymbolTable,
    symbol: &Symbol,
    rule_id: RuleId,
) -> Result<(), TheoryPatchFallback> {
    let base_sym = base_table
        .symbol(symbol.id())
        .filter(|candidate| candidate.name() == symbol.name())
        .or_else(|| base_table.symbol_by_name(symbol.name()));

    let Some(base_sym) = base_sym else {
        return Ok(());
    };

    let withdrawn = (base_sym.flags() & PROTECTED_SYMBOL_FLAGS).difference(symbol.flags());
    if !withdrawn.is_empty() {
        return Err(TheoryPatchFallback::SymbolPropertyWithdrawn(base_sym.id()));
    }

    if (base_sym.flags() & GLOBAL_ALGEBRAIC_FLAGS) != (symbol.flags() & GLOBAL_ALGEBRAIC_FLAGS) {
        return Err(TheoryPatchFallback::GlobalAttributeChanged(rule_id));
    }

    Ok(())
}

fn is_commutativity_axiom(rule: &CompiledRule) -> bool {
    if let (
        TermKind::Application {
            symbol: lhs_sym,
            args: lhs_args,
        },
        TermKind::Application {
            symbol: rhs_sym,
            args: rhs_args,
        },
    ) = (rule.lhs.kind(), rule.rhs.kind())
        && lhs_sym.name() == rhs_sym.name()
        && lhs_args.len() == 2
        && rhs_args.len() == 2
        && let (
            TermKind::Variable { id: a0, .. },
            TermKind::Variable { id: a1, .. },
            TermKind::Variable { id: b0, .. },
            TermKind::Variable { id: b1, .. },
        ) = (
            lhs_args[0].kind(),
            lhs_args[1].kind(),
            rhs_args[0].kind(),
            rhs_args[1].kind(),
        )
    {
        return a0 != a1 && a0 == b1 && a1 == b0;
    }
    false
}

fn compute_patched_digest(
    base_digest: ContentDigest,
    rules: &[CompiledRule],
) -> ContentDigest {
    let mut hasher = Hasher::new();
    let domain_len = u64::try_from(PATCHED_THEORY_DIGEST_DOMAIN.len()).unwrap_or(u64::MAX);
    hasher.update(&domain_len.to_le_bytes());
    hasher.update(PATCHED_THEORY_DIGEST_DOMAIN);
    hasher.update(base_digest.as_bytes());

    let rule_count = u64::try_from(rules.len()).unwrap_or(u64::MAX);
    hasher.update(&rule_count.to_le_bytes());
    for rule in rules {
        hasher.update(&rule.id.raw().to_le_bytes());
        hasher.update(&[theory_kind_tag(rule.theory)]);
        hasher.update(&rule.priority.raw().to_le_bytes());
        hasher.update(&[u8::from(rule.is_otherwise)]);
        let head = rule
            .head_symbol
            .map_or(WILDCARD_HEAD_SYMBOL_INDEX, SymbolId::raw);
        hasher.update(&head.to_le_bytes());
        hash_term_blake3(&rule.lhs, &mut hasher);
        hash_term_blake3(&rule.rhs, &mut hasher);
        hash_predicate_blake3(&rule.requires, &mut hasher);
        hash_predicate_blake3(&rule.ensures, &mut hasher);
    }

    ContentDigest::from_bytes(*hasher.finalize().as_bytes())
}

const fn theory_kind_tag(theory: TheoryKind) -> u8 {
    match theory {
        TheoryKind::Rewrite => 0,
        TheoryKind::Function => 1,
        TheoryKind::Simplification => 2,
        TheoryKind::Ceil => 3,
        TheoryKind::Predicate => 4,
        TheoryKind::Anywhere => 5,
    }
}

fn hash_bytes_len_prefixed(hasher: &mut Hasher, bytes: &[u8]) {
    let len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    hasher.update(&len.to_le_bytes());
    hasher.update(bytes);
}

fn hash_term_blake3(root: &Term, hasher: &mut Hasher) {
    let mut stack = vec![root];
    while let Some(term) = stack.pop() {
        hasher.update(&term.sort().raw().to_le_bytes());
        match term.kind() {
            TermKind::Variable { id, sort, is_set } => {
                hasher.update(&[0_u8, u8::from(*is_set)]);
                hasher.update(&id.to_le_bytes());
                hasher.update(&sort.raw().to_le_bytes());
            }
            TermKind::Bool(value) => {
                hasher.update(&[1_u8, u8::from(*value)]);
            }
            TermKind::Int(value) => {
                hasher.update(&[2_u8]);
                hash_bytes_len_prefixed(hasher, value.to_string().as_bytes());
            }
            TermKind::String(value) => {
                hasher.update(&[3_u8]);
                hash_bytes_len_prefixed(hasher, value.as_bytes());
            }
            TermKind::Bytes(value) => {
                hasher.update(&[4_u8]);
                hash_bytes_len_prefixed(hasher, value);
            }
            TermKind::DomainValue { sort, value } => {
                hasher.update(&[5_u8]);
                hasher.update(&sort.raw().to_le_bytes());
                hash_bytes_len_prefixed(hasher, value.as_bytes());
            }
            TermKind::Application { symbol, args } => {
                hasher.update(&[6_u8]);
                hash_bytes_len_prefixed(hasher, symbol.name().as_bytes());
                hasher.update(&symbol.flags().bits().to_le_bytes());
                let len = u64::try_from(args.len()).unwrap_or(u64::MAX);
                hasher.update(&len.to_le_bytes());
                for arg in args.iter().rev() {
                    stack.push(arg);
                }
            }
            TermKind::BuiltinList { sort, items } => {
                hasher.update(&[7_u8]);
                hasher.update(&sort.raw().to_le_bytes());
                let len = u64::try_from(items.len()).unwrap_or(u64::MAX);
                hasher.update(&len.to_le_bytes());
                for item in items.iter().rev() {
                    stack.push(item);
                }
            }
            TermKind::BuiltinSet { sort, elements } => {
                hasher.update(&[8_u8]);
                hasher.update(&sort.raw().to_le_bytes());
                let len = u64::try_from(elements.len()).unwrap_or(u64::MAX);
                hasher.update(&len.to_le_bytes());
                let start = stack.len();
                stack.extend(elements.iter());
                stack[start..].reverse();
            }
            TermKind::BuiltinMap { sort, entries } => {
                hasher.update(&[9_u8]);
                hasher.update(&sort.raw().to_le_bytes());
                let len = u64::try_from(entries.len()).unwrap_or(u64::MAX);
                hasher.update(&len.to_le_bytes());
                let start = stack.len();
                for (key, value) in entries {
                    stack.push(key);
                    stack.push(value);
                }
                stack[start..].reverse();
            }
            TermKind::Injection { from, to, child } => {
                hasher.update(&[10_u8]);
                hasher.update(&from.raw().to_le_bytes());
                hasher.update(&to.raw().to_le_bytes());
                stack.push(child);
            }
            TermKind::As {
                var_id,
                sort,
                pattern,
            } => {
                hasher.update(&[12_u8]);
                hasher.update(&var_id.to_le_bytes());
                hasher.update(&sort.raw().to_le_bytes());
                stack.push(pattern);
            }
            TermKind::Bottom { sort } => {
                hasher.update(&[11_u8]);
                hasher.update(&sort.raw().to_le_bytes());
            }
        }
    }
}

fn hash_predicate_blake3(root: &Predicate, hasher: &mut Hasher) {
    let mut stack = vec![root];
    while let Some(pred) = stack.pop() {
        match pred.kind() {
            PredicateKind::True => {
                hasher.update(&[0_u8]);
            }
            PredicateKind::False => {
                hasher.update(&[1_u8]);
            }
            PredicateKind::Equals(left, right) => {
                hasher.update(&[2_u8]);
                hash_term_blake3(left, hasher);
                hash_term_blake3(right, hasher);
            }
            PredicateKind::Ceil(term) => {
                hasher.update(&[3_u8]);
                hash_term_blake3(term, hasher);
            }
            PredicateKind::In(left, right) => {
                hasher.update(&[4_u8]);
                hash_term_blake3(left, hasher);
                hash_term_blake3(right, hasher);
            }
            PredicateKind::Not(inner) => {
                hasher.update(&[5_u8]);
                stack.push(inner);
            }
            PredicateKind::NotTerm(term) => {
                hasher.update(&[10_u8]);
                hash_term_blake3(term, hasher);
            }
            PredicateKind::NotExistsTerm(payload) => {
                hasher.update(&[11_u8]);
                for &(v, s) in payload.vars.as_ref() {
                    hasher.update(&v.to_le_bytes());
                    hasher.update(&s.raw().to_le_bytes());
                }
                hash_term_blake3(&payload.term, hasher);
            }
            PredicateKind::Meet(payload) => {
                hasher.update(&[12_u8]);
                for &(v, s) in payload.lhs_vars.as_ref() {
                    hasher.update(&v.to_le_bytes());
                    hasher.update(&s.raw().to_le_bytes());
                }
                hash_term_blake3(&payload.lhs, hasher);
                hash_term_blake3(&payload.subject, hasher);
            }
            PredicateKind::And(items) => {
                hasher.update(&[6_u8]);
                let len = u64::try_from(items.len()).unwrap_or(u64::MAX);
                hasher.update(&len.to_le_bytes());
                for item in items.iter().rev() {
                    stack.push(item);
                }
            }
            PredicateKind::Or(items) => {
                hasher.update(&[7_u8]);
                let len = u64::try_from(items.len()).unwrap_or(u64::MAX);
                hasher.update(&len.to_le_bytes());
                for item in items.iter().rev() {
                    stack.push(item);
                }
            }
            PredicateKind::Implies(left, right) => {
                hasher.update(&[8_u8]);
                stack.push(right);
                stack.push(left);
            }
            PredicateKind::Exists { var_id, sort, body } => {
                hasher.update(&[9_u8]);
                hasher.update(&var_id.to_le_bytes());
                hasher.update(&sort.raw().to_le_bytes());
                stack.push(body);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use kayo_kore::digest_bytes;

    use super::{
        TheoryPatchFallback, TheoryPatchOutcome, TheoryRuleEdit,
        is_commutative_ac_fast_path_eligible, patch_native_theory,
    };
    use crate::native::index::{CompiledRule, RuleId, RulePriority};
    use crate::native::rewrite::NativeTheory;
    use crate::native::symbol::{DefinitionEpoch, SortId, Symbol, SymbolFlags, SymbolTable};
    use crate::native::term::Term;
    use crate::request::{
        ConsultedBucket, CoverageConfig, ExecutionBudget, ReadingPolicy, TheoryKind,
    };

    fn build_base_theory() -> (NativeTheory, SortId, Symbol, Symbol, Symbol) {
        let mut table = SymbolTable::new(DefinitionEpoch::new(501));
        let sort_int = table.intern_sort("SortInt").id();
        let f_sym = table.intern_symbol(
            "f",
            &[sort_int],
            sort_int,
            SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
            None,
        );
        let g_sym = table.intern_symbol(
            "g",
            &[sort_int],
            sort_int,
            SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
            None,
        );
        let ac_sym = table.intern_symbol(
            "combine",
            &[sort_int, sort_int],
            sort_int,
            SymbolFlags::FUNCTION | SymbolFlags::TOTAL | SymbolFlags::COMMUTATIVE,
            None,
        );

        let rules = vec![
            CompiledRule::new(
                RuleId::new(0),
                TheoryKind::Function,
                Term::application(f_sym.clone(), [Term::int_literal(sort_int, 1_i64)]),
                Term::int_literal(sort_int, 10_i64),
            ),
            CompiledRule::new(
                RuleId::new(1),
                TheoryKind::Function,
                Term::application(g_sym.clone(), [Term::int_literal(sort_int, 1_i64)]),
                Term::int_literal(sort_int, 20_i64),
            ),
            CompiledRule::new(
                RuleId::new(2),
                TheoryKind::Function,
                Term::application(
                    ac_sym.clone(),
                    [
                        Term::int_literal(sort_int, 0_i64),
                        Term::element_variable(0, sort_int),
                    ],
                ),
                Term::element_variable(0, sort_int),
            ),
        ];

        let theory = NativeTheory::new(Arc::new(table), rules, digest_bytes(b"patch-base-theory"));
        (theory, sort_int, f_sym, g_sym, ac_sym)
    }

    #[test]
    fn cow_patch_shares_symbol_table_updates_affected_bucket_and_digest() {
        let (base, sort_int, f_sym, _g_sym, ac_sym) = build_base_theory();
        assert!(is_commutative_ac_fast_path_eligible(
            &base,
            TheoryKind::Function,
            ac_sym.id()
        ));

        let replacement = CompiledRule::new(
            RuleId::new(0),
            TheoryKind::Function,
            Term::application(f_sym.clone(), [Term::int_literal(sort_int, 1_i64)]),
            Term::int_literal(sort_int, 99_i64),
        );

        let outcome = patch_native_theory(
            &base,
            &[TheoryRuleEdit::Replace {
                rule_id: RuleId::new(0),
                replacement,
            }],
        );

        let TheoryPatchOutcome::Applied {
            patched,
            edited_symbols,
            affected_buckets,
            recomputed_ac_buckets,
        } = outcome
        else {
            panic!("expected CoW patch to succeed");
        };

        assert!(Arc::ptr_eq(&base.symbol_table, &patched.symbol_table));
        assert_ne!(base.definition_digest, patched.definition_digest);
        assert_eq!(edited_symbols, vec![f_sym.id()]);
        assert_eq!(
            affected_buckets,
            vec![ConsultedBucket::new(
                TheoryKind::Function,
                f_sym.id().raw(),
                u64::from(RulePriority::DEFAULT.raw()),
            )]
        );
        assert_eq!(recomputed_ac_buckets, 1);

        let query = Term::application(f_sym, [Term::int_literal(sort_int, 1_i64)]);
        let base_out = base
            .simplifier()
            .simplify_term(
                &query,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                CoverageConfig::default(),
            )
            .expect("base simplification succeeds");
        let patched_out = patched
            .simplifier()
            .simplify_term(
                &query,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                CoverageConfig::default(),
            )
            .expect("patched simplification succeeds");
        assert_eq!(base_out.state.term, Term::int_literal(sort_int, 10_i64));
        assert_eq!(patched_out.state.term, Term::int_literal(sort_int, 99_i64));
    }

    #[test]
    fn cow_patch_falls_back_on_withdrawn_symbol_property_global_attribute_and_unknown_rule() {
        let (base, sort_int, f_sym, _g_sym, ac_sym) = build_base_theory();

        // 1. UnknownRule fallback
        let unknown = patch_native_theory(
            &base,
            &[TheoryRuleEdit::Remove {
                rule_id: RuleId::new(999),
            }],
        );
        assert!(matches!(
            unknown,
            TheoryPatchOutcome::FallbackRequired(TheoryPatchFallback::UnknownRule(id))
                if id == RuleId::new(999)
        ));

        // 2. SymbolPropertyWithdrawn fallback: replace rule with a version of `f` missing TOTAL
        let mut alt_table = SymbolTable::new(DefinitionEpoch::new(502));
        let alt_int = alt_table.intern_sort("SortInt").id();
        let partial_f = alt_table.intern_symbol("f", &[alt_int], alt_int, SymbolFlags::FUNCTION, None);
        let withdrawn_rule = CompiledRule::new(
            RuleId::new(0),
            TheoryKind::Function,
            Term::application(partial_f, [Term::int_literal(alt_int, 1_i64)]),
            Term::int_literal(alt_int, 5_i64),
        );
        let withdrawn = patch_native_theory(
            &base,
            &[TheoryRuleEdit::Replace {
                rule_id: RuleId::new(0),
                replacement: withdrawn_rule,
            }],
        );
        assert!(matches!(
            withdrawn,
            TheoryPatchOutcome::FallbackRequired(TheoryPatchFallback::SymbolPropertyWithdrawn(sym))
                if sym == f_sym.id()
        ));

        // 3. GlobalAttributeChanged fallback: adding an SMT/predicate lemma rule
        let smt_lemma = CompiledRule::new(
            RuleId::new(10),
            TheoryKind::Predicate,
            Term::element_variable(0, sort_int),
            Term::element_variable(0, sort_int),
        );
        let global_smt = patch_native_theory(&base, &[TheoryRuleEdit::Add(smt_lemma)]);
        assert!(matches!(
            global_smt,
            TheoryPatchOutcome::FallbackRequired(TheoryPatchFallback::GlobalAttributeChanged(id))
                if id == RuleId::new(10)
        ));

        // 4. GlobalAttributeChanged fallback: adding a structural commutativity axiom
        let comm_axiom = CompiledRule::new(
            RuleId::new(11),
            TheoryKind::Simplification,
            Term::application(
                ac_sym.clone(),
                [
                    Term::element_variable(0, sort_int),
                    Term::element_variable(1, sort_int),
                ],
            ),
            Term::application(
                ac_sym,
                [
                    Term::element_variable(1, sort_int),
                    Term::element_variable(0, sort_int),
                ],
            ),
        );
        let global_comm = patch_native_theory(&base, &[TheoryRuleEdit::Add(comm_axiom)]);
        assert!(matches!(
            global_comm,
            TheoryPatchOutcome::FallbackRequired(TheoryPatchFallback::GlobalAttributeChanged(id))
                if id == RuleId::new(11)
        ));
    }
}
