#![forbid(unsafe_code)]
//! One-shot in-memory semantic bisection over sealed [`CoreProgram`]s.
//!
//! Partitions changed World-1 declarations between a passing `good` [`CoreProgram`] and a
//! failing `bad` [`CoreProgram`] into atomic swap groups (SCCs ∪ interface-change closures),
//! then isolates the minimal culprit declaration(s) in $O(\log K)$ in-memory evaluations via
//! prefix binary search with a `ddmin` fallback for multi-declaration interacting regressions —
//! without touching git history or the filesystem.

use std::collections::{BTreeMap, BTreeSet};

use crate::lang::core_hash::CoreDigestTable;
use crate::lang::core_ir::{CoreProgram, DeclKey, DeclNamespace};
use crate::lang::transform::measure_blast_radius;

/// Atomic set of World-1 declarations that must be swapped together during bisection.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SwapGroup {
    /// Member declaration keys belonging to this atomic swap unit.
    pub decls: BTreeSet<DeclKey>,
}

/// Terminal outcome of [`bisect_core_regression`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BisectOutcome {
    /// Isolated a single atomic [`SwapGroup`] (usually 1 declaration) responsible for the failure.
    IsolatedSingleGroup,
    /// Isolated a minimal interacting subset of [`SwapGroup`]s via delta debugging (`ddmin`).
    IsolatedMinimalSubset,
    /// `good` already failed the predicate (`is_failing(good) == true`).
    GoodAlreadyFails,
    /// `bad` did not fail the predicate (`is_failing(bad) == false`).
    BadDoesNotFail,
    /// `good` and `bad` have identical World-1 declarations (regression is in World-2 tests only).
    NoWorld1Diff,
}

/// Detailed result returned by [`bisect_core_regression`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BisectResult {
    /// Classification of the bisection outcome.
    pub outcome: BisectOutcome,
    /// Isolated minimal failing swap groups.
    pub culprit_groups: Vec<SwapGroup>,
    /// Flattened union of all declaration keys in `culprit_groups`.
    pub culprit_decls: BTreeSet<DeclKey>,
    /// Total number of World-1 declarations whose semantic digest differed between `good` and
    /// `bad`.
    pub total_changed_decls: usize,
    /// Number of predicate evaluations performed.
    pub eval_count: usize,
}

/// Partitions changed World-1 declarations between `good_table` and `bad_table` into atomic
/// [`SwapGroup`]s (grouping mutually dependent changed declarations and interface-change
/// closures so every intermediate spliced [`CoreProgram`] stays type-consistent).
#[must_use]
pub fn build_swap_groups(
    good_table: &CoreDigestTable,
    bad_table: &CoreDigestTable,
) -> Vec<SwapGroup> {
    let report = measure_blast_radius(good_table, bad_table);
    let mut changed: BTreeSet<DeclKey> = report.semantic_changed;
    changed.extend(report.removed);
    if changed.is_empty() {
        return Vec::new();
    }

    let keys: Vec<DeclKey> = changed.iter().cloned().collect();
    let idx_of: BTreeMap<&DeclKey, usize> = keys
        .iter()
        .enumerate()
        .map(|(i, k)| (k, i))
        .collect();
    let n = keys.len();

    // Union-Find over changed declarations:
    // 1. Merge any interface-changed or removed/added declaration with every changed declaration
    //    that directly references it (or is referenced by it) in `good` or `bad`.
    // 2. Merge mutually-recursive changed declarations (cycles in `bad_table` or `good_table`).
    let mut parent: Vec<usize> = (0..n).collect();
    let find = |parent: &mut Vec<usize>, mut x: usize| -> usize {
        while parent[x] != x {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        x
    };
    let union = |parent: &mut Vec<usize>, a: usize, b: usize| {
        let ra = find(parent, a);
        let rb = find(parent, b);
        if ra != rb {
            parent[rb] = ra;
        }
    };

    // Interface changes or structural type/add/remove edits couple directly with dependents.
    let interface_coupled: BTreeSet<&DeclKey> = report
        .interface_changed
        .iter()
        .chain(changed.iter().filter(|k| {
            !good_table.defs.contains_key(*k) || !bad_table.defs.contains_key(*k)
        }))
        .collect();

    for (u, key) in keys.iter().enumerate() {
        for table in [good_table, bad_table] {
            if let Some(deps) = table.direct_deps.get(key) {
                for dep in deps {
                    if let Some(&v) = idx_of.get(dep) {
                        if interface_coupled.contains(dep) || interface_coupled.contains(key) {
                            union(&mut parent, u, v);
                        }
                        // Also merge mutual recursion cycles (u -> v and v -> u).
                        if table
                            .direct_deps
                            .get(dep)
                            .is_some_and(|rev| rev.contains(key))
                        {
                            union(&mut parent, u, v);
                        }
                    }
                }
            }
        }
    }

    let mut buckets: BTreeMap<usize, BTreeSet<DeclKey>> = BTreeMap::new();
    for (i, key) in keys.into_iter().enumerate() {
        let root = find(&mut parent, i);
        buckets.entry(root).or_default().insert(key);
    }

    let mut groups: Vec<SwapGroup> = buckets
        .into_values()
        .map(|decls| SwapGroup { decls })
        .collect();
    groups.sort_by(|a, b| a.decls.first().cmp(&b.decls.first()));
    groups
}

/// Builds a hybrid [`CoreProgram`] starting from `good` and splicing in the World-1 declarations
/// listed in `take_from_bad` from `bad` (removing declarations absent from `bad` and inserting
/// declarations newly added in `bad`).
///
/// Returns `None` if the spliced program fails to reseal/typecheck instead of silently falling
/// back to `good`.
#[must_use]
pub fn splice_core_program(
    good: &CoreProgram,
    bad: &CoreProgram,
    take_from_bad: &BTreeSet<DeclKey>,
) -> Option<CoreProgram> {
    if take_from_bad.is_empty() {
        return Some(good.clone());
    }

    good.try_reseal(|out| {
        splice_vec(
            &mut out.structs,
            &bad.structs,
            DeclNamespace::Type,
            take_from_bad,
            |d| d.name.as_str(),
        );
        splice_vec(
            &mut out.enums,
            &bad.enums,
            DeclNamespace::Type,
            take_from_bad,
            |d| d.name.as_str(),
        );
        splice_vec(
            &mut out.consts,
            &bad.consts,
            DeclNamespace::Constant,
            take_from_bad,
            |d| d.name.as_str(),
        );
        splice_vec(
            &mut out.hooks,
            &bad.hooks,
            DeclNamespace::Effect,
            take_from_bad,
            |d| d.name.as_str(),
        );
        splice_vec(
            &mut out.fns,
            &bad.fns,
            DeclNamespace::Value,
            take_from_bad,
            |d| d.name.as_str(),
        );
        splice_vec(
            &mut out.mappings,
            &bad.mappings,
            DeclNamespace::Mapping,
            take_from_bad,
            |d| d.name.as_str(),
        );
        splice_vec(
            &mut out.grammars,
            &bad.grammars,
            DeclNamespace::Grammar,
            take_from_bad,
            |d| d.name.as_str(),
        );
        splice_vec(
            &mut out.machines,
            &bad.machines,
            DeclNamespace::Machine,
            take_from_bad,
            |d| d.name.as_str(),
        );
        splice_vec(
            &mut out.laws,
            &bad.laws,
            DeclNamespace::Law,
            take_from_bad,
            |d| d.name.as_str(),
        );
    })
    .ok()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SpliceCheck {
    Failing,
    Passing,
    InvalidCandidate,
}

fn splice_vec<T: Clone>(
    dst: &mut Vec<T>,
    src: &[T],
    ns: DeclNamespace,
    take_from_bad: &BTreeSet<DeclKey>,
    name_of: impl Fn(&T) -> &str,
) {
    let src_map: BTreeMap<&str, &T> = src.iter().map(|item| (name_of(item), item)).collect();
    let mut kept_names: BTreeSet<String> = BTreeSet::new();
    let mut next = Vec::with_capacity(dst.len());

    for item in dst.iter() {
        let name = name_of(item);
        let key = (ns, name.to_owned());
        if take_from_bad.contains(&key) {
            if let Some(&replacement) = src_map.get(name) {
                next.push(replacement.clone());
                kept_names.insert(name.to_owned());
            }
        } else {
            next.push(item.clone());
            kept_names.insert(name.to_owned());
        }
    }

    for item in src {
        let name = name_of(item);
        let key = (ns, name.to_owned());
        if take_from_bad.contains(&key) && !kept_names.contains(name) {
            next.push(item.clone());
            kept_names.insert(name.to_owned());
        }
    }

    *dst = next;
}

/// Runs 1-shot in-memory semantic bisection between `good` (passing) and `bad` (failing) under
/// `is_failing`.
pub fn bisect_core_regression(
    good: &CoreProgram,
    bad: &CoreProgram,
    mut is_failing: impl FnMut(&CoreProgram) -> bool,
) -> BisectResult {
    let mut eval_count = 0_usize;
    let mut check = |prog: &CoreProgram| -> bool {
        eval_count += 1;
        is_failing(prog)
    };

    if check(good) {
        return BisectResult {
            outcome: BisectOutcome::GoodAlreadyFails,
            culprit_groups: Vec::new(),
            culprit_decls: BTreeSet::new(),
            total_changed_decls: 0,
            eval_count,
        };
    }
    if !check(bad) {
        return BisectResult {
            outcome: BisectOutcome::BadDoesNotFail,
            culprit_groups: Vec::new(),
            culprit_decls: BTreeSet::new(),
            total_changed_decls: 0,
            eval_count,
        };
    }

    let good_table = good.digest_table();
    let bad_table = bad.digest_table();
    let groups = build_swap_groups(&good_table, &bad_table);
    let total_changed_decls: usize = groups.iter().map(|g| g.decls.len()).sum();

    if groups.is_empty() {
        return BisectResult {
            outcome: BisectOutcome::NoWorld1Diff,
            culprit_groups: Vec::new(),
            culprit_decls: BTreeSet::new(),
            total_changed_decls: 0,
            eval_count,
        };
    }

    if groups.len() == 1 {
        let culprit_decls = groups[0].decls.clone();
        return BisectResult {
            outcome: BisectOutcome::IsolatedSingleGroup,
            culprit_groups: groups,
            culprit_decls,
            total_changed_decls,
            eval_count,
        };
    }

    let eval_subset =
        |indices: &[usize], eval: &mut dyn FnMut(&CoreProgram) -> bool| -> SpliceCheck {
            let mut keys = BTreeSet::new();
            for &i in indices {
                keys.extend(groups[i].decls.iter().cloned());
            }
            let Some(spliced) = splice_core_program(good, bad, &keys) else {
                return SpliceCheck::InvalidCandidate;
            };
            if eval(&spliced) {
                SpliceCheck::Failing
            } else {
                SpliceCheck::Passing
            }
        };

    // Fast path: O(log K) binary search over prefix `0..=mid` to find the first group whose
    // inclusion triggers the failure, then verify whether that group alone suffices.
    // Abort directly to `ddmin` if any intermediate prefix fails to reseal.
    let mut lo = 0_usize;
    let mut hi = groups.len() - 1;
    let mut binary_search_aborted = false;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let prefix: Vec<usize> = (0..=mid).collect();
        match eval_subset(&prefix, &mut check) {
            SpliceCheck::Failing => hi = mid,
            SpliceCheck::Passing => lo = mid + 1,
            SpliceCheck::InvalidCandidate => {
                binary_search_aborted = true;
                break;
            }
        }
    }

    if !binary_search_aborted && eval_subset(&[lo], &mut check) == SpliceCheck::Failing {
        let culprit_groups = vec![groups[lo].clone()];
        let culprit_decls = culprit_groups[0].decls.clone();
        return BisectResult {
            outcome: BisectOutcome::IsolatedSingleGroup,
            culprit_groups,
            culprit_decls,
            total_changed_decls,
            eval_count,
        };
    }

    // Fallback: delta debugging (`ddmin`) to isolate the minimal interacting subset of groups.
    // Unresealable candidates are skipped rather than treated as `good`.
    let active = ddmin_groups(groups.len(), |subset| {
        eval_subset(subset, &mut check) == SpliceCheck::Failing
    });

    let culprit_groups: Vec<SwapGroup> = active.iter().map(|&i| groups[i].clone()).collect();
    let mut culprit_decls = BTreeSet::new();
    for g in &culprit_groups {
        culprit_decls.extend(g.decls.iter().cloned());
    }
    let outcome = if culprit_groups.len() == 1 {
        BisectOutcome::IsolatedSingleGroup
    } else {
        BisectOutcome::IsolatedMinimalSubset
    };
    BisectResult {
        outcome,
        culprit_groups,
        culprit_decls,
        total_changed_decls,
        eval_count,
    }
}

fn ddmin_groups(count: usize, mut fails: impl FnMut(&[usize]) -> bool) -> Vec<usize> {
    let mut active: Vec<usize> = (0..count).collect();
    let mut granularity = 2_usize;
    while active.len() >= 2 {
        let chunk_size = active.len().div_ceil(granularity);
        let mut reduced = false;

        for start in (0..active.len()).step_by(chunk_size) {
            let end = (start + chunk_size).min(active.len());
            let chunk = &active[start..end];
            if fails(chunk) {
                active = chunk.to_vec();
                granularity = 2;
                reduced = true;
                break;
            }
        }
        if reduced {
            continue;
        }

        for start in (0..active.len()).step_by(chunk_size) {
            let end = (start + chunk_size).min(active.len());
            let mut complement = Vec::with_capacity(active.len() - (end - start));
            complement.extend_from_slice(&active[..start]);
            complement.extend_from_slice(&active[end..]);
            if !complement.is_empty() && fails(&complement) {
                active = complement;
                granularity = (granularity - 1).max(2);
                reduced = true;
                break;
            }
        }
        if reduced {
            continue;
        }

        if granularity >= active.len() {
            break;
        }
        granularity = (granularity * 2).min(active.len());
    }
    active
}

#[cfg(test)]
mod tests {
    use crate::lang::core_eval::{EvalOutcome, eval_program};
    use crate::lang::elaborate_spec;

    use super::*;

    #[test]
    fn bisects_single_culprit_function_in_logarithmic_evals() {
        let good = elaborate_spec(
            r"
            fn f0(x: Int) -> Int { x + 0 }
            fn f1(x: Int) -> Int { x + 1 }
            fn f2(x: Int) -> Int { x + 2 }
            fn f3(x: Int) -> Int { x + 3 }
            fn f4(x: Int) -> Int { x + 4 }
            fn f5(x: Int) -> Int { x + 5 }
            fn f6(x: Int) -> Int { x + 6 }
            fn f7(x: Int) -> Int { x + 7 }
            test check_all {
                f0(1) + f1(1) + f2(1) + f3(1) + f4(1) + f5(1) + f6(1) + f7(1)
            }
            ",
        )
        .expect("good");

        // All 8 functions edited, but ONLY `f5` breaks the result (the others keep equivalent
        // arithmetic)!
        let bad = elaborate_spec(
            r"
            fn f0(x: Int) -> Int { x + 0 + 0 }
            fn f1(x: Int) -> Int { (x + 1) * 1 }
            fn f2(x: Int) -> Int { (x + 2) * 1 }
            fn f3(x: Int) -> Int { (x + 3) * 1 }
            fn f4(x: Int) -> Int { (x + 4) * 1 }
            fn f5(x: Int) -> Int { x + 999 }
            fn f6(x: Int) -> Int { (x + 6) * 1 }
            fn f7(x: Int) -> Int { (x + 7) * 1 }
            test check_all {
                f0(1) + f1(1) + f2(1) + f3(1) + f4(1) + f5(1) + f6(1) + f7(1)
            }
            ",
        )
        .expect("bad");

        let expected = eval_program(&good);
        let res = bisect_core_regression(&good, &bad, |prog| eval_program(prog) != expected);

        assert_eq!(res.outcome, BisectOutcome::IsolatedSingleGroup);
        assert_eq!(res.total_changed_decls, 8);
        assert_eq!(
            res.culprit_decls,
            BTreeSet::from([(DeclNamespace::Value, "f5".to_owned())])
        );
        // 2 precondition checks + 3 binary search probes + 1 single-group confirmation = 6 evals!
        assert!(
            res.eval_count <= 7,
            "expected O(log K) evaluations, got {}",
            res.eval_count
        );
    }

    #[test]
    fn ddmin_fallback_isolates_minimal_two_function_interacting_regression() {
        let good = elaborate_spec(
            r"
            fn a(x: Int) -> Int { x }
            fn b(x: Int) -> Int { x }
            fn c(x: Int) -> Int { x }
            fn d(x: Int) -> Int { x }
            test pair_bug {
                if (a(1) == 2 && c(1) == 2) { 100 } else { 0 }
            }
            ",
        )
        .expect("good");

        let bad = elaborate_spec(
            r"
            fn a(x: Int) -> Int { x + 1 }
            fn b(x: Int) -> Int { x + 0 }
            fn c(x: Int) -> Int { x + 1 }
            fn d(x: Int) -> Int { x + 0 }
            test pair_bug {
                if (a(1) == 2 && c(1) == 2) { 100 } else { 0 }
            }
            ",
        )
        .expect("bad");

        let expected = eval_program(&good);
        assert_ne!(eval_program(&bad), expected);

        let res = bisect_core_regression(&good, &bad, |prog| {
            matches!(eval_program(prog), out if out != expected)
        });
        assert_eq!(res.outcome, BisectOutcome::IsolatedMinimalSubset);
        assert_eq!(
            res.culprit_decls,
            BTreeSet::from([
                (DeclNamespace::Value, "a".to_owned()),
                (DeclNamespace::Value, "c".to_owned()),
            ])
        );
        assert!(matches!(expected, EvalOutcome::Finished(_)));
    }

    #[test]
    fn splice_core_program_returns_none_instead_of_good_on_invalid_splice() {
        let good = elaborate_spec(
            r"
            fn helper(x: Int) -> Int { x + 1 }
            fn entry(x: Int) -> Int { helper(x) }
            test check { entry(5) }
            ",
        )
        .expect("good");

        // `bad` changes `helper`'s arity AND updates `entry` to pass 2 args.
        // Splicing ONLY `entry` without `helper` cannot typecheck/reseal.
        let bad = elaborate_spec(
            r"
            fn helper(x: Int, y: Int) -> Int { x + y }
            fn entry(x: Int) -> Int { helper(x, 10) }
            test check { entry(5) }
            ",
        )
        .expect("bad");

        let invalid_partial = BTreeSet::from([(DeclNamespace::Value, "entry".to_owned())]);
        assert!(
            splice_core_program(&good, &bad, &invalid_partial).is_none(),
            "invalid partial splice must return None instead of silently cloning good"
        );

        let valid_pair = BTreeSet::from([
            (DeclNamespace::Value, "helper".to_owned()),
            (DeclNamespace::Value, "entry".to_owned()),
        ]);
        let spliced = splice_core_program(&good, &bad, &valid_pair)
            .expect("taking both coupled declarations must reseal");
        assert_eq!(eval_program(&spliced), eval_program(&bad));
    }
}
