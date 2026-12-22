#![forbid(unsafe_code)]
//! Ammann–Delamaro–Offutt (ICST '14) & Kurtz (FSE '14) mutant subsumption and dominator ranking.
//!
//! Two complementary analyses:
//! 1. **Sound Dynamic Subsumption over Partial/Complete Kill Matrices:** Given non-empty kill
//!    sets `K_obs(m)` for killed mutants and the subset `complete` whose entire in-cone candidate
//!    set was evaluated (`K_obs(m) == K(m)`):
//!    - Complete mutants with identical `K(m)` collapse into one kill-equivalent class.
//!    - A mutant `m_j` strictly dominates `m_i` ONLY when `m_j ∈ complete` and
//!      `K(m_j) ⊂ K_obs(m_i)` (since `K_obs(m_i) ⊆ K(m_i)`, this guarantees `K(m_j) ⊂ K(m_i)`!).
//!    - Incomplete mutants NEVER falsely claim dominance or collapse into equivalence classes.
//! 2. **Surviving-Mutant Leverage Ranking:** Ranks every distinct surviving mutant (`curated` ->
//!    `coverage-lies` -> reached auto -> unreached auto, tie-broken by operator hardness) without
//!    falsely collapsing distinct AST sites.

use std::collections::{BTreeMap, BTreeSet};

use crate::lang::hillclimb::MutantDominatorSummary;

/// Static classification & leverage priority for one surviving mutant.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SurvivorRankInfo {
    /// Leverage tier within `GapSeverity::Mutation` (lower = higher priority in `--next`):
    /// - `0`: curated spec misunderstanding (`MUTATIONS.toml`)
    /// - `1`: reached "coverage lie" auto-mutant
    /// - `2`: reached auto-mutant
    /// - `3`: unreached auto-mutant
    pub tier: u8,
    /// Operator-level hardness tie-breaker within a tier (`0` = subtlest boundary/guard/prec,
    /// `1` = binary op swap / quantifier flip, `2` = wide drop/bool flip).
    pub hardness: u8,
}

/// Complete surviving-mutant ranking summary.
#[derive(Debug, Clone, Default)]
pub struct SurvivorRanking {
    /// Per-mutant rank info keyed by mutant ID (`<cid>::<tag>` or curated ID).
    pub by_id: BTreeMap<String, SurvivorRankInfo>,
    /// Number of surviving root mutants.
    pub surviving_dominators: usize,
}

/// Computes sound dynamic subsumption dominator counts and greedy minimal killing suite size
/// over a kill matrix (`mutant_id -> non-empty set of killing case IDs`) with explicit
/// completeness tracking (`complete_mutants`: IDs whose full in-cone candidate set was evaluated).
///
/// Returns `(dynamic_dominators, dynamic_subsumed, minimal_killing_suite_size, complete_count)`.
#[must_use]
pub fn compute_dynamic_dominators(
    kill_matrix: &BTreeMap<String, BTreeSet<String>>,
    complete_mutants: &BTreeSet<String>,
) -> (usize, usize, usize, usize) {
    // 1. Complete mutants with identical exact kill sets collapse into one equivalence class;
    //    incomplete mutants stay individual entries that can be dominated by a complete mutant
    //    (when `K_complete ⊂ K_obs`) but never dominate or merge with another mutant.
    struct Node<'a> {
        killers: &'a BTreeSet<String>,
        count: usize,
        complete: bool,
    }

    let mut complete_classes: BTreeMap<&BTreeSet<String>, usize> = BTreeMap::new();
    let mut nodes: Vec<Node<'_>> = Vec::new();
    let mut complete_count = 0usize;

    for (mid, ks) in kill_matrix {
        if ks.is_empty() {
            continue;
        }
        if complete_mutants.contains(mid) {
            complete_count += 1;
            *complete_classes.entry(ks).or_default() += 1;
        } else {
            nodes.push(Node {
                killers: ks,
                count: 1,
                complete: false,
            });
        }
    }
    for (ks, count) in complete_classes {
        nodes.push(Node {
            killers: ks,
            count,
            complete: true,
        });
    }
    if nodes.is_empty() {
        return (0, 0, 0, 0);
    }

    let total_killed: usize = nodes.iter().map(|n| n.count).sum();
    let mut dominator_sets: Vec<&BTreeSet<String>> = Vec::new();
    for (i, ni) in nodes.iter().enumerate() {
        // Only a COMPLETE mutant `j` can soundly prove `K(j) ⊂ K(i)` (or `K(j) ⊆ K_obs(i) ⊆ K(i)`).
        // When `ni` is incomplete and `nj` is complete with `nj.killers == ni.killers`, `nj` also
        // proves `K(j) = K_obs(i) ⊆ K(i)`, so `nj` dominates `ni`!
        let dominated = nodes.iter().enumerate().any(|(j, nj)| {
            i != j
                && nj.complete
                && ((nj.killers.len() < ni.killers.len() && nj.killers.is_subset(ni.killers))
                    || (!ni.complete && nj.killers == ni.killers))
        });
        if !dominated {
            dominator_sets.push(ni.killers);
        }
    }

    let dominators = dominator_sets.len();
    let subsumed = total_killed.saturating_sub(dominators);
    let suite_size = greedy_set_cover_size(&dominator_sets);
    (dominators, subsumed, suite_size, complete_count)
}

/// Deterministic greedy set cover size over non-empty corpus-based dominator killer sets
/// (synthetic `<static-check:...>` witnesses require 0 corpus test cases and are excluded).
fn greedy_set_cover_size(sets: &[&BTreeSet<String>]) -> usize {
    let mut uncovered: Vec<usize> = sets
        .iter()
        .enumerate()
        .filter(|(_, s)| s.iter().any(|c| !c.starts_with("<static-check:")))
        .map(|(i, _)| i)
        .collect();
    if uncovered.is_empty() {
        return 0;
    }
    let mut picked = 0usize;
    while !uncovered.is_empty() {
        let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
        for &idx in &uncovered {
            for case_id in sets[idx] {
                if !case_id.starts_with("<static-check:") {
                    *counts.entry(case_id.as_str()).or_default() += 1;
                }
            }
        }
        let Some((&best_case, _)) = counts
            .iter()
            .max_by(|(ka, ca), (kb, cb)| ca.cmp(cb).then_with(|| kb.cmp(ka)))
        else {
            break;
        };
        picked += 1;
        uncovered.retain(|&idx| !sets[idx].contains(best_case));
    }
    picked
}

/// Computes static operator hardness for a mutant tag (lower = subtler / higher-leverage fault).
///
/// Strips `distinguish_mutants` `#<N>` suffixes and `[narrowing|widening|ast-changing]` tags
/// before matching leaf operations. Does NOT collapse distinct AST sites in the same function.
fn classify_mutant_hardness(full_id: &str) -> u8 {
    let tag = full_id.split_once("::").map_or(full_id, |(_, m)| m);
    let no_bracket = tag.split('[').next().unwrap_or(tag).trim();
    let clean = no_bracket.split('#').next().unwrap_or(no_bracket).trim();

    if clean.starts_with("grammar.") {
        let op = clean.split('.').nth(3).unwrap_or("");
        return if op.starts_with("prec-swap") || op.starts_with("assoc-flip") {
            0
        } else if op.starts_with("trailing-drop") || op.starts_with("ebnf-flip") {
            1
        } else {
            2
        };
    }

    let leaf = clean.rsplit_once('.').map_or(clean, |(_, l)| l);
    if leaf.starts_with("drop-requires")
        || leaf == "bump"
        || leaf == "swap-if"
        || leaf == "swap-state-if"
        || leaf.starts_with("binop-Lt-")
        || leaf.starts_with("binop-Le-")
        || leaf.starts_with("binop-Gt-")
        || leaf.starts_with("binop-Ge-")
    {
        0
    } else if leaf.starts_with("binop-") {
        1
    } else {
        2
    }
}

/// Computes leverage ranking over surviving curated + auto mutants without falsely collapsing
/// distinct AST sites (every distinct surviving mutant stays an independent dominator).
#[must_use]
pub fn rank_surviving_mutants(
    curated_survived: &[String],
    auto_survived: &[String],
    coverage_lies: &[String],
    unreached: &[String],
) -> SurvivorRanking {
    let lie_set: BTreeSet<&str> = coverage_lies.iter().map(String::as_str).collect();
    let unreached_set: BTreeSet<&str> = unreached.iter().map(String::as_str).collect();

    let mut by_id = BTreeMap::new();
    let mut surviving_dominators = 0usize;

    for mid in curated_survived {
        by_id.insert(mid.clone(), SurvivorRankInfo { tier: 0, hardness: 0 });
        surviving_dominators += 1;
    }

    for s in auto_survived {
        let hardness = classify_mutant_hardness(s);
        let tier = if lie_set.contains(s.as_str()) {
            1
        } else if unreached_set.contains(s.as_str()) {
            3
        } else {
            2
        };
        by_id.insert(s.clone(), SurvivorRankInfo { tier, hardness });
        surviving_dominators += 1;
    }

    SurvivorRanking {
        by_id,
        surviving_dominators,
    }
}

/// Kill matrix (`mutant -> killing case IDs`) and complete-mutant set recorded in `report`.
#[must_use]
pub fn kill_matrix_of(
    report: &crate::lang::hillclimb::MutationKillReport,
) -> (BTreeMap<String, BTreeSet<String>>, BTreeSet<String>) {
    let matrix = report
        .killed_by_all
        .iter()
        .map(|(m, ks)| (m.clone(), ks.iter().cloned().collect()))
        .collect();
    (matrix, report.complete_kill_matrix_tags.clone())
}

/// Surviving mutant IDs in leverage order (`tier`, then `hardness`, then ID).
#[must_use]
pub fn leverage_ordered_survivors(ranking: &SurvivorRanking) -> Vec<&str> {
    let mut ids: Vec<(&SurvivorRankInfo, &str)> = ranking
        .by_id
        .iter()
        .map(|(id, info)| (info, id.as_str()))
        .collect();
    ids.sort_by_key(|(info, id)| (info.tier, info.hardness, *id));
    ids.into_iter().map(|(_, id)| id).collect()
}

/// Builds the full Ammann/Kurtz dominator summary combining sound dynamic kill-matrix dominators
/// and surviving-mutant dominators with strictly monotonic orthogonal metrics.
#[must_use]
pub fn build_dominator_summary(
    kill_matrix: &BTreeMap<String, BTreeSet<String>>,
    complete_mutants: &BTreeSet<String>,
    ranking: &SurvivorRanking,
) -> MutantDominatorSummary {
    let (dynamic_dominators, dynamic_subsumed, minimal_killing_suite_size, complete_matrix_mutants) =
        compute_dynamic_dominators(kill_matrix, complete_mutants);
    let total_killed = dynamic_dominators + dynamic_subsumed;
    MutantDominatorSummary {
        dynamic_dominators,
        dynamic_subsumed,
        minimal_killing_suite_size,
        surviving_dominators: ranking.surviving_dominators,
        total_killed,
        complete_matrix_mutants,
    }
}

/// Deterministic gap ordering preserving `(severity, axis, id)` for all non-mutation gaps while
/// ranking `GapSeverity::Mutation` gaps by leverage (`curated` -> `coverage-lies` -> reached auto
/// -> unreached auto, tie-broken by operator hardness, `axis`, `id`).
pub fn sort_gaps_with_dominators(gaps: &mut [super::GapItem], ranking: &SurvivorRanking) {
    gaps.sort_by(|a, b| {
        a.severity.cmp(&b.severity).then_with(|| {
            if a.severity == super::GapSeverity::Mutation {
                let ka = mutation_gap_key(a, ranking);
                let kb = mutation_gap_key(b, ranking);
                ka.cmp(&kb)
            } else {
                a.axis.cmp(&b.axis).then_with(|| a.id.cmp(&b.id))
            }
        })
    });
}

fn mutation_gap_key<'a>(
    gap: &'a super::GapItem,
    ranking: &SurvivorRanking,
) -> (u8, u8, &'a str, &'a str) {
    if let Some(info) = ranking.by_id.get(&gap.id) {
        (info.tier, info.hardness, gap.axis.as_str(), gap.id.as_str())
    } else {
        let fallback_tier = if gap.axis == "curated-mutations" {
            0
        } else if gap.axis == "coverage-lies" {
            1
        } else {
            2
        };
        (fallback_tier, 1, gap.axis.as_str(), gap.id.as_str())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dynamic_dominators_collapse_complete_equivalents_and_strict_supersets() {
        let mut km: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        km.insert("m1".into(), ["t1".into()].into_iter().collect());
        km.insert("m1_eq".into(), ["t1".into()].into_iter().collect());
        km.insert("m2".into(), ["t1".into(), "t2".into()].into_iter().collect());
        km.insert("m3".into(), ["t2".into()].into_iter().collect());
        let complete: BTreeSet<String> = km.keys().cloned().collect();

        let (dom, sub, suite, comp) = compute_dynamic_dominators(&km, &complete);
        assert_eq!(dom, 2, "only {{t1}} and {{t2}} are minimal dominators");
        assert_eq!(sub, 2, "m1_eq and m2 are dynamically subsumed");
        assert_eq!(suite, 2, "t1 and t2 are both needed to cover minimal dominators");
        assert_eq!(comp, 4);
    }

    #[test]
    fn incomplete_mutant_never_falsely_dominates_or_collapses() {
        let mut km: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        // m1 is incomplete (stopped early after finding t1, might also be killed by t2).
        km.insert("m1".into(), ["t1".into()].into_iter().collect());
        km.insert("m2".into(), ["t1".into(), "t2".into()].into_iter().collect());
        km.insert("m3".into(), ["t1".into()].into_iter().collect());
        let empty_complete: BTreeSet<String> = BTreeSet::new();

        let (dom, sub, _, comp) = compute_dynamic_dominators(&km, &empty_complete);
        assert_eq!(dom, 3, "incomplete mutants must never falsely dominate or merge");
        assert_eq!(sub, 0);
        assert_eq!(comp, 0);

        // Once m1 is proved complete, K(m1) = {t1} ⊆ K_obs(m2) ⊆ K(m2) and K(m1) ⊆ K_obs(m3),
        // so m1 soundly dominates BOTH m2 and m3 even while m2/m3 remain incomplete!
        let m1_complete: BTreeSet<String> = ["m1".into()].into_iter().collect();
        let (dom2, sub2, suite2, comp2) = compute_dynamic_dominators(&km, &m1_complete);
        assert_eq!(dom2, 1);
        assert_eq!(sub2, 2);
        assert_eq!(suite2, 1);
        assert_eq!(comp2, 1);
    }

    #[test]
    fn killing_a_survivor_is_strictly_monotonic_in_summary_metrics() {
        let mut km: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        km.insert("m1".into(), ["t1".into()].into_iter().collect());
        let complete: BTreeSet<String> = ["m1".into()].into_iter().collect();
        let before_rank = rank_surviving_mutants(&[], &["m2".into()], &[], &[]);
        let before = build_dominator_summary(&km, &complete, &before_rank);

        // Killing m2 (even if subsumed by m1) strictly improves surviving_dominators and total_killed.
        km.insert("m2".into(), ["t1".into(), "t2".into()].into_iter().collect());
        let after_rank = rank_surviving_mutants(&[], &[], &[], &[]);
        let after = build_dominator_summary(&km, &complete, &after_rank);
        assert!(after.surviving_dominators < before.surviving_dominators);
        assert!(after.total_killed > before.total_killed);
    }

    #[test]
    fn static_survivor_ranking_prioritizes_curated_then_coverage_lies_without_collapsing_sites() {
        let curated = vec!["curated-off-by-one".to_owned()];
        let auto = vec![
            "spec::fn.cmp.binop-Eq-to-Ne".to_owned(),
            "spec::fn.cmp.binop-Lt-to-Gt#2".to_owned(),
            "spec::fn.dead.binop-Add-to-Sub".to_owned(),
        ];
        let lies = vec![
            "spec::fn.cmp.binop-Eq-to-Ne".to_owned(),
            "spec::fn.cmp.binop-Lt-to-Gt#2".to_owned(),
        ];
        let unreached = vec!["spec::fn.dead.binop-Add-to-Sub".to_owned()];

        let ranking = rank_surviving_mutants(&curated, &auto, &lies, &unreached);
        assert_eq!(ranking.by_id["curated-off-by-one"].tier, 0);
        let lt = &ranking.by_id["spec::fn.cmp.binop-Lt-to-Gt#2"];
        let eq = &ranking.by_id["spec::fn.cmp.binop-Eq-to-Ne"];
        assert_eq!((lt.tier, lt.hardness), (1, 0));
        assert_eq!((eq.tier, eq.hardness), (1, 1));
        assert_eq!(ranking.by_id["spec::fn.dead.binop-Add-to-Sub"].tier, 3);
        assert_eq!(ranking.surviving_dominators, 4);
    }
}
