#![forbid(unsafe_code)]
//! Ammann–Delamaro–Offutt (ICST '14) & Kurtz (FSE '14) mutant subsumption and dominator ranking.
//!
//! Two complementary analyses:
//! 1. **Dynamic Subsumption over the Kill Matrix:** Given non-empty kill sets `K(m)` for killed
//!    mutants, collapses kill-equivalent classes (`K(m1) == K(m2)`) and extracts the minimal
//!    dominator set `D` where no other class `C'` has `K(C') ⊂ K(C)`.
//! 2. **Static Subsumption & Leverage Ranking over Surviving Mutants:** Groups surviving mutants
//!    sharing the same `(owner_scope, operator_family)` and ranks them by static operator hardness
//!    so `--next` surfaces minimal root survivors (`curated-mutations` -> `coverage-lies` dominators
//!    -> reached dominators -> unreached dominators -> subsumed siblings) instead of alphabetical
//!    noise.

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
    /// Number of surviving siblings at the exact same AST site dominated by this root mutant
    /// (zero when every emitted auto-mutant targets a distinct AST node).
    pub subsumes_count: usize,
    /// If statically subsumed at the exact same AST site, the dominating survivor ID.
    pub subsumed_by: Option<String>,
}

/// Complete surviving-mutant ranking & dominator summary.
#[derive(Debug, Clone, Default)]
pub struct SurvivorRanking {
    /// Per-mutant rank info keyed by mutant ID (`<cid>::<tag>` or curated ID).
    pub by_id: BTreeMap<String, SurvivorRankInfo>,
    /// Number of minimal static-dominator root survivors.
    pub surviving_dominators: usize,
    /// Number of statically subsumed surviving siblings.
    pub surviving_subsumed: usize,
}

/// Computes the exact Ammann–Delamaro–Offutt dynamic subsumption dominator counts over a kill
/// matrix (`mutant_id -> non-empty set of killing case IDs`).
///
/// Returns `(dynamic_dominators, dynamic_subsumed)`.
#[must_use]
pub fn compute_dynamic_dominators(
    kill_matrix: &BTreeMap<String, BTreeSet<String>>,
) -> (usize, usize) {
    let mut classes: Vec<(&BTreeSet<String>, usize)> = Vec::new();
    let mut by_set: BTreeMap<&BTreeSet<String>, usize> = BTreeMap::new();
    for ks in kill_matrix.values() {
        if ks.is_empty() {
            continue;
        }
        *by_set.entry(ks).or_default() += 1;
    }
    for (ks, count) in by_set {
        classes.push((ks, count));
    }
    if classes.is_empty() {
        return (0, 0);
    }

    let total_killed: usize = classes.iter().map(|(_, c)| *c).sum();
    let mut dominators = 0usize;
    for (i, (ks_i, _)) in classes.iter().enumerate() {
        let strictly_dominated = classes.iter().enumerate().any(|(j, (ks_j, _))| {
            i != j && ks_j.len() < ks_i.len() && ks_j.is_subset(ks_i)
        });
        if !strictly_dominated {
            dominators += 1;
        }
    }
    let subsumed = total_killed.saturating_sub(dominators);
    (dominators, subsumed)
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
        by_id.insert(
            mid.clone(),
            SurvivorRankInfo {
                tier: 0,
                hardness: 0,
                subsumes_count: 0,
                subsumed_by: None,
            },
        );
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
        by_id.insert(
            s.clone(),
            SurvivorRankInfo {
                tier,
                hardness,
                subsumes_count: 0,
                subsumed_by: None,
            },
        );
        surviving_dominators += 1;
    }

    SurvivorRanking {
        by_id,
        surviving_dominators,
        surviving_subsumed: 0,
    }
}

/// Builds the full Ammann/Kurtz dominator summary combining dynamic kill-matrix dominators and
/// surviving-mutant dominators.
#[must_use]
pub fn build_dominator_summary(
    kill_matrix: &BTreeMap<String, BTreeSet<String>>,
    ranking: &SurvivorRanking,
) -> MutantDominatorSummary {
    let (dynamic_dominators, dynamic_subsumed) = compute_dynamic_dominators(kill_matrix);
    let total_dom = dynamic_dominators + ranking.surviving_dominators;
    let dominator_score_pct_tenths = if total_dom == 0 {
        1000
    } else {
        u32::try_from(
            (dynamic_dominators as u128 * 1000) / (total_dom as u128),
        )
        .unwrap_or(1000)
    };
    MutantDominatorSummary {
        dynamic_dominators,
        dynamic_subsumed,
        surviving_dominators: ranking.surviving_dominators,
        surviving_subsumed: ranking.surviving_subsumed,
        dominator_score_pct_tenths,
    }
}

/// Deterministic gap ordering preserving `(severity, axis, id)` for all non-mutation gaps while
/// ranking `GapSeverity::Mutation` gaps by leverage (`curated` -> `coverage-lies` -> reached auto
/// -> unreached auto, tie-broken by operator hardness, `subsumes_count` desc, `axis`, `id`).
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
) -> (u8, u8, std::cmp::Reverse<usize>, &'a str, &'a str) {
    if let Some(info) = ranking.by_id.get(&gap.id) {
        (
            info.tier,
            info.hardness,
            std::cmp::Reverse(info.subsumes_count),
            gap.axis.as_str(),
            gap.id.as_str(),
        )
    } else {
        let fallback_tier = if gap.axis == "curated-mutations" {
            0
        } else if gap.axis == "coverage-lies" {
            1
        } else {
            2
        };
        (
            fallback_tier,
            1,
            std::cmp::Reverse(0),
            gap.axis.as_str(),
            gap.id.as_str(),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dynamic_dominators_collapse_equivalents_and_strict_supersets() {
        let mut km: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        // m1 killed only by {t1} -> minimal dominator!
        km.insert("m1".into(), ["t1".into()].into_iter().collect());
        // m1_eq killed by {t1} -> kill-equivalent to m1 (subsumed)
        km.insert("m1_eq".into(), ["t1".into()].into_iter().collect());
        // m2 killed by {t1, t2} -> strictly dominated by m1 ({t1} ⊂ {t1, t2})
        km.insert("m2".into(), ["t1".into(), "t2".into()].into_iter().collect());
        // m3 killed only by {t2} -> minimal dominator (incomparable with m1)!
        km.insert("m3".into(), ["t2".into()].into_iter().collect());

        let (dom, sub) = compute_dynamic_dominators(&km);
        assert_eq!(dom, 2, "only {{t1}} and {{t2}} are minimal dominators");
        assert_eq!(sub, 2, "m1_eq and m2 are dynamically subsumed");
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
        // Both distinct AST sites stay independent dominators, with `Lt-to-Gt#2` (hardness 0)
        // ranked ahead of `Eq-to-Ne` (hardness 1) inside tier 1 (`coverage-lies`).
        let lt = &ranking.by_id["spec::fn.cmp.binop-Lt-to-Gt#2"];
        let eq = &ranking.by_id["spec::fn.cmp.binop-Eq-to-Ne"];
        assert_eq!((lt.tier, lt.hardness), (1, 0));
        assert_eq!((eq.tier, eq.hardness), (1, 1));
        assert_eq!(ranking.by_id["spec::fn.dead.binop-Add-to-Sub"].tier, 3);
        assert_eq!(ranking.surviving_dominators, 4);
        assert_eq!(ranking.surviving_subsumed, 0);
    }
}
