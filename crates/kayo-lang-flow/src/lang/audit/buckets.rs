#![forbid(unsafe_code)]
//! Failure buckets: failures with the same phase, subjects, error code and AST head are one
//! failure, represented by its smallest witness.

use std::collections::BTreeMap;
use std::collections::btree_map::Entry;

use serde::{Deserialize, Serialize};

/// Canonical identity of a failure.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct BucketKey {
    /// Phase that failed, such as `elaborate`, `eval` or `compare`.
    pub phase: String,
    /// The two compared subjects in alphabetical order, joined by `|`, or the one that failed.
    pub leg_pair: String,
    /// Refusal or error code without a numeric limit.
    pub error_code: String,
    /// Head constructor or operator of the failing expression.
    pub ast_head: String,
}

impl BucketKey {
    /// Canonical key of a failure in `phase` between `legs`.
    ///
    /// The order of `legs` does not matter.
    /// A numeric limit after the last `:` of `error` is dropped (`fuel-exhausted:3` becomes
    /// `fuel-exhausted`), and `ast` is cut after its head (`Add(1, 2)` becomes `Add`).
    #[must_use]
    pub fn new(phase: &str, legs: (&str, &str), error: &str, ast: &str) -> Self {
        let (a, b) = if legs.0 <= legs.1 { legs } else { (legs.1, legs.0) };
        let error = error.trim();
        let error_code = match error.rsplit_once(':') {
            Some((code, limit)) if limit.trim().parse::<u128>().is_ok() => code,
            _ => error,
        };
        let ast = ast.trim();
        let head = ast.find(|c: char| c.is_whitespace() || "({[<".contains(c));
        Self {
            phase: phase.to_owned(),
            leg_pair: if a == b { a.to_owned() } else { format!("{a}|{b}") },
            error_code: error_code.to_owned(),
            ast_head: match head {
                Some(end) if end > 0 => ast[..end].to_owned(),
                _ => ast.to_owned(),
            },
        }
    }
}

/// All failures that share one [`BucketKey`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FailureBucket {
    /// Shared key.
    pub key: BucketKey,
    /// Number of failures in the bucket.
    pub count: usize,
    /// Shortest witness; the first one in lexicographic order among equally short ones.
    pub witness: String,
}

/// Groups `(key, witness)` failures by key, in key order.
///
/// The result does not depend on the order of `failures`.
#[must_use]
pub fn bucket_failures(
    failures: impl IntoIterator<Item = (BucketKey, String)>,
) -> Vec<FailureBucket> {
    let mut buckets: BTreeMap<BucketKey, (usize, String)> = BTreeMap::new();
    for (key, witness) in failures {
        match buckets.entry(key) {
            Entry::Vacant(slot) => {
                slot.insert((1, witness));
            }
            Entry::Occupied(mut slot) => {
                let (count, best) = slot.get_mut();
                *count += 1;
                if (witness.len(), &witness) < (best.len(), &*best) {
                    *best = witness;
                }
            }
        }
    }
    buckets
        .into_iter()
        .map(|(key, (count, witness))| FailureBucket {
            key,
            count,
            witness,
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn duplicate_failures_collapse_into_one_bucket_with_the_shortest_witness() {
        let failures = (0..100_usize).map(|i| {
            let legs = if i % 2 == 0 {
                ("core-eval", "native")
            } else {
                ("native", "core-eval")
            };
            let key = BucketKey::new(
                "compare",
                legs,
                &format!("fuel-exhausted:{i}"),
                &format!("Add({i}, 1)"),
            );
            (key, "x".repeat(1 + (i + 37) % 100))
        });
        let buckets = bucket_failures(failures.clone());
        let key = BucketKey {
            phase: "compare".to_owned(),
            leg_pair: "core-eval|native".to_owned(),
            error_code: "fuel-exhausted".to_owned(),
            ast_head: "Add".to_owned(),
        };
        let expected = FailureBucket {
            key,
            count: 100,
            witness: "x".to_owned(),
        };
        assert_eq!(buckets, [expected]);
        assert_eq!(bucket_failures(failures.rev()), buckets);
    }

    #[test]
    fn a_difference_in_any_field_separates_failures() {
        let base = || BucketKey::new("eval", ("native", "lean"), "undef:neg_index", "Sub(x, y)");
        assert_eq!(base().error_code, "undef:neg_index");
        let keys = [
            base(),
            BucketKey::new("elaborate", ("native", "lean"), "undef:neg_index", "Sub"),
            BucketKey::new("eval", ("native", "native"), "undef:neg_index", "Sub"),
            BucketKey::new("eval", ("native", "lean"), "undef:other", "Sub"),
            BucketKey::new("eval", ("native", "lean"), "undef:neg_index", "Mul"),
        ];
        assert_eq!(keys[2].leg_pair, "native");
        let buckets = bucket_failures(keys.map(|key| (key, "w".to_owned())));
        assert_eq!(buckets.len(), 5);
        assert!(buckets.iter().all(|b| b.count == 1));
    }

    #[test]
    fn equally_short_witnesses_do_not_depend_on_input_order() {
        let key = || BucketKey::new("eval", ("lean", "lean"), "int-overflow", "Add");
        let forward = bucket_failures(["b", "a"].map(|w| (key(), w.to_owned())));
        let backward = bucket_failures(["a", "b"].map(|w| (key(), w.to_owned())));
        assert_eq!(forward, backward);
        assert_eq!(forward[0].witness, "a");
    }
}
