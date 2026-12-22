//! Content-defined shard chunking (`COH2 H9`).
//!
//! Independent units are ordered by their canonical BLAKE3 digest, never by source position.
//! A unit ends a piece when the low `boundary_bits` bits of a second digest lane are zero, so
//! whether a cut follows a unit depends only on that unit's own content.
//! Adding or removing one unit therefore changes only the piece that receives it, or splits that
//! piece in two when the unit is itself a cut: at most two shards change, instead of every later
//! shard as with source-order packing.
//!
//! A piece above the maximum size is halved at its size median, recursively, so it stays
//! deterministic and within bounds; an edit inside such a piece changes only the shards of that
//! piece (two while the piece stays within twice the maximum).
//! There is no forward merging of small pieces: merging makes a cut depend on the sizes of earlier
//! pieces and lets one insertion shift several shards. The expected piece length is
//! `2^boundary_bits` units and a unit is never split, which bounds shards from below.

/// Shard size bounds and the expected piece length in units (`2^boundary_bits`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct CdcBounds {
    /// Largest number of theorems in a shard of more than one unit.
    pub max_theorems: usize,
    /// Largest number of body lines in a shard of more than one unit.
    pub max_lines: usize,
    /// Number of zero low bits of the boundary lane that make a unit end a piece.
    pub boundary_bits: u32,
}

/// One unit to place: its content digest and size.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct CdcUnit {
    pub digest: [u8; 32],
    pub theorems: usize,
    pub lines: usize,
}

const UNIT_CONTEXT: &str = "kayo/v2/LeanShardUnit/1";

/// Canonical digest of the Lean source of one unit.
pub(super) fn unit_digest(body: &str) -> [u8; 32] {
    *blake3::Hasher::new_derive_key(UNIT_CONTEXT)
        .update(body.as_bytes())
        .finalize()
        .as_bytes()
}

/// Whether a cut follows the unit with this digest.
fn is_cut(digest: &[u8; 32], bits: u32) -> bool {
    let mut lane = [0u8; 8];
    lane.copy_from_slice(&digest[24..32]);
    u64::from_le_bytes(lane).trailing_zeros() >= bits
}

fn size(units: &[CdcUnit], piece: &[usize]) -> (usize, usize) {
    piece.iter().fold((0, 0), |(t, l), &i| {
        (t + units[i].theorems, l + units[i].lines)
    })
}

fn fits(bounds: &CdcBounds, (theorems, lines): (usize, usize)) -> bool {
    theorems <= bounds.max_theorems && lines <= bounds.max_lines
}

/// Weight of one unit, normalizing theorems and lines to their bounds.
fn weight(bounds: &CdcBounds, unit: &CdcUnit) -> usize {
    unit.theorems * bounds.max_lines + unit.lines * bounds.max_theorems
}

/// Halve `piece` at its size median until every part fits.
fn halve(units: &[CdcUnit], piece: &[usize], bounds: &CdcBounds, out: &mut Vec<Vec<usize>>) {
    if piece.len() < 2 || fits(bounds, size(units, piece)) {
        out.push(piece.to_vec());
        return;
    }
    let total: usize = piece.iter().map(|&i| weight(bounds, &units[i])).sum();
    let mut prefix = 0;
    let mut at = piece.len() - 1;
    for (pos, &i) in piece.iter().enumerate().take(piece.len() - 1) {
        prefix += weight(bounds, &units[i]);
        if 2 * prefix >= total {
            at = pos + 1;
            break;
        }
    }
    halve(units, &piece[..at], bounds, out);
    halve(units, &piece[at..], bounds, out);
}

/// Digest-ordered pieces delimited by unit-local cuts.
fn natural_pieces(units: &[CdcUnit], bits: u32) -> Vec<Vec<usize>> {
    let mut order: Vec<usize> = (0..units.len()).collect();
    order.sort_by(|&a, &b| units[a].digest.cmp(&units[b].digest).then(a.cmp(&b)));
    let mut pieces = Vec::new();
    let mut current = Vec::new();
    for i in order {
        current.push(i);
        if is_cut(&units[i].digest, bits) {
            pieces.push(std::mem::take(&mut current));
        }
    }
    if !current.is_empty() {
        pieces.push(current);
    }
    pieces
}

/// Partition `units` into shards of indices, each listed in digest order.
///
/// Shards appear in digest order of their first unit.
/// A single unit larger than the maximum forms its own shard.
pub(super) fn cdc_shard_units(units: &[CdcUnit], bounds: &CdcBounds) -> Vec<Vec<usize>> {
    let mut shards = Vec::new();
    for piece in natural_pieces(units, bounds.boundary_bits) {
        halve(units, &piece, bounds, &mut shards);
    }
    shards
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;
    use std::fmt::Write as _;

    const BOUNDS: CdcBounds = CdcBounds {
        max_theorems: 40,
        max_lines: 400,
        boundary_bits: 2,
    };

    fn body(id: usize) -> String {
        let theorems = 1 + id % 4;
        (0..theorems).fold(String::new(), |mut out, k| {
            let _ = write!(out, "\ntheorem eq_{id}_{k} : f{id} {k} = {k} := rfl\n");
            out
        })
    }

    fn cdc_unit(body: &str) -> CdcUnit {
        CdcUnit {
            digest: unit_digest(body),
            theorems: body.matches("\ntheorem ").count(),
            lines: body.lines().count(),
        }
    }

    fn cdc_bodies(bodies: &[String]) -> Vec<String> {
        let units: Vec<CdcUnit> = bodies.iter().map(|b| cdc_unit(b)).collect();
        cdc_shard_units(&units, &BOUNDS)
            .into_iter()
            .map(|shard| shard.iter().map(|&i| bodies[i].as_str()).collect())
            .collect()
    }

    /// Source-order packing with `SHARD_THEOREMS = 40` that CDC replaces.
    fn source_order_bodies(bodies: &[String]) -> Vec<String> {
        let mut shards: Vec<(String, usize)> = Vec::new();
        for body in bodies {
            let theorems = body.matches("\ntheorem ").count();
            match shards.last_mut() {
                Some((shard, count)) if *count + theorems <= 40 => {
                    shard.push_str(body);
                    *count += theorems;
                }
                _ => shards.push((body.clone(), theorems)),
            }
        }
        shards.into_iter().map(|(shard, _)| shard).collect()
    }

    fn perturbed(before: &[String], after: &[String]) -> usize {
        let old: BTreeSet<&String> = before.iter().collect();
        after.iter().filter(|shard| !old.contains(shard)).count()
    }

    #[test]
    fn inserting_one_unit_into_200_perturbs_at_most_two_shards() {
        let base: Vec<String> = (0..200).map(body).collect();
        let before = cdc_bodies(&base);
        assert!(before.len() > 5, "{} shards", before.len());
        let mut worst = 0;
        let mut source_order_total = 0;
        let source_before = source_order_bodies(&base);
        for extra in 0..512 {
            let inserted = body(1000 + extra);
            for position in [0, 100, 200] {
                let mut edited = base.clone();
                edited.insert(position, inserted.clone());
                let after = cdc_bodies(&edited);
                let changed = perturbed(&before, &after);
                worst = worst.max(changed);
                assert!(
                    changed <= 2,
                    "insert #{extra} at {position}: {changed} shards changed"
                );
                let removed = before.iter().filter(|s| !after.contains(s)).count();
                assert!(
                    removed <= 2,
                    "insert #{extra} at {position}: {removed} removed"
                );
                if position == 0 {
                    source_order_total += perturbed(&source_before, &source_order_bodies(&edited));
                }
            }
        }
        assert!(worst >= 1);
        assert!(
            source_order_total > 512 * source_before.len() / 2,
            "source-order packing shifts later shards: {source_order_total}"
        );
    }

    #[test]
    fn deleting_any_one_unit_perturbs_at_most_two_shards() {
        let base: Vec<String> = (0..200).map(body).collect();
        let before = cdc_bodies(&base);
        for removed in 0..base.len() {
            let mut edited = base.clone();
            edited.remove(removed);
            let after = cdc_bodies(&edited);
            assert!(perturbed(&before, &after) <= 2, "delete {removed}");
            assert!(perturbed(&after, &before) <= 2, "delete {removed}");
        }
    }

    #[test]
    fn shards_are_deterministic_bounded_and_complete() {
        let bodies: Vec<String> = (0..200).map(body).collect();
        let units: Vec<CdcUnit> = bodies.iter().map(|b| cdc_unit(b)).collect();
        let shards = cdc_shard_units(&units, &BOUNDS);
        let mut seen: Vec<usize> = shards.iter().flatten().copied().collect();
        seen.sort_unstable();
        assert_eq!(seen, (0..200).collect::<Vec<_>>());
        for shard in &shards {
            let (t, l) = size(&units, shard);
            assert!(
                shard.len() == 1 || fits(&BOUNDS, (t, l)),
                "{t} theorems, {l} lines"
            );
        }
        let mut reversed = bodies.clone();
        reversed.reverse();
        let mut a = cdc_bodies(&bodies);
        let mut b = cdc_bodies(&reversed);
        a.sort();
        b.sort();
        assert_eq!(a, b, "shards depend on content, never on source order");
    }

    #[test]
    fn oversized_unit_stands_alone() {
        let big = CdcUnit {
            digest: unit_digest("big"),
            theorems: 100,
            lines: 1000,
        };
        let small = CdcUnit {
            digest: unit_digest("small"),
            theorems: 1,
            lines: 2,
        };
        let shards = cdc_shard_units(&[big, small], &BOUNDS);
        assert!(shards.iter().any(|s| s == &[0]));
    }
}
