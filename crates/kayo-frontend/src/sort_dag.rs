//! Dense `u32`-indexed sort interner and packed bitset subsort DAG.

use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};
use smallvec::SmallVec;

use crate::FrontendError;

/// Dense identifier for an interned K sort.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct SortId(pub u32);

impl SortId {
    /// Returns this sort identifier as a `usize` slice index.
    #[must_use]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Directed acyclic subsort graph with `O(1)` bitset transitive closure queries.
#[derive(Clone, Debug, Default)]
pub struct SortDag {
    names: Vec<String>,
    by_name: FxHashMap<String, SortId>,
    direct_subsorts: Vec<SmallVec<[SortId; 4]>>,
    direct_supersorts: Vec<SmallVec<[SortId; 4]>>,
    words_per_row: usize,
    closure_bits: Vec<u64>,
    closure_ready: bool,
}

impl SortDag {
    /// Creates an empty sort DAG.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Interns a sort name and returns its dense [`SortId`].
    pub fn intern(&mut self, name: &str) -> SortId {
        if let Some(&id) = self.by_name.get(name) {
            return id;
        }
        let id = SortId(usize_to_u32(self.names.len()));
        self.names.push(name.to_owned());
        self.by_name.insert(name.to_owned(), id);
        self.direct_subsorts.push(SmallVec::new());
        self.direct_supersorts.push(SmallVec::new());
        self.closure_ready = false;
        id
    }

    /// Looks up a previously interned sort by name.
    #[must_use]
    pub fn get(&self, name: &str) -> Option<SortId> {
        self.by_name.get(name).copied()
    }

    /// Returns the name of an interned sort.
    #[must_use]
    pub fn name(&self, id: SortId) -> &str {
        &self.names[id.index()]
    }

    /// Returns the total number of interned sorts.
    #[must_use]
    pub fn len(&self) -> usize {
        self.names.len()
    }

    /// Returns `true` when no sorts have been interned.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.names.is_empty()
    }

    /// Iterates over all interned sort IDs in dense order.
    pub fn iter_ids(&self) -> impl Iterator<Item = SortId> {
        (0..self.names.len()).map(|idx| SortId(usize_to_u32(idx)))
    }

    /// Records a direct subsort edge `sub < sup`.
    pub fn add_subsort(&mut self, sub: SortId, sup: SortId) {
        if sub == sup {
            return;
        }
        let subs = &mut self.direct_subsorts[sup.index()];
        if !subs.contains(&sub) {
            subs.push(sub);
        }
        let supersorts = &mut self.direct_supersorts[sub.index()];
        if !supersorts.contains(&sup) {
            supersorts.push(sup);
        }
        self.closure_ready = false;
    }

    /// Returns the direct subsorts of `sup`.
    #[must_use]
    pub fn direct_subsorts(&self, sup: SortId) -> &[SortId] {
        &self.direct_subsorts[sup.index()]
    }

    /// Returns the direct supersorts of `sub`.
    #[must_use]
    pub fn direct_supersorts(&self, sub: SortId) -> &[SortId] {
        &self.direct_supersorts[sub.index()]
    }

    /// Validates acyclicity and builds the packed `Vec<u64>` reflexive-transitive closure.
    ///
    /// # Errors
    /// Returns [`FrontendError::Lowering`] if the subsort relation contains a cycle.
    pub fn compute_closure(&mut self) -> Result<(), FrontendError> {
        let count = self.names.len();
        let words = count.div_ceil(64);
        self.words_per_row = words;
        self.closure_bits.clear();
        self.closure_bits.resize(count * words, 0);

        if count == 0 {
            self.closure_ready = true;
            return Ok(());
        }

        // Kahn topological sort from supersorts to subsorts detects any proper cycle in O(V + E).
        let mut out_degree: Vec<u32> = self
            .direct_supersorts
            .iter()
            .map(|sups| usize_to_u32(sups.len()))
            .collect();
        let mut queue: Vec<SortId> = Vec::with_capacity(count);
        for (idx, &deg) in out_degree.iter().enumerate() {
            if deg == 0 {
                queue.push(SortId(usize_to_u32(idx)));
            }
        }

        let mut head = 0_usize;
        let mut order: Vec<SortId> = Vec::with_capacity(count);
        while head < queue.len() {
            let node = queue[head];
            head += 1;
            order.push(node);
            for &sub in &self.direct_subsorts[node.index()] {
                let deg = &mut out_degree[sub.index()];
                *deg -= 1;
                if *deg == 0 {
                    queue.push(sub);
                }
            }
        }

        if order.len() != count {
            let cycle_sort = out_degree
                .iter()
                .enumerate()
                .find_map(|(idx, &deg)| (deg > 0).then_some(self.names[idx].as_str()))
                .unwrap_or("<unknown>");
            return Err(FrontendError::Lowering(format!(
                "cyclic subsort hierarchy involving sort `{cycle_sort}`"
            )));
        }

        // Propagate supersort bitrows in topological order (supersorts before their subsorts).
        for node in order {
            let row = node.index();
            let row_base = row * words;
            self.closure_bits[row_base + (row >> 6)] |= 1_u64 << (row & 63);
            for &sup in &self.direct_supersorts[row] {
                let sup_base = sup.index() * words;
                for w in 0..words {
                    let bits = self.closure_bits[sup_base + w];
                    self.closure_bits[row_base + w] |= bits;
                }
            }
        }

        self.closure_ready = true;
        Ok(())
    }

    /// Returns `true` iff `sub <= sup` in the reflexive-transitive subsort relation.
    ///
    /// Executes in `O(1)` time as a single bitmask test once [`Self::compute_closure`] has run.
    #[inline]
    #[must_use]
    pub fn is_subsort(&self, sub: SortId, sup: SortId) -> bool {
        if sub == sup {
            return true;
        }
        debug_assert!(
            self.closure_ready,
            "SortDag::compute_closure must be called before subsort queries"
        );
        if !self.closure_ready || self.words_per_row == 0 {
            return false;
        }
        let word_idx = sub.index() * self.words_per_row + (sup.index() >> 6);
        let bit = 1_u64 << (sup.index() & 63);
        (self.closure_bits[word_idx] & bit) != 0
    }

    /// Returns `true` iff `sub < sup` strictly (`sub != sup` and `sub <= sup`).
    #[inline]
    #[must_use]
    pub fn is_strict_subsort(&self, sub: SortId, sup: SortId) -> bool {
        sub != sup && self.is_subsort(sub, sup)
    }

    /// Returns all common supersorts of `a` and `b` using bitset row intersection.
    #[must_use]
    pub fn common_supersorts(&self, a: SortId, b: SortId) -> Vec<SortId> {
        debug_assert!(
            self.closure_ready,
            "SortDag::compute_closure must be called before common_supersorts"
        );
        if !self.closure_ready || self.words_per_row == 0 {
            return Vec::new();
        }
        let mut common = Vec::new();
        let base_a = a.index() * self.words_per_row;
        let base_b = b.index() * self.words_per_row;
        for w in 0..self.words_per_row {
            let mut bits = self.closure_bits[base_a + w] & self.closure_bits[base_b + w];
            while bits != 0 {
                let tz = bits.trailing_zeros();
                let idx = (w << 6) + tz as usize;
                if idx < self.names.len() {
                    common.push(SortId(usize_to_u32(idx)));
                }
                bits &= bits - 1;
            }
        }
        common
    }

    /// Returns the minimal common supersorts (least upper bounds) of `a` and `b`.
    #[must_use]
    pub fn least_upper_bounds(&self, a: SortId, b: SortId) -> SmallVec<[SortId; 2]> {
        if self.is_subsort(a, b) {
            return SmallVec::from_elem(b, 1);
        }
        if self.is_subsort(b, a) {
            return SmallVec::from_elem(a, 1);
        }
        let common = self.common_supersorts(a, b);
        let mut lubs = SmallVec::new();
        for &cand in &common {
            let dominated = common
                .iter()
                .any(|&other| other != cand && self.is_subsort(other, cand));
            if !dominated {
                lubs.push(cand);
            }
        }
        lubs
    }

    /// Returns the unique least upper bound of `a` and `b`, if one exists.
    #[must_use]
    pub fn least_upper_bound(&self, a: SortId, b: SortId) -> Option<SortId> {
        let lubs = self.least_upper_bounds(a, b);
        (lubs.len() == 1).then(|| lubs[0])
    }
}

fn usize_to_u32(val: usize) -> u32 {
    u32::try_from(val).expect("sort index fits in u32")
}

#[cfg(test)]
mod tests {
    use super::SortDag;

    #[test]
    fn transitive_closure_and_diamond_lub() {
        let mut dag = SortDag::new();
        let nat = dag.intern("Nat");
        let int = dag.intern("Int");
        let bool_s = dag.intern("Bool");
        let val = dag.intern("Val");
        let exp = dag.intern("Exp");
        let kitem = dag.intern("KItem");

        // Diamond: Nat < Int < Val < KItem, Int < Exp < KItem, Bool < Val, Bool < Exp
        dag.add_subsort(nat, int);
        dag.add_subsort(int, val);
        dag.add_subsort(int, exp);
        dag.add_subsort(bool_s, val);
        dag.add_subsort(bool_s, exp);
        dag.add_subsort(val, kitem);
        dag.add_subsort(exp, kitem);

        dag.compute_closure().expect("acyclic DAG should close");

        assert!(dag.is_subsort(nat, nat));
        assert!(dag.is_subsort(nat, int));
        assert!(dag.is_subsort(nat, val));
        assert!(dag.is_subsort(nat, exp));
        assert!(dag.is_subsort(nat, kitem));
        assert!(!dag.is_subsort(kitem, nat));
        assert!(!dag.is_subsort(int, bool_s));

        assert_eq!(dag.least_upper_bound(nat, int), Some(int));
        assert_eq!(dag.least_upper_bound(val, exp), Some(kitem));

        let lubs = dag.least_upper_bounds(int, bool_s);
        assert_eq!(lubs.len(), 2);
        assert!(lubs.contains(&val));
        assert!(lubs.contains(&exp));
        assert_eq!(dag.least_upper_bound(int, bool_s), None);
    }

    #[test]
    fn detects_subsort_cycle() {
        let mut dag = SortDag::new();
        let a = dag.intern("A");
        let b = dag.intern("B");
        let c = dag.intern("C");
        dag.add_subsort(a, b);
        dag.add_subsort(b, c);
        dag.add_subsort(c, a);

        let err = dag
            .compute_closure()
            .expect_err("cycle must fail closure");
        assert!(err.to_string().contains("cyclic subsort"));
    }

    #[test]
    fn handles_more_than_64_sorts_across_bitwords() {
        let mut dag = SortDag::new();
        let mut ids = Vec::new();
        for i in 0..130 {
            ids.push(dag.intern(&format!("S{i}")));
        }
        for pair in ids.windows(2) {
            dag.add_subsort(pair[0], pair[1]);
        }
        dag.compute_closure().expect("long chain closes");
        assert!(dag.is_subsort(ids[0], ids[129]));
        assert!(dag.is_subsort(ids[63], ids[64]));
        assert!(!dag.is_subsort(ids[64], ids[63]));
    }
}
