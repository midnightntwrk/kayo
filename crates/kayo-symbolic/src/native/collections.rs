//! Persistent copy-on-write B-tree collections for `BuiltinMap` and `BuiltinSet`.
//!
//! Preserves strict symbolic soundness (`C-01`):
//! - Unvalidated or symbolic-keyed collections stay in `Raw` (`validated_distinct = false`).
//! - Validated canonical collections live in a branching-factor-16 persistent B-tree (`Tree`)
//!   with O(log N) path-copying insert/update/remove/lookup, O(1) cached `len`, `all_flags`,
//!   `any_flags`, and shape-independent `monoid_hash`.
//! - Any raw rebuild or substitution produces `Raw`, forcing duplicate-key validation before
//!   entering the O(log N) fast path so colliding keys collapse to `\bottom`.

use std::cmp::Ordering;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

use rustc_hash::FxHasher;
use smallvec::SmallVec;

use crate::native::term::{Term, TermFlags, cmp_term};

const MAX_KEYS: usize = 16;
const MIN_KEYS: usize = MAX_KEYS / 2;

const INHERITED_ALL_MASK: u32 = TermFlags::IS_GROUND.bits()
    | TermFlags::IS_CONSTRUCTOR_LIKE.bits()
    | TermFlags::IS_EVALUATED.bits()
    | TermFlags::IS_CEIL_FREE.bits();

const INHERITED_ANY_MASK: u32 = TermFlags::CONTAINS_OVERLOADED.bits()
    | TermFlags::HAS_BUILTIN_COLLECTION.bits()
    | TermFlags::MAY_CONTAIN_HELD_INVALID_DV.bits();

#[inline]
fn mix64(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

#[inline]
fn entry_hash(k: &Term, v: &Term) -> u64 {
    let mut h = FxHasher::default();
    k.cached_hash().hash(&mut h);
    v.cached_hash().hash(&mut h);
    mix64(h.finish())
}

#[inline]
fn elem_hash(e: &Term) -> u64 {
    mix64(e.cached_hash() ^ 0x517c_c1b7_2722_0a95)
}

#[inline]
fn pair_all_flags(k: &Term, v: &Term) -> u32 {
    k.flags().bits() & v.flags().bits() & INHERITED_ALL_MASK
}

#[inline]
fn pair_any_flags(k: &Term, v: &Term) -> u32 {
    (k.flags().bits() | v.flags().bits()) & INHERITED_ANY_MASK
}

/// Summary metadata cached on every persistent B-tree node for O(1) `Term` construction.
#[derive(Clone, Copy, Debug)]
struct NodeMeta {
    len: usize,
    monoid_hash: u64,
    all_flags: u32,
    any_flags: u32,
    has_bottom: bool,
}

impl NodeMeta {
    const EMPTY: Self = Self {
        len: 0,
        monoid_hash: 0,
        all_flags: INHERITED_ALL_MASK,
        any_flags: 0,
        has_bottom: false,
    };

    #[inline]
    fn from_map_slice(entries: &[(Term, Term)]) -> Self {
        let mut meta = Self::EMPTY;
        meta.len = entries.len();
        for (k, v) in entries {
            meta.monoid_hash = meta.monoid_hash.wrapping_add(entry_hash(k, v));
            meta.all_flags &= pair_all_flags(k, v);
            meta.any_flags |= pair_any_flags(k, v);
            if matches!(k.kind(), crate::native::term::TermKind::Bottom { .. })
                || matches!(v.kind(), crate::native::term::TermKind::Bottom { .. })
            {
                meta.has_bottom = true;
            }
        }
        meta
    }

    #[inline]
    fn from_set_slice(elems: &[Term]) -> Self {
        let mut meta = Self::EMPTY;
        meta.len = elems.len();
        for e in elems {
            meta.monoid_hash = meta.monoid_hash.wrapping_add(elem_hash(e));
            meta.all_flags &= e.flags().bits() & INHERITED_ALL_MASK;
            meta.any_flags |= e.flags().bits() & INHERITED_ANY_MASK;
            if matches!(e.kind(), crate::native::term::TermKind::Bottom { .. }) {
                meta.has_bottom = true;
            }
        }
        meta
    }

    #[inline]
    fn combine(self, other: Self) -> Self {
        Self {
            len: self.len + other.len,
            monoid_hash: self.monoid_hash.wrapping_add(other.monoid_hash),
            all_flags: self.all_flags & other.all_flags,
            any_flags: self.any_flags | other.any_flags,
            has_bottom: self.has_bottom || other.has_bottom,
        }
    }
}

#[derive(Clone, Debug)]
enum MapNode {
    Leaf {
        meta: NodeMeta,
        entries: SmallVec<[(Term, Term); MAX_KEYS]>,
    },
    Internal {
        meta: NodeMeta,
        keys: SmallVec<[(Term, Term); MAX_KEYS]>,
        children: Box<SmallVec<[Arc<MapNode>; MAX_KEYS + 1]>>,
    },
}

enum MapInsertResult {
    Updated {
        node: Arc<MapNode>,
        replaced: Option<Term>,
    },
    Split {
        left: Arc<MapNode>,
        median: (Term, Term),
        right: Arc<MapNode>,
    },
}

impl MapNode {
    #[inline]
    fn meta(&self) -> NodeMeta {
        match self {
            Self::Leaf { meta, .. } | Self::Internal { meta, .. } => *meta,
        }
    }

    fn leaf(entries: SmallVec<[(Term, Term); MAX_KEYS]>) -> Arc<Self> {
        let meta = NodeMeta::from_map_slice(&entries);
        Arc::new(Self::Leaf { meta, entries })
    }

    fn internal(
        keys: SmallVec<[(Term, Term); MAX_KEYS]>,
        children: SmallVec<[Arc<Self>; MAX_KEYS + 1]>,
    ) -> Arc<Self> {
        let mut meta = NodeMeta::from_map_slice(&keys);
        for child in &children {
            meta = meta.combine(child.meta());
        }
        Arc::new(Self::Internal {
            meta,
            keys,
            children: Box::new(children),
        })
    }

    fn get(&self, key: &Term) -> Option<&Term> {
        match self {
            Self::Leaf { entries, .. } => {
                match entries.binary_search_by(|(k, _)| cmp_term(k, key)) {
                    Ok(idx) => Some(&entries[idx].1),
                    Err(_) => None,
                }
            }
            Self::Internal { keys, children, .. } => {
                match keys.binary_search_by(|(k, _)| cmp_term(k, key)) {
                    Ok(idx) => Some(&keys[idx].1),
                    Err(idx) => children[idx].get(key),
                }
            }
        }
    }

    fn insert(&self, key: Term, val: Term) -> MapInsertResult {
        match self {
            Self::Leaf { entries, .. } => {
                match entries.binary_search_by(|(k, _)| cmp_term(k, &key)) {
                    Ok(idx) => {
                        let mut next = entries.clone();
                        let old = std::mem::replace(&mut next[idx].1, val);
                        MapInsertResult::Updated {
                            node: Self::leaf(next),
                            replaced: Some(old),
                        }
                    }
                    Err(idx) => {
                        if entries.len() < MAX_KEYS {
                            let mut next = entries.clone();
                            next.insert(idx, (key, val));
                            MapInsertResult::Updated {
                                node: Self::leaf(next),
                                replaced: None,
                            }
                        } else {
                            let mut all = Vec::with_capacity(MAX_KEYS + 1);
                            all.extend(entries.iter().cloned());
                            all.insert(idx, (key, val));
                            let mid = all.len() / 2;
                            let right_entries: SmallVec<_> = all.drain(mid + 1..).collect();
                            let median = all.pop().expect("split median");
                            let left_entries: SmallVec<_> = all.into_iter().collect();
                            MapInsertResult::Split {
                                left: Self::leaf(left_entries),
                                median,
                                right: Self::leaf(right_entries),
                            }
                        }
                    }
                }
            }
            Self::Internal { keys, children, .. } => {
                match keys.binary_search_by(|(k, _)| cmp_term(k, &key)) {
                    Ok(idx) => {
                        let mut next_keys = keys.clone();
                        let old = std::mem::replace(&mut next_keys[idx].1, val);
                        MapInsertResult::Updated {
                            node: Self::internal(next_keys, children.as_ref().clone()),
                            replaced: Some(old),
                        }
                    }
                    Err(idx) => match children[idx].insert(key, val) {
                        MapInsertResult::Updated { node, replaced } => {
                            let mut next_children = children.as_ref().clone();
                            next_children[idx] = node;
                            MapInsertResult::Updated {
                                node: Self::internal(keys.clone(), next_children),
                                replaced,
                            }
                        }
                        MapInsertResult::Split {
                            left,
                            median,
                            right,
                        } => {
                            if keys.len() < MAX_KEYS {
                                let mut next_keys = keys.clone();
                                let mut next_children = children.as_ref().clone();
                                next_keys.insert(idx, median);
                                next_children[idx] = left;
                                next_children.insert(idx + 1, right);
                                MapInsertResult::Updated {
                                    node: Self::internal(next_keys, next_children),
                                    replaced: None,
                                }
                            } else {
                                let mut all_keys = Vec::with_capacity(MAX_KEYS + 1);
                                all_keys.extend(keys.iter().cloned());
                                all_keys.insert(idx, median);
                                let mut all_children = Vec::with_capacity(MAX_KEYS + 2);
                                all_children.extend(children.iter().cloned());
                                all_children[idx] = left;
                                all_children.insert(idx + 1, right);
                                let mid = all_keys.len() / 2;
                                let right_keys: SmallVec<_> = all_keys.drain(mid + 1..).collect();
                                let up_median = all_keys.pop().expect("internal median");
                                let left_keys: SmallVec<_> = all_keys.into_iter().collect();
                                let right_children: SmallVec<_> =
                                    all_children.drain(mid + 1..).collect();
                                let left_children: SmallVec<_> = all_children.into_iter().collect();
                                MapInsertResult::Split {
                                    left: Self::internal(left_keys, left_children),
                                    median: up_median,
                                    right: Self::internal(right_keys, right_children),
                                }
                            }
                        }
                    },
                }
            }
        }
    }

    fn remove_min(&self) -> ((Term, Term), Option<Arc<Self>>) {
        match self {
            Self::Leaf { entries, .. } => {
                let mut next = entries.clone();
                let min_entry = next.remove(0);
                if next.is_empty() {
                    (min_entry, None)
                } else {
                    (min_entry, Some(Self::leaf(next)))
                }
            }
            Self::Internal { keys, children, .. } => {
                let (min_entry, new_first) = children[0].remove_min();
                let rebuilt = Self::rebuild_after_child_remove(keys, children, 0, new_first);
                (min_entry, rebuilt)
            }
        }
    }

    fn remove(&self, key: &Term) -> Option<(Option<Arc<Self>>, Term)> {
        match self {
            Self::Leaf { entries, .. } => {
                let idx = entries.binary_search_by(|(k, _)| cmp_term(k, key)).ok()?;
                let mut next = entries.clone();
                let (_, removed_val) = next.remove(idx);
                if next.is_empty() {
                    Some((None, removed_val))
                } else {
                    Some((Some(Self::leaf(next)), removed_val))
                }
            }
            Self::Internal { keys, children, .. } => {
                match keys.binary_search_by(|(k, _)| cmp_term(k, key)) {
                    Ok(idx) => {
                        let removed_val = keys[idx].1.clone();
                        let (succ, new_right) = children[idx + 1].remove_min();
                        let mut next_keys = keys.clone();
                        next_keys[idx] = succ;
                        let rebuilt =
                            Self::rebuild_after_child_remove(&next_keys, children, idx + 1, new_right);
                        Some((rebuilt, removed_val))
                    }
                    Err(idx) => {
                        let (new_child, removed_val) = children[idx].remove(key)?;
                        let rebuilt =
                            Self::rebuild_after_child_remove(keys, children, idx, new_child);
                        Some((rebuilt, removed_val))
                    }
                }
            }
        }
    }

    fn rebuild_after_child_remove(
        keys: &[(Term, Term)],
        children: &[Arc<Self>],
        idx: usize,
        new_child: Option<Arc<Self>>,
    ) -> Option<Arc<Self>> {
        if let Some(child) = new_child {
            let mut next_children: SmallVec<[Arc<Self>; MAX_KEYS + 1]> =
                children.iter().cloned().collect();
            next_children[idx] = child;
            return Some(Self::internal(
                keys.iter().cloned().collect(),
                next_children,
            ));
        }
        // Child became empty: fold its adjacent separator key down into a surviving sibling.
        let mut next_keys: SmallVec<[(Term, Term); MAX_KEYS]> = keys.iter().cloned().collect();
        let mut next_children: SmallVec<[Arc<Self>; MAX_KEYS + 1]> =
            children.iter().cloned().collect();
        next_children.remove(idx);
        let sep_idx = if idx > 0 { idx - 1 } else { 0 };
        let sep = next_keys.remove(sep_idx);
        let target_idx = if idx > 0 { idx - 1 } else { 0 };
        let inserted_target = match next_children[target_idx].insert(sep.0, sep.1) {
            MapInsertResult::Updated { node, .. } => {
                next_children[target_idx] = node;
                None
            }
            MapInsertResult::Split {
                left,
                median,
                right,
            } => Some((target_idx, left, median, right)),
        };
        if let Some((ti, left, median, right)) = inserted_target {
            next_keys.insert(ti, median);
            next_children[ti] = left;
            next_children.insert(ti + 1, right);
        }
        if next_keys.is_empty() {
            next_children.into_iter().next()
        } else {
            Some(Self::internal(next_keys, next_children))
        }
    }

    fn from_sorted_slice(entries: &[(Term, Term)]) -> Option<Arc<Self>> {
        if entries.is_empty() {
            return None;
        }
        if entries.len() <= MAX_KEYS {
            return Some(Self::leaf(entries.iter().cloned().collect()));
        }
        let chunk = (entries.len() / (MAX_KEYS + 1)).max(MIN_KEYS);
        let mut keys = SmallVec::new();
        let mut children = SmallVec::new();
        let mut pos = 0;
        while pos < entries.len() {
            let remaining = entries.len() - pos;
            if remaining <= chunk + 1 || keys.len() == MAX_KEYS {
                children.push(Self::from_sorted_slice(&entries[pos..])?);
                break;
            }
            let end = pos + chunk;
            children.push(Self::from_sorted_slice(&entries[pos..end])?);
            keys.push(entries[end].clone());
            pos = end + 1;
        }
        if keys.is_empty() {
            children.into_iter().next()
        } else {
            Some(Self::internal(keys, children))
        }
    }
}

#[derive(Clone, Debug)]
enum PersistentMapInner {
    /// Unvalidated or symbolic-keyed map (may contain non-canonical keys or unsorted order).
    Raw(Arc<[(Term, Term)]>),
    /// Strictly canonical, `cmp_term`-sorted, duplicate-free persistent B-tree.
    Tree(Option<Arc<MapNode>>),
}

/// Persistent `BuiltinMap` backing store supporting both raw/symbolic maps and O(log N) B-trees.
#[derive(Clone, Debug)]
pub struct PersistentMap(PersistentMapInner);

impl PersistentMap {
    /// Constructs an empty validated map.
    #[must_use]
    pub const fn empty() -> Self {
        Self(PersistentMapInner::Tree(None))
    }

    /// Constructs a raw (unvalidated) map from entries.
    #[must_use]
    pub fn from_raw(entries: impl Into<Arc<[(Term, Term)]>>) -> Self {
        let arc: Arc<[(Term, Term)]> = entries.into();
        if arc.is_empty() {
            Self(PersistentMapInner::Tree(None))
        } else {
            Self(PersistentMapInner::Raw(arc))
        }
    }

    /// Constructs a validated sorted B-tree from already-sorted, strictly distinct canonical entries.
    #[must_use]
    pub fn from_sorted_validated(entries: &[(Term, Term)]) -> Self {
        debug_assert!(
            entries
                .windows(2)
                .all(|w| cmp_term(&w[0].0, &w[1].0) == Ordering::Less),
            "from_sorted_validated requires strictly increasing keys"
        );
        debug_assert!(
            entries.iter().all(|(k, _)| k.is_canonical_key()),
            "from_sorted_validated requires canonical keys"
        );
        Self(PersistentMapInner::Tree(MapNode::from_sorted_slice(entries)))
    }

    /// Returns `true` when this map is guaranteed canonical, sorted, and duplicate-free.
    #[must_use]
    pub const fn is_validated_distinct(&self) -> bool {
        matches!(self.0, PersistentMapInner::Tree(_))
    }

    /// Number of key-value entries.
    #[must_use]
    pub fn len(&self) -> usize {
        match &self.0 {
            PersistentMapInner::Raw(s) => s.len(),
            PersistentMapInner::Tree(None) => 0,
            PersistentMapInner::Tree(Some(root)) => root.meta().len,
        }
    }

    /// Returns `true` if the map has zero entries.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// O(1) cached summary metadata for validated trees, O(N) for raw maps.
    #[must_use]
    pub(crate) fn summary(&self) -> (u64, u32, u32, bool) {
        match &self.0 {
            PersistentMapInner::Raw(s) => {
                let m = NodeMeta::from_map_slice(s);
                (m.monoid_hash, m.all_flags, m.any_flags, m.has_bottom)
            }
            PersistentMapInner::Tree(None) => {
                (NodeMeta::EMPTY.monoid_hash, NodeMeta::EMPTY.all_flags, 0, false)
            }
            PersistentMapInner::Tree(Some(root)) => {
                let m = root.meta();
                (m.monoid_hash, m.all_flags, m.any_flags, m.has_bottom)
            }
        }
    }

    /// O(log N) lookup on validated trees; O(N) scan on raw maps.
    #[must_use]
    pub fn get(&self, key: &Term) -> Option<&Term> {
        match &self.0 {
            PersistentMapInner::Raw(s) => s.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            PersistentMapInner::Tree(None) => None,
            PersistentMapInner::Tree(Some(root)) => root.get(key),
        }
    }

    /// O(log N) persistent insert/replace on a validated tree.
    ///
    /// # Panics
    /// Only valid when `self.is_validated_distinct()` is `true`.
    #[must_use]
    pub fn tree_insert(&self, key: Term, val: Term) -> (Self, Option<Term>) {
        debug_assert!(key.is_canonical_key(), "tree_insert requires a canonical key");
        match &self.0 {
            PersistentMapInner::Tree(None) => {
                let mut entries = SmallVec::new();
                entries.push((key, val));
                (Self(PersistentMapInner::Tree(Some(MapNode::leaf(entries)))), None)
            }
            PersistentMapInner::Tree(Some(root)) => match root.insert(key, val) {
                MapInsertResult::Updated { node, replaced } => {
                    (Self(PersistentMapInner::Tree(Some(node))), replaced)
                }
                MapInsertResult::Split {
                    left,
                    median,
                    right,
                } => {
                    let mut keys = SmallVec::new();
                    keys.push(median);
                    let mut children = SmallVec::new();
                    children.push(left);
                    children.push(right);
                    (
                        Self(PersistentMapInner::Tree(Some(MapNode::internal(
                            keys, children,
                        )))),
                        None,
                    )
                }
            },
            PersistentMapInner::Raw(_) => unreachable!("tree_insert called on unvalidated Raw map"),
        }
    }

    /// O(log N) persistent removal on a validated tree.
    #[must_use]
    pub fn tree_remove(&self, key: &Term) -> Option<(Self, Term)> {
        match &self.0 {
            PersistentMapInner::Tree(Some(root)) => {
                let (next_root, removed) = root.remove(key)?;
                Some((Self(PersistentMapInner::Tree(next_root)), removed))
            }
            PersistentMapInner::Tree(None) | PersistentMapInner::Raw(_) => None,
        }
    }

    /// Returns an in-order iterator over `&(Term, Term)` entries.
    #[must_use]
    pub fn iter(&self) -> PersistentMapIter<'_> {
        match &self.0 {
            PersistentMapInner::Raw(s) => PersistentMapIter(PersistentMapIterInner::Raw(s.iter())),
            PersistentMapInner::Tree(None) => {
                PersistentMapIter(PersistentMapIterInner::Tree(SmallVec::new()))
            }
            PersistentMapInner::Tree(Some(root)) => {
                let mut frames = SmallVec::new();
                frames.push((root.as_ref(), 0usize));
                PersistentMapIter(PersistentMapIterInner::Tree(frames))
            }
        }
    }

    /// Collects all entries into an owned `Vec`.
    #[must_use]
    pub fn to_vec(&self) -> Vec<(Term, Term)> {
        self.iter().cloned().collect()
    }

    /// Returns the raw slice if backed by `Raw`, or `None` if backed by `Tree`.
    #[must_use]
    pub fn as_raw_slice(&self) -> Option<&[(Term, Term)]> {
        match &self.0 {
            PersistentMapInner::Raw(s) => Some(s),
            PersistentMapInner::Tree(_) => None,
        }
    }
}

#[derive(Clone)]
enum PersistentMapIterInner<'a> {
    Raw(std::slice::Iter<'a, (Term, Term)>),
    Tree(SmallVec<[(&'a MapNode, usize); 4]>),
}

/// In-order borrowing iterator over a [`PersistentMap`].
#[derive(Clone)]
pub struct PersistentMapIter<'a>(PersistentMapIterInner<'a>);

impl<'a> Iterator for PersistentMapIter<'a> {
    type Item = &'a (Term, Term);

    fn next(&mut self) -> Option<Self::Item> {
        match &mut self.0 {
            PersistentMapIterInner::Raw(it) => it.next(),
            PersistentMapIterInner::Tree(stack) => loop {
                let (node, idx) = stack.last_mut()?;
                match *node {
                    MapNode::Leaf { entries, .. } => {
                        if *idx < entries.len() {
                            let item = &entries[*idx];
                            *idx += 1;
                            return Some(item);
                        }
                        stack.pop();
                    }
                    MapNode::Internal { keys, children, .. } => {
                        // Even steps (2*i) descend into children[i]; odd steps (2*i+1) emit keys[i].
                        let step = *idx;
                        let total_steps = keys.len() * 2 + 1;
                        if step >= total_steps {
                            stack.pop();
                            continue;
                        }
                        *idx += 1;
                        if step % 2 == 0 {
                            let child = &children[step / 2];
                            stack.push((child.as_ref(), 0));
                        } else {
                            return Some(&keys[step / 2]);
                        }
                    }
                }
            },
        }
    }
}

impl<'a> IntoIterator for &'a PersistentMap {
    type Item = &'a (Term, Term);
    type IntoIter = PersistentMapIter<'a>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

// ============================================================================
// PersistentSet (branching factor 16)
// ============================================================================

#[derive(Clone, Debug)]
enum SetNode {
    Leaf {
        meta: NodeMeta,
        elems: SmallVec<[Term; MAX_KEYS]>,
    },
    Internal {
        meta: NodeMeta,
        keys: SmallVec<[Term; MAX_KEYS]>,
        children: Box<SmallVec<[Arc<SetNode>; MAX_KEYS + 1]>>,
    },
}

enum SetRemoveResult {
    NotFound,
    Removed(Option<Arc<SetNode>>),
}

enum SetInsertResult {
    AlreadyPresent,
    Updated(Arc<SetNode>),
    Split {
        left: Arc<SetNode>,
        median: Term,
        right: Arc<SetNode>,
    },
}

impl SetNode {
    #[inline]
    fn meta(&self) -> NodeMeta {
        match self {
            Self::Leaf { meta, .. } | Self::Internal { meta, .. } => *meta,
        }
    }

    fn leaf(elems: SmallVec<[Term; MAX_KEYS]>) -> Arc<Self> {
        let meta = NodeMeta::from_set_slice(&elems);
        Arc::new(Self::Leaf { meta, elems })
    }

    fn internal(
        keys: SmallVec<[Term; MAX_KEYS]>,
        children: SmallVec<[Arc<Self>; MAX_KEYS + 1]>,
    ) -> Arc<Self> {
        let mut meta = NodeMeta::from_set_slice(&keys);
        for child in &children {
            meta = meta.combine(child.meta());
        }
        Arc::new(Self::Internal {
            meta,
            keys,
            children: Box::new(children),
        })
    }

    fn contains(&self, elem: &Term) -> bool {
        match self {
            Self::Leaf { elems, .. } => elems.binary_search_by(|e| cmp_term(e, elem)).is_ok(),
            Self::Internal { keys, children, .. } => {
                match keys.binary_search_by(|e| cmp_term(e, elem)) {
                    Ok(_) => true,
                    Err(idx) => children[idx].contains(elem),
                }
            }
        }
    }

    fn insert(&self, elem: Term) -> SetInsertResult {
        match self {
            Self::Leaf { elems, .. } => match elems.binary_search_by(|e| cmp_term(e, &elem)) {
                Ok(_) => SetInsertResult::AlreadyPresent,
                Err(idx) => {
                    if elems.len() < MAX_KEYS {
                        let mut next = elems.clone();
                        next.insert(idx, elem);
                        SetInsertResult::Updated(Self::leaf(next))
                    } else {
                        let mut all = Vec::with_capacity(MAX_KEYS + 1);
                        all.extend(elems.iter().cloned());
                        all.insert(idx, elem);
                        let mid = all.len() / 2;
                        let right_elems: SmallVec<_> = all.drain(mid + 1..).collect();
                        let median = all.pop().expect("set split median");
                        let left_elems: SmallVec<_> = all.into_iter().collect();
                        SetInsertResult::Split {
                            left: Self::leaf(left_elems),
                            median,
                            right: Self::leaf(right_elems),
                        }
                    }
                }
            },
            Self::Internal { keys, children, .. } => {
                match keys.binary_search_by(|e| cmp_term(e, &elem)) {
                    Ok(_) => SetInsertResult::AlreadyPresent,
                    Err(idx) => match children[idx].insert(elem) {
                        SetInsertResult::AlreadyPresent => SetInsertResult::AlreadyPresent,
                        SetInsertResult::Updated(node) => {
                            let mut next_children = children.as_ref().clone();
                            next_children[idx] = node;
                            SetInsertResult::Updated(Self::internal(keys.clone(), next_children))
                        }
                        SetInsertResult::Split {
                            left,
                            median,
                            right,
                        } => {
                            if keys.len() < MAX_KEYS {
                                let mut next_keys = keys.clone();
                                let mut next_children = children.as_ref().clone();
                                next_keys.insert(idx, median);
                                next_children[idx] = left;
                                next_children.insert(idx + 1, right);
                                SetInsertResult::Updated(Self::internal(next_keys, next_children))
                            } else {
                                let mut all_keys = Vec::with_capacity(MAX_KEYS + 1);
                                all_keys.extend(keys.iter().cloned());
                                all_keys.insert(idx, median);
                                let mut all_children = Vec::with_capacity(MAX_KEYS + 2);
                                all_children.extend(children.iter().cloned());
                                all_children[idx] = left;
                                all_children.insert(idx + 1, right);
                                let mid = all_keys.len() / 2;
                                let right_keys: SmallVec<_> = all_keys.drain(mid + 1..).collect();
                                let up_median = all_keys.pop().expect("set internal median");
                                let left_keys: SmallVec<_> = all_keys.into_iter().collect();
                                let right_children: SmallVec<_> =
                                    all_children.drain(mid + 1..).collect();
                                let left_children: SmallVec<_> = all_children.into_iter().collect();
                                SetInsertResult::Split {
                                    left: Self::internal(left_keys, left_children),
                                    median: up_median,
                                    right: Self::internal(right_keys, right_children),
                                }
                            }
                        }
                    },
                }
            }
        }
    }

    fn remove_min(&self) -> (Term, Option<Arc<Self>>) {
        match self {
            Self::Leaf { elems, .. } => {
                let mut next = elems.clone();
                let min_elem = next.remove(0);
                if next.is_empty() {
                    (min_elem, None)
                } else {
                    (min_elem, Some(Self::leaf(next)))
                }
            }
            Self::Internal { keys, children, .. } => {
                let (min_elem, new_first) = children[0].remove_min();
                let rebuilt = Self::rebuild_after_child_remove(keys, children, 0, new_first);
                (min_elem, rebuilt)
            }
        }
    }

    fn remove(&self, elem: &Term) -> SetRemoveResult {
        match self {
            Self::Leaf { elems, .. } => {
                let Ok(idx) = elems.binary_search_by(|e| cmp_term(e, elem)) else {
                    return SetRemoveResult::NotFound;
                };
                let mut next = elems.clone();
                next.remove(idx);
                if next.is_empty() {
                    SetRemoveResult::Removed(None)
                } else {
                    SetRemoveResult::Removed(Some(Self::leaf(next)))
                }
            }
            Self::Internal { keys, children, .. } => {
                match keys.binary_search_by(|e| cmp_term(e, elem)) {
                    Ok(idx) => {
                        let (succ, new_right) = children[idx + 1].remove_min();
                        let mut next_keys = keys.clone();
                        next_keys[idx] = succ;
                        SetRemoveResult::Removed(Self::rebuild_after_child_remove(
                            &next_keys,
                            children,
                            idx + 1,
                            new_right,
                        ))
                    }
                    Err(idx) => {
                        let SetRemoveResult::Removed(new_child) = children[idx].remove(elem) else {
                            return SetRemoveResult::NotFound;
                        };
                        SetRemoveResult::Removed(Self::rebuild_after_child_remove(
                            keys, children, idx, new_child,
                        ))
                    }
                }
            }
        }
    }

    fn rebuild_after_child_remove(
        keys: &[Term],
        children: &[Arc<Self>],
        idx: usize,
        new_child: Option<Arc<Self>>,
    ) -> Option<Arc<Self>> {
        if let Some(child) = new_child {
            let mut next_children: SmallVec<[Arc<Self>; MAX_KEYS + 1]> =
                children.iter().cloned().collect();
            next_children[idx] = child;
            return Some(Self::internal(
                keys.iter().cloned().collect(),
                next_children,
            ));
        }
        let mut next_keys: SmallVec<[Term; MAX_KEYS]> = keys.iter().cloned().collect();
        let mut next_children: SmallVec<[Arc<Self>; MAX_KEYS + 1]> =
            children.iter().cloned().collect();
        next_children.remove(idx);
        let sep_idx = if idx > 0 { idx - 1 } else { 0 };
        let sep = next_keys.remove(sep_idx);
        let target_idx = if idx > 0 { idx - 1 } else { 0 };
        let split_info = match next_children[target_idx].insert(sep) {
            SetInsertResult::AlreadyPresent => None,
            SetInsertResult::Updated(node) => {
                next_children[target_idx] = node;
                None
            }
            SetInsertResult::Split {
                left,
                median,
                right,
            } => Some((target_idx, left, median, right)),
        };
        if let Some((ti, left, median, right)) = split_info {
            next_keys.insert(ti, median);
            next_children[ti] = left;
            next_children.insert(ti + 1, right);
        }
        if next_keys.is_empty() {
            next_children.into_iter().next()
        } else {
            Some(Self::internal(next_keys, next_children))
        }
    }

    fn from_sorted_slice(elems: &[Term]) -> Option<Arc<Self>> {
        if elems.is_empty() {
            return None;
        }
        if elems.len() <= MAX_KEYS {
            return Some(Self::leaf(elems.iter().cloned().collect()));
        }
        let chunk = (elems.len() / (MAX_KEYS + 1)).max(MIN_KEYS);
        let mut keys = SmallVec::new();
        let mut children = SmallVec::new();
        let mut pos = 0;
        while pos < elems.len() {
            let remaining = elems.len() - pos;
            if remaining <= chunk + 1 || keys.len() == MAX_KEYS {
                children.push(Self::from_sorted_slice(&elems[pos..])?);
                break;
            }
            let end = pos + chunk;
            children.push(Self::from_sorted_slice(&elems[pos..end])?);
            keys.push(elems[end].clone());
            pos = end + 1;
        }
        if keys.is_empty() {
            children.into_iter().next()
        } else {
            Some(Self::internal(keys, children))
        }
    }
}

#[derive(Clone, Debug)]
enum PersistentSetInner {
    /// Unvalidated or symbolic-element set.
    Raw(Arc<[Term]>),
    /// Strictly canonical, `cmp_term`-sorted, duplicate-free persistent B-tree.
    Tree(Option<Arc<SetNode>>),
}

/// Persistent `BuiltinSet` backing store supporting both raw/symbolic sets and O(log N) B-trees.
#[derive(Clone, Debug)]
pub struct PersistentSet(PersistentSetInner);

impl PersistentSet {
    /// Constructs an empty validated set.
    #[must_use]
    pub const fn empty() -> Self {
        Self(PersistentSetInner::Tree(None))
    }

    /// Constructs a raw (unvalidated) set from elements.
    #[must_use]
    pub fn from_raw(elems: impl Into<Arc<[Term]>>) -> Self {
        let arc: Arc<[Term]> = elems.into();
        if arc.is_empty() {
            Self(PersistentSetInner::Tree(None))
        } else {
            Self(PersistentSetInner::Raw(arc))
        }
    }

    /// Constructs a validated sorted B-tree from already-sorted, strictly distinct canonical elements.
    #[must_use]
    pub fn from_sorted_validated(elems: &[Term]) -> Self {
        debug_assert!(
            elems
                .windows(2)
                .all(|w| cmp_term(&w[0], &w[1]) == Ordering::Less),
            "from_sorted_validated requires strictly increasing elements"
        );
        debug_assert!(
            elems.iter().all(Term::is_canonical_key),
            "from_sorted_validated requires canonical elements"
        );
        Self(PersistentSetInner::Tree(SetNode::from_sorted_slice(elems)))
    }

    /// Returns `true` when this set is guaranteed canonical, sorted, and duplicate-free.
    #[must_use]
    pub const fn is_validated_distinct(&self) -> bool {
        matches!(self.0, PersistentSetInner::Tree(_))
    }

    /// Number of set elements.
    #[must_use]
    pub fn len(&self) -> usize {
        match &self.0 {
            PersistentSetInner::Raw(s) => s.len(),
            PersistentSetInner::Tree(None) => 0,
            PersistentSetInner::Tree(Some(root)) => root.meta().len,
        }
    }

    /// Returns `true` if the set has zero elements.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// O(1) cached summary metadata for validated trees, O(N) for raw sets.
    #[must_use]
    pub(crate) fn summary(&self) -> (u64, u32, u32, bool) {
        match &self.0 {
            PersistentSetInner::Raw(s) => {
                let m = NodeMeta::from_set_slice(s);
                (m.monoid_hash, m.all_flags, m.any_flags, m.has_bottom)
            }
            PersistentSetInner::Tree(None) => {
                (NodeMeta::EMPTY.monoid_hash, NodeMeta::EMPTY.all_flags, 0, false)
            }
            PersistentSetInner::Tree(Some(root)) => {
                let m = root.meta();
                (m.monoid_hash, m.all_flags, m.any_flags, m.has_bottom)
            }
        }
    }

    /// O(log N) membership test on validated trees; O(N) scan on raw sets.
    #[must_use]
    pub fn contains(&self, elem: &Term) -> bool {
        match &self.0 {
            PersistentSetInner::Raw(s) => s.iter().any(|e| e == elem),
            PersistentSetInner::Tree(None) => false,
            PersistentSetInner::Tree(Some(root)) => root.contains(elem),
        }
    }

    /// O(log N) persistent insertion on a validated tree. Returns `(next, inserted)`.
    #[must_use]
    pub fn tree_insert(&self, elem: Term) -> (Self, bool) {
        debug_assert!(elem.is_canonical_key(), "tree_insert requires a canonical element");
        match &self.0 {
            PersistentSetInner::Tree(None) => {
                let mut elems = SmallVec::new();
                elems.push(elem);
                (Self(PersistentSetInner::Tree(Some(SetNode::leaf(elems)))), true)
            }
            PersistentSetInner::Tree(Some(root)) => match root.insert(elem) {
                SetInsertResult::AlreadyPresent => (self.clone(), false),
                SetInsertResult::Updated(node) => {
                    (Self(PersistentSetInner::Tree(Some(node))), true)
                }
                SetInsertResult::Split {
                    left,
                    median,
                    right,
                } => {
                    let mut keys = SmallVec::new();
                    keys.push(median);
                    let mut children = SmallVec::new();
                    children.push(left);
                    children.push(right);
                    (
                        Self(PersistentSetInner::Tree(Some(SetNode::internal(
                            keys, children,
                        )))),
                        true,
                    )
                }
            },
            PersistentSetInner::Raw(_) => unreachable!("tree_insert called on unvalidated Raw set"),
        }
    }

    /// O(log N) persistent removal on a validated tree.
    #[must_use]
    pub fn tree_remove(&self, elem: &Term) -> Option<Self> {
        match &self.0 {
            PersistentSetInner::Tree(Some(root)) => match root.remove(elem) {
                SetRemoveResult::NotFound => None,
                SetRemoveResult::Removed(next) => Some(Self(PersistentSetInner::Tree(next))),
            },
            PersistentSetInner::Tree(None) | PersistentSetInner::Raw(_) => None,
        }
    }

    /// Returns an in-order iterator over `&Term` elements.
    #[must_use]
    pub fn iter(&self) -> PersistentSetIter<'_> {
        match &self.0 {
            PersistentSetInner::Raw(s) => PersistentSetIter(PersistentSetIterInner::Raw(s.iter())),
            PersistentSetInner::Tree(None) => {
                PersistentSetIter(PersistentSetIterInner::Tree(SmallVec::new()))
            }
            PersistentSetInner::Tree(Some(root)) => {
                let mut frames = SmallVec::new();
                frames.push((root.as_ref(), 0usize));
                PersistentSetIter(PersistentSetIterInner::Tree(frames))
            }
        }
    }

    /// Collects all elements into an owned `Vec`.
    #[must_use]
    pub fn to_vec(&self) -> Vec<Term> {
        self.iter().cloned().collect()
    }
}

#[derive(Clone)]
enum PersistentSetIterInner<'a> {
    Raw(std::slice::Iter<'a, Term>),
    Tree(SmallVec<[(&'a SetNode, usize); 4]>),
}

/// In-order borrowing iterator over a [`PersistentSet`].
#[derive(Clone)]
pub struct PersistentSetIter<'a>(PersistentSetIterInner<'a>);

impl<'a> Iterator for PersistentSetIter<'a> {
    type Item = &'a Term;

    fn next(&mut self) -> Option<Self::Item> {
        match &mut self.0 {
            PersistentSetIterInner::Raw(it) => it.next(),
            PersistentSetIterInner::Tree(stack) => loop {
                let (node, idx) = stack.last_mut()?;
                match *node {
                    SetNode::Leaf { elems, .. } => {
                        if *idx < elems.len() {
                            let item = &elems[*idx];
                            *idx += 1;
                            return Some(item);
                        }
                        stack.pop();
                    }
                    SetNode::Internal { keys, children, .. } => {
                        let step = *idx;
                        let total_steps = keys.len() * 2 + 1;
                        if step >= total_steps {
                            stack.pop();
                            continue;
                        }
                        *idx += 1;
                        if step % 2 == 0 {
                            let child = &children[step / 2];
                            stack.push((child.as_ref(), 0));
                        } else {
                            return Some(&keys[step / 2]);
                        }
                    }
                }
            },
        }
    }
}

impl<'a> IntoIterator for &'a PersistentSet {
    type Item = &'a Term;
    type IntoIter = PersistentSetIter<'a>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// Compare two `PersistentMap`s in canonical order with `Arc::ptr_eq` fast path.
#[must_use]
pub fn cmp_persistent_map(a: &PersistentMap, b: &PersistentMap) -> Ordering {
    if let (
        PersistentMapInner::Tree(Some(ra)),
        PersistentMapInner::Tree(Some(rb)),
    ) = (&a.0, &b.0)
        && Arc::ptr_eq(ra, rb)
    {
        return Ordering::Equal;
    }
    a.len().cmp(&b.len()).then_with(|| {
        for ((ka, va), (kb, vb)) in a.iter().zip(b.iter()) {
            let ko = cmp_term(ka, kb);
            if ko != Ordering::Equal {
                return ko;
            }
            let vo = cmp_term(va, vb);
            if vo != Ordering::Equal {
                return vo;
            }
        }
        Ordering::Equal
    })
}

/// Compare two `PersistentSet`s in canonical order with `Arc::ptr_eq` fast path.
#[must_use]
pub fn cmp_persistent_set(a: &PersistentSet, b: &PersistentSet) -> Ordering {
    if let (
        PersistentSetInner::Tree(Some(ra)),
        PersistentSetInner::Tree(Some(rb)),
    ) = (&a.0, &b.0)
        && Arc::ptr_eq(ra, rb)
    {
        return Ordering::Equal;
    }
    a.len().cmp(&b.len()).then_with(|| {
        for (ea, eb) in a.iter().zip(b.iter()) {
            let eo = cmp_term(ea, eb);
            if eo != Ordering::Equal {
                return eo;
            }
        }
        Ordering::Equal
    })
}
