//! Typed dependency edges ([`EdgeSet`]) packed into a `u16` with reserved bits `14..=15`.

use std::fmt;
use std::ops::{BitAnd, BitOr, BitOrAssign};

use serde::{Deserialize, Serialize};

/// Typed dependency-edge bitflags (`IFACE` bit 0 through `TEST` bit 13; bits 14..=15 reserved).
#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(try_from = "u16", into = "u16")]
pub struct EdgeSet(u16);

impl EdgeSet {
    /// Interface edge (bit 0).
    pub const IFACE: Self = Self(1 << 0);
    /// Semantic (body) edge (bit 1).
    pub const SEM: Self = Self(1 << 1);
    /// Conformance edge (bit 2).
    pub const CONFORM: Self = Self(1 << 2);
    /// Effect edge (bit 3).
    pub const EFFECT: Self = Self(1 << 3);
    /// Hook-interface edge (bit 4).
    pub const HOOK_IFACE: Self = Self(1 << 4);
    /// Hook-execution edge (bit 5).
    pub const HOOK_EXEC: Self = Self(1 << 5);
    /// Law-use edge (bit 6).
    pub const LAW_USE: Self = Self(1 << 6);
    /// Proof edge (bit 7).
    pub const PROOF: Self = Self(1 << 7);
    /// Instance-template edge (bit 8).
    pub const INST_TEMPLATE: Self = Self(1 << 8);
    /// Instance-argument edge (bit 9).
    pub const INST_ARG: Self = Self(1 << 9);
    /// Refinement implementation-side edge (bit 10).
    pub const REF_IMPL: Self = Self(1 << 10);
    /// Refinement specification-side edge (bit 11).
    pub const REF_SPEC: Self = Self(1 << 11);
    /// Whole-module import edge (bit 12).
    pub const IMPORT_ALL: Self = Self(1 << 12);
    /// Test-only edge (bit 13).
    pub const TEST: Self = Self(1 << 13);

    /// Mask of every defined edge bit (`0x3FFF`).
    pub const DEFINED_MASK: u16 = 0x3FFF;
    /// Mask of the reserved bits `14..=15` (`0xC000`), which must be zero.
    pub const RESERVED_MASK: u16 = !Self::DEFINED_MASK;

    /// Every defined flag paired with its contract name, in bit order.
    pub const NAMED: [(Self, &'static str); 14] = [
        (Self::IFACE, "IFACE"),
        (Self::SEM, "SEM"),
        (Self::CONFORM, "CONFORM"),
        (Self::EFFECT, "EFFECT"),
        (Self::HOOK_IFACE, "HOOK_IFACE"),
        (Self::HOOK_EXEC, "HOOK_EXEC"),
        (Self::LAW_USE, "LAW_USE"),
        (Self::PROOF, "PROOF"),
        (Self::INST_TEMPLATE, "INST_TEMPLATE"),
        (Self::INST_ARG, "INST_ARG"),
        (Self::REF_IMPL, "REF_IMPL"),
        (Self::REF_SPEC, "REF_SPEC"),
        (Self::IMPORT_ALL, "IMPORT_ALL"),
        (Self::TEST, "TEST"),
    ];

    /// Returns the empty edge set.
    #[must_use]
    pub const fn empty() -> Self {
        Self(0)
    }

    /// Returns the set of every defined edge flag.
    #[must_use]
    pub const fn all() -> Self {
        Self(Self::DEFINED_MASK)
    }

    /// Returns the raw bits.
    #[must_use]
    pub const fn bits(self) -> u16 {
        self.0
    }

    /// Builds an edge set from raw bits, returning `None` if any reserved bit is set.
    #[must_use]
    pub const fn from_bits_checked(bits: u16) -> Option<Self> {
        if bits & Self::RESERVED_MASK == 0 {
            Some(Self(bits))
        } else {
            None
        }
    }

    /// Builds an edge set from raw bits, masking off reserved bits.
    #[must_use]
    pub const fn from_bits_truncate(bits: u16) -> Self {
        Self(bits & Self::DEFINED_MASK)
    }

    /// Returns `true` when no flag is set.
    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// Returns `true` when every flag of `other` is set in `self`.
    #[must_use]
    pub const fn contains(self, other: Self) -> bool {
        self.0 & other.0 == other.0
    }

    /// Returns `true` when `self` and `other` share at least one flag.
    #[must_use]
    pub const fn intersects(self, other: Self) -> bool {
        self.0 & other.0 != 0
    }

    /// Returns the union of `self` and `other`.
    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Returns the intersection of `self` and `other`.
    #[must_use]
    pub const fn intersection(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    /// Inserts every flag of `other` into `self`.
    pub const fn insert(&mut self, other: Self) {
        self.0 |= other.0;
    }

    /// Removes every flag of `other` from `self`.
    pub const fn remove(&mut self, other: Self) {
        self.0 &= !other.0;
    }

    /// Iterates the contract names of the set flags in bit order.
    pub fn names(self) -> impl Iterator<Item = &'static str> {
        Self::NAMED
            .into_iter()
            .filter(move |(flag, _)| self.contains(*flag))
            .map(|(_, name)| name)
    }
}

impl From<EdgeSet> for u16 {
    fn from(value: EdgeSet) -> Self {
        value.0
    }
}

impl TryFrom<u16> for EdgeSet {
    type Error = String;

    fn try_from(bits: u16) -> Result<Self, Self::Error> {
        Self::from_bits_checked(bits)
            .ok_or_else(|| format!("EdgeSet bits 0x{bits:04x} set reserved bits 14..=15"))
    }
}

impl BitOr for EdgeSet {
    type Output = Self;

    fn bitor(self, rhs: Self) -> Self {
        self.union(rhs)
    }
}

impl BitOrAssign for EdgeSet {
    fn bitor_assign(&mut self, rhs: Self) {
        self.insert(rhs);
    }
}

impl BitAnd for EdgeSet {
    type Output = Self;

    fn bitand(self, rhs: Self) -> Self {
        self.intersection(rhs)
    }
}

impl fmt::Debug for EdgeSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "EdgeSet(")?;
        let mut first = true;
        for name in self.names() {
            if !first {
                write!(f, " | ")?;
            }
            write!(f, "{name}")?;
            first = false;
        }
        if first {
            write!(f, "empty")?;
        }
        write!(f, ")")
    }
}

#[cfg(test)]
mod tests {
    use super::EdgeSet;

    #[test]
    fn edge_bits_match_frozen_contract() {
        let expected: [(EdgeSet, u16); 14] = [
            (EdgeSet::IFACE, 0x0001),
            (EdgeSet::SEM, 0x0002),
            (EdgeSet::CONFORM, 0x0004),
            (EdgeSet::EFFECT, 0x0008),
            (EdgeSet::HOOK_IFACE, 0x0010),
            (EdgeSet::HOOK_EXEC, 0x0020),
            (EdgeSet::LAW_USE, 0x0040),
            (EdgeSet::PROOF, 0x0080),
            (EdgeSet::INST_TEMPLATE, 0x0100),
            (EdgeSet::INST_ARG, 0x0200),
            (EdgeSet::REF_IMPL, 0x0400),
            (EdgeSet::REF_SPEC, 0x0800),
            (EdgeSet::IMPORT_ALL, 0x1000),
            (EdgeSet::TEST, 0x2000),
        ];
        let mut all = EdgeSet::empty();
        for ((flag, bits), (named, _)) in expected.into_iter().zip(EdgeSet::NAMED) {
            assert_eq!(flag.bits(), bits);
            assert_eq!(flag, named);
            all.insert(flag);
        }
        assert_eq!(all, EdgeSet::all());
        assert_eq!(all.bits(), 0x3FFF);
        assert_eq!(EdgeSet::RESERVED_MASK, 0xC000);
    }

    #[test]
    fn edge_set_operations() {
        let mut set = EdgeSet::empty();
        assert!(set.is_empty());
        assert!(set.contains(EdgeSet::empty()));
        set.insert(EdgeSet::IFACE);
        set |= EdgeSet::HOOK_IFACE;
        assert!(set.contains(EdgeSet::IFACE | EdgeSet::HOOK_IFACE));
        assert!(!set.contains(EdgeSet::HOOK_EXEC));
        assert!(!set.intersects(EdgeSet::HOOK_EXEC | EdgeSet::SEM));
        assert!(set.intersects(EdgeSet::HOOK_EXEC | EdgeSet::IFACE));
        let union = set.union(EdgeSet::SEM);
        assert_eq!(union.bits(), 0x0013);
        assert_eq!(union & EdgeSet::SEM, EdgeSet::SEM);
        let mut removed = union;
        removed.remove(EdgeSet::IFACE);
        assert_eq!(removed, EdgeSet::SEM | EdgeSet::HOOK_IFACE);
        assert_eq!(
            union.names().collect::<Vec<_>>(),
            ["IFACE", "SEM", "HOOK_IFACE"]
        );
        assert_eq!(format!("{union:?}"), "EdgeSet(IFACE | SEM | HOOK_IFACE)");
        assert_eq!(format!("{:?}", EdgeSet::empty()), "EdgeSet(empty)");
    }

    #[test]
    fn reserved_bits_are_rejected_or_masked() {
        assert_eq!(EdgeSet::from_bits_checked(0x3FFF), Some(EdgeSet::all()));
        assert_eq!(EdgeSet::from_bits_checked(0x4000), None);
        assert_eq!(EdgeSet::from_bits_checked(0x8001), None);
        assert_eq!(EdgeSet::from_bits_truncate(0xFFFF), EdgeSet::all());
        assert_eq!(EdgeSet::from_bits_truncate(0xC002), EdgeSet::SEM);
    }

    #[test]
    fn u16_conversions_roundtrip_and_reject_reserved_bits() {
        let set = EdgeSet::IFACE | EdgeSet::TEST;
        let raw = u16::from(set);
        assert_eq!(raw, 0x2001);
        assert_eq!(EdgeSet::try_from(raw), Ok(set));
        assert!(EdgeSet::try_from(0x4000_u16).is_err());
    }

    #[cfg(feature = "store")]
    #[test]
    fn serde_json_and_postcard_roundtrip() {
        let set = EdgeSet::REF_IMPL | EdgeSet::REF_SPEC | EdgeSet::PROOF;
        let json = serde_json::to_string(&set).expect("json");
        assert_eq!(json, set.bits().to_string());
        assert_eq!(serde_json::from_str::<EdgeSet>(&json).expect("decode"), set);
        assert!(serde_json::from_str::<EdgeSet>("49152").is_err());
        let bytes = postcard::to_allocvec(&set).expect("postcard");
        assert_eq!(
            postcard::from_bytes::<EdgeSet>(&bytes).expect("decode"),
            set
        );
        let bad = postcard::to_allocvec(&0x8000_u16).expect("postcard");
        assert!(postcard::from_bytes::<EdgeSet>(&bad).is_err());
    }
}
