//! v2 tagged digests (`BLAKE3` + boundary `SHA-256`) and RFC 6962 root hashing.

use std::fmt;
use std::str::FromStr;

use kayo_cas_core::ContentDigest;
use kayo_cas_core::v2::{V2Error, hex_lower, parse_hex32};
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

/// RFC 6962 leaf-hash domain prefix.
#[cfg(not(target_arch = "wasm32"))]
pub const RFC6962_LEAF_PREFIX: u8 = 0x00;

/// RFC 6962 interior-node domain prefix.
#[cfg(not(target_arch = "wasm32"))]
pub const RFC6962_NODE_PREFIX: u8 = 0x01;

/// Hash algorithm tag carried by a serialized [`TaggedDigest`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum DigestAlg {
    /// `BLAKE3-256`, used for every internal digest.
    Blake3 = 1,
    /// `SHA-256`, used only at the transparency-log checkpoint boundary.
    Sha256 = 2,
}

impl DigestAlg {
    /// Returns the stable wire tag.
    #[must_use]
    pub const fn tag(self) -> u8 {
        self as u8
    }

    /// Resolves an algorithm from its stable wire tag.
    #[must_use]
    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::Blake3),
            2 => Some(Self::Sha256),
            _ => None,
        }
    }

    /// Returns the lower-case textual prefix (`blake3` or `sha256`).
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Blake3 => "blake3",
            Self::Sha256 => "sha256",
        }
    }
}

/// Algorithm-tagged 256-bit digest (`Digest { alg: u8, bytes: [u8; 32] }` on the wire).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TaggedDigest {
    /// Hash algorithm.
    pub alg: DigestAlg,
    /// Raw digest bytes.
    pub bytes: [u8; 32],
}

impl TaggedDigest {
    /// Tags an internal `BLAKE3` [`ContentDigest`].
    #[must_use]
    pub const fn blake3(digest: ContentDigest) -> Self {
        Self {
            alg: DigestAlg::Blake3,
            bytes: *digest.as_bytes(),
        }
    }

    /// Tags a boundary `SHA-256` digest.
    #[must_use]
    pub const fn sha256(bytes: [u8; 32]) -> Self {
        Self {
            alg: DigestAlg::Sha256,
            bytes,
        }
    }

    /// Returns the `BLAKE3` [`ContentDigest`], or `None` for a `SHA-256` digest.
    #[must_use]
    pub const fn as_blake3(&self) -> Option<ContentDigest> {
        match self.alg {
            DigestAlg::Blake3 => Some(ContentDigest::from_bytes(self.bytes)),
            DigestAlg::Sha256 => None,
        }
    }

    /// Encodes as `alg || bytes` (33 bytes).
    #[must_use]
    pub fn to_wire(&self) -> [u8; 33] {
        let mut out = [0_u8; 33];
        out[0] = self.alg.tag();
        out[1..].copy_from_slice(&self.bytes);
        out
    }

    /// Decodes from `alg || bytes` (33 bytes).
    ///
    /// # Errors
    /// Returns [`V2Error::Integrity`] on an unknown algorithm tag.
    pub fn from_wire(wire: &[u8; 33]) -> Result<Self, V2Error> {
        let alg = DigestAlg::from_tag(wire[0]).ok_or_else(|| {
            V2Error::Integrity(format!("unknown digest algorithm tag {}", wire[0]))
        })?;
        let mut bytes = [0_u8; 32];
        bytes.copy_from_slice(&wire[1..]);
        Ok(Self { alg, bytes })
    }
}

impl fmt::Display for TaggedDigest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.alg.name(), hex_lower(&self.bytes))
    }
}

impl fmt::Debug for TaggedDigest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "TaggedDigest({self})")
    }
}

impl FromStr for TaggedDigest {
    type Err = V2Error;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        let (prefix, hex) = text
            .split_once(':')
            .ok_or_else(|| V2Error::Integrity(format!("digest `{text}` lacks an `alg:` prefix")))?;
        let alg = match prefix {
            "blake3" => DigestAlg::Blake3,
            "sha256" => DigestAlg::Sha256,
            other => {
                return Err(V2Error::Integrity(format!(
                    "unknown digest algorithm `{other}`"
                )));
            }
        };
        Ok(Self {
            alg,
            bytes: parse_hex32(hex)?,
        })
    }
}

impl Serialize for TaggedDigest {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        if serializer.is_human_readable() {
            serializer.collect_str(self)
        } else {
            (self.alg.tag(), self.bytes).serialize(serializer)
        }
    }
}

impl<'de> Deserialize<'de> for TaggedDigest {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        if deserializer.is_human_readable() {
            let text = String::deserialize(deserializer)?;
            text.parse().map_err(D::Error::custom)
        } else {
            let (tag, bytes) = <(u8, [u8; 32])>::deserialize(deserializer)?;
            let alg = DigestAlg::from_tag(tag)
                .ok_or_else(|| D::Error::custom(format!("unknown digest algorithm tag {tag}")))?;
            Ok(Self { alg, bytes })
        }
    }
}

/// Computes the RFC 6962 leaf hash `SHA-256(0x00 || leaf)`.
#[cfg(not(target_arch = "wasm32"))]
#[must_use]
pub fn rfc6962_leaf_hash(leaf: &[u8]) -> [u8; 32] {
    use sha2::{Digest as _, Sha256};
    let mut hasher = Sha256::new();
    hasher.update([RFC6962_LEAF_PREFIX]);
    hasher.update(leaf);
    hasher.finalize().into()
}

/// Computes the RFC 6962 interior node hash `SHA-256(0x01 || left || right)`.
#[cfg(not(target_arch = "wasm32"))]
#[must_use]
pub fn rfc6962_node_hash(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    use sha2::{Digest as _, Sha256};
    let mut hasher = Sha256::new();
    hasher.update([RFC6962_NODE_PREFIX]);
    hasher.update(left);
    hasher.update(right);
    hasher.finalize().into()
}

/// Returns the largest power of two strictly less than `n` (`n >= 2`).
#[cfg(not(target_arch = "wasm32"))]
const fn split_point(n: usize) -> usize {
    let mut k = 1;
    while k << 1 < n {
        k <<= 1;
    }
    k
}

/// Computes the RFC 6962 Merkle tree hash over already-computed leaf hashes; the empty tree
/// hashes to `SHA-256("")`.
#[cfg(not(target_arch = "wasm32"))]
#[must_use]
pub fn rfc6962_root(leaf_hashes: &[[u8; 32]]) -> [u8; 32] {
    use sha2::{Digest as _, Sha256};
    match leaf_hashes {
        [] => Sha256::digest([]).into(),
        [only] => *only,
        _ => {
            let k = split_point(leaf_hashes.len());
            rfc6962_node_hash(
                &rfc6962_root(&leaf_hashes[..k]),
                &rfc6962_root(&leaf_hashes[k..]),
            )
        }
    }
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::*;

    fn h(hex: &str) -> [u8; 32] {
        parse_hex32(hex).expect("hex")
    }

    #[test]
    fn rfc6962_roots_match_certificate_transparency_vectors() {
        let leaves: Vec<Vec<u8>> = vec![
            vec![],
            vec![0x00],
            vec![0x10],
            vec![0x20, 0x21],
            vec![0x30, 0x31],
            vec![0x40, 0x41, 0x42, 0x43],
            (0x50..0x58).collect(),
            (0x60..0x70).collect(),
        ];
        let expected = [
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
            "6e340b9cffb37a989ca544e6bb780a2c78901d3fb33738768511a30617afa01d",
            "fac54203e7cc696cf0dfcb42c92a1d9dbaf70ad9e621f4bd8d98662f00e3c125",
            "aeb6bcfe274b70a14fb067a5e5578264db0fa9b51af5e0ba159158f329e06e77",
            "d37ee418976dd95753c1c73862b9398fa2a2cf9b4ff0fdfe8b30cd95209614b7",
            "4e3bbb1f7b478dcfe71fb631631519a3bca12c9aefca1612bfce4c13a86264d4",
            "76e67dadbcdf1e10e1b74ddc608abd2f98dfb16fbce75277b5232a127f2087ef",
            "ddb89be403809e325750d3d263cd78929c2942b7942a34b77e122c9594a74c8c",
            "5dc9da79a70659a9ad559cb701ded9a2ab9d823aad2f4960cfe370eff4604328",
        ];
        let hashes: Vec<[u8; 32]> = leaves.iter().map(|leaf| rfc6962_leaf_hash(leaf)).collect();
        for (size, root) in expected.iter().enumerate() {
            assert_eq!(rfc6962_root(&hashes[..size]), h(root), "tree size {size}");
        }
    }

    #[test]
    fn tagged_digest_text_and_wire_roundtrip() {
        let b3 = TaggedDigest::blake3(ContentDigest::from_bytes([0xab; 32]));
        let text = b3.to_string();
        assert_eq!(text, format!("blake3:{}", "ab".repeat(32)));
        assert_eq!(text.parse::<TaggedDigest>().expect("parse"), b3);
        let sha = TaggedDigest::sha256([7; 32]);
        assert_eq!(TaggedDigest::from_wire(&sha.to_wire()).expect("wire"), sha);
        assert_eq!(sha.to_wire()[0], 2);
        assert_eq!(b3.to_wire()[0], 1);
        assert!(sha.as_blake3().is_none());
        assert!("md5:00".parse::<TaggedDigest>().is_err());
        assert!(
            format!("blake3:{}", "AB".repeat(32))
                .parse::<TaggedDigest>()
                .is_err()
        );
        let mut bad = sha.to_wire();
        bad[0] = 9;
        assert!(TaggedDigest::from_wire(&bad).is_err());
    }
}
