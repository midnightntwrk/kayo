//! v2 hash boundary: `BLAKE3-256` derive-key digests for every internal artifact and RFC 6962
//! `SHA-256` Merkle hashing strictly at the external C2SP transparency-log boundary.

use std::fmt;
use std::str::FromStr;

use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use sha2::{Digest as _, Sha256};

use crate::{ArtifactKind, ContentDigest};

use super::V2Error;

/// Format version folded into every v2 derive-key context (`kayo/v2/<kind>/<fmt_ver>`).
pub const V2_FMT_VER: u16 = 3;

/// RFC 6962 leaf-hash domain prefix.
pub const RFC6962_LEAF_PREFIX: u8 = 0x00;

/// RFC 6962 interior-node domain prefix.
pub const RFC6962_NODE_PREFIX: u8 = 0x01;

/// Hash algorithm tag carried by a serialized [`TaggedDigest`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum DigestAlg {
    /// `BLAKE3-256`, used for every internal digest.
    Blake3 = 1,
    /// `SHA-256`, used only at the C2SP transparency boundary.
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

/// Returns the v2 derive-key context string `kayo/v2/<kind>/<fmt_ver>`.
#[must_use]
pub fn v2_context(kind: ArtifactKind, fmt_ver: u16) -> String {
    format!("kayo/v2/{}/{fmt_ver}", kind.name())
}

/// Computes a `BLAKE3` derive-key digest of `payload` under the domain `context`.
#[must_use]
pub fn derive_key_blake3(context: &str, payload: &[u8]) -> ContentDigest {
    ContentDigest::from_bytes(blake3::derive_key(context, payload))
}

/// Computes the `BLAKE3` derive-key digest of `payload` under `kayo/v2/<kind>/<V2_FMT_VER>`.
#[must_use]
pub fn derive_kind_digest(kind: ArtifactKind, payload: &[u8]) -> ContentDigest {
    derive_key_blake3(&v2_context(kind, V2_FMT_VER), payload)
}

/// Computes the RFC 6962 leaf hash `SHA-256(0x00 || leaf)`.
#[must_use]
pub fn rfc6962_leaf_hash(leaf: &[u8]) -> [u8; 32] {
    let mut hasher = Sha256::new();
    hasher.update([RFC6962_LEAF_PREFIX]);
    hasher.update(leaf);
    hasher.finalize().into()
}

/// Computes the RFC 6962 interior node hash `SHA-256(0x01 || left || right)`.
#[must_use]
pub fn rfc6962_node_hash(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut hasher = Sha256::new();
    hasher.update([RFC6962_NODE_PREFIX]);
    hasher.update(left);
    hasher.update(right);
    hasher.finalize().into()
}

/// Returns the largest power of two strictly less than `n` (`n >= 2`).
const fn split_point(n: usize) -> usize {
    let mut k = 1;
    while k << 1 < n {
        k <<= 1;
    }
    k
}

/// Computes the RFC 6962 Merkle tree hash over already-computed leaf hashes; the empty tree
/// hashes to `SHA-256("")`.
#[must_use]
pub fn rfc6962_root(leaf_hashes: &[[u8; 32]]) -> [u8; 32] {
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

/// Generates the RFC 6962 audit path for the leaf at `index`, or `None` if out of range.
#[must_use]
pub fn rfc6962_inclusion_proof(leaf_hashes: &[[u8; 32]], index: usize) -> Option<Vec<[u8; 32]>> {
    if index >= leaf_hashes.len() {
        return None;
    }
    let mut path = Vec::new();
    inclusion_path_into(leaf_hashes, index, &mut path);
    Some(path)
}

fn inclusion_path_into(leaf_hashes: &[[u8; 32]], index: usize, path: &mut Vec<[u8; 32]>) {
    if leaf_hashes.len() <= 1 {
        return;
    }
    let k = split_point(leaf_hashes.len());
    if index < k {
        inclusion_path_into(&leaf_hashes[..k], index, path);
        path.push(rfc6962_root(&leaf_hashes[k..]));
    } else {
        inclusion_path_into(&leaf_hashes[k..], index - k, path);
        path.push(rfc6962_root(&leaf_hashes[..k]));
    }
}

/// Verifies an RFC 6962 / RFC 9162 §2.1.3.2 inclusion proof of `leaf_hash` at `index` in a
/// tree of `tree_size` leaves with root `root`.
#[must_use]
pub fn rfc6962_verify_inclusion(
    leaf_hash: &[u8; 32],
    index: u64,
    tree_size: u64,
    proof: &[[u8; 32]],
    root: &[u8; 32],
) -> bool {
    if index >= tree_size {
        return false;
    }
    let mut fn_ = index;
    let mut sn = tree_size - 1;
    let mut r = *leaf_hash;
    for p in proof {
        if sn == 0 {
            return false;
        }
        if fn_ & 1 == 1 || fn_ == sn {
            r = rfc6962_node_hash(p, &r);
            if fn_ & 1 == 0 {
                while fn_ & 1 == 0 && fn_ != 0 {
                    fn_ >>= 1;
                    sn >>= 1;
                }
            }
        } else {
            r = rfc6962_node_hash(&r, p);
        }
        fn_ >>= 1;
        sn >>= 1;
    }
    sn == 0 && &r == root
}

/// Generates the RFC 9162 §2.1.4.1 consistency proof between the tree of the first
/// `first_size` leaves and the whole tree, or `None` if `first_size` exceeds the tree.
///
/// The proof is empty when `first_size` is zero or the whole tree.
#[must_use]
pub fn rfc9162_consistency_proof(
    leaf_hashes: &[[u8; 32]],
    first_size: usize,
) -> Option<Vec<[u8; 32]>> {
    if first_size > leaf_hashes.len() {
        return None;
    }
    let mut path = Vec::new();
    if first_size > 0 {
        consistency_path_into(leaf_hashes, first_size, true, &mut path);
    }
    Some(path)
}

fn consistency_path_into(
    leaf_hashes: &[[u8; 32]],
    first_size: usize,
    complete: bool,
    path: &mut Vec<[u8; 32]>,
) {
    if first_size == leaf_hashes.len() {
        if !complete {
            path.push(rfc6962_root(leaf_hashes));
        }
        return;
    }
    let k = split_point(leaf_hashes.len());
    if first_size <= k {
        consistency_path_into(&leaf_hashes[..k], first_size, complete, path);
        path.push(rfc6962_root(&leaf_hashes[k..]));
    } else {
        consistency_path_into(&leaf_hashes[k..], first_size - k, false, path);
        path.push(rfc6962_root(&leaf_hashes[..k]));
    }
}

/// Verifies an RFC 9162 §2.1.4.2 consistency proof that the tree of `first_size` leaves with
/// root `first_root` is a prefix of the tree of `second_size` leaves with root `second_root`.
///
/// Equal sizes require equal roots and an empty proof; an empty first tree requires the
/// empty-tree root and an empty proof.
#[must_use]
pub fn verify_consistency_proof(
    first_size: u64,
    second_size: u64,
    first_root: &[u8; 32],
    second_root: &[u8; 32],
    proof: &[[u8; 32]],
) -> bool {
    if first_size > second_size {
        return false;
    }
    if first_size == second_size {
        return proof.is_empty() && first_root == second_root;
    }
    if first_size == 0 {
        return proof.is_empty() && *first_root == rfc6962_root(&[]);
    }
    let (seed, rest) = if first_size.is_power_of_two() {
        (first_root, proof)
    } else {
        let Some((seed, rest)) = proof.split_first() else {
            return false;
        };
        (seed, rest)
    };
    let shift = (first_size - 1).trailing_ones();
    let mut fn_ = (first_size - 1) >> shift;
    let mut sn = (second_size - 1) >> shift;
    let mut fr = *seed;
    let mut sr = *seed;
    for c in rest {
        if sn == 0 {
            return false;
        }
        if fn_ & 1 == 1 || fn_ == sn {
            fr = rfc6962_node_hash(c, &fr);
            sr = rfc6962_node_hash(c, &sr);
            while fn_ & 1 == 0 && fn_ != 0 {
                fn_ >>= 1;
                sn >>= 1;
            }
        } else {
            sr = rfc6962_node_hash(&sr, c);
        }
        fn_ >>= 1;
        sn >>= 1;
    }
    sn == 0 && fr == *first_root && sr == *second_root
}

/// Encodes `bytes` as lower-case hexadecimal.
#[must_use]
pub fn hex_lower(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        out.push(char::from(DIGITS[usize::from(byte >> 4)]));
        out.push(char::from(DIGITS[usize::from(byte & 0x0f)]));
    }
    out
}

/// Parses exactly 64 lower-case hexadecimal characters into 32 bytes.
///
/// # Errors
/// Returns [`V2Error::Integrity`] on bad length or any non-lower-hex character.
pub fn parse_hex32(hex: &str) -> Result<[u8; 32], V2Error> {
    let raw = hex.as_bytes();
    if raw.len() != 64 {
        return Err(V2Error::Integrity(format!(
            "invalid digest length {} (expected 64 lower-hex characters)",
            raw.len()
        )));
    }
    let nibble = |byte: u8| match byte {
        b'0'..=b'9' => Ok(byte - b'0'),
        b'a'..=b'f' => Ok(byte - b'a' + 10),
        _ => Err(V2Error::Integrity(format!(
            "invalid lower-hex digest byte 0x{byte:02x}"
        ))),
    };
    let mut out = [0_u8; 32];
    for (slot, pair) in out.iter_mut().zip(raw.as_chunks::<2>().0) {
        *slot = (nibble(pair[0])? << 4) | nibble(pair[1])?;
    }
    Ok(out)
}

/// Parses a lower-hex `BLAKE3` digest, accepting an optional `blake3:` prefix.
///
/// # Errors
/// Returns [`V2Error::Integrity`] on malformed input or a non-`BLAKE3` prefix.
pub fn parse_blake3_digest(text: &str) -> Result<ContentDigest, V2Error> {
    if text.contains(':') {
        let tagged: TaggedDigest = text.parse()?;
        tagged
            .as_blake3()
            .ok_or_else(|| V2Error::Integrity(format!("expected a blake3 digest, got `{text}`")))
    } else {
        parse_hex32(text).map(ContentDigest::from_bytes)
    }
}

/// Encodes `bytes` with the standard padded base64 alphabet (RFC 4648 §4), as used in C2SP
/// checkpoint bodies.
#[must_use]
pub fn base64_std(bytes: &[u8]) -> String {
    const ALPHABET: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity(bytes.len().div_ceil(3) * 4);
    for chunk in bytes.chunks(3) {
        let b0 = chunk[0];
        let b1 = chunk.get(1).copied().unwrap_or(0);
        let b2 = chunk.get(2).copied().unwrap_or(0);
        let triple = (u32::from(b0) << 16) | (u32::from(b1) << 8) | u32::from(b2);
        let sextet = |shift: u32| char::from(ALPHABET[((triple >> shift) & 0x3f) as usize]);
        out.push(sextet(18));
        out.push(sextet(12));
        out.push(if chunk.len() > 1 { sextet(6) } else { '=' });
        out.push(if chunk.len() > 2 { sextet(0) } else { '=' });
    }
    out
}

/// Serde adapter writing a `BLAKE3` [`ContentDigest`] as `blake3:<hex>` in human-readable
/// formats and as raw bytes otherwise.
pub(crate) mod b3 {
    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    use crate::ContentDigest;

    use super::{TaggedDigest, parse_blake3_digest};

    #[derive(Clone, Copy)]
    pub(crate) struct B3(pub(crate) ContentDigest);

    impl Serialize for B3 {
        fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
            if serializer.is_human_readable() {
                serializer.collect_str(&TaggedDigest::blake3(self.0))
            } else {
                self.0.serialize(serializer)
            }
        }
    }

    impl<'de> Deserialize<'de> for B3 {
        fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
            if deserializer.is_human_readable() {
                let text = String::deserialize(deserializer)?;
                parse_blake3_digest(&text)
                    .map(B3)
                    .map_err(serde::de::Error::custom)
            } else {
                ContentDigest::deserialize(deserializer).map(B3)
            }
        }
    }

    pub(crate) fn serialize<S: Serializer>(
        value: &ContentDigest,
        serializer: S,
    ) -> Result<S::Ok, S::Error> {
        B3(*value).serialize(serializer)
    }

    pub(crate) fn deserialize<'de, D: Deserializer<'de>>(
        deserializer: D,
    ) -> Result<ContentDigest, D::Error> {
        B3::deserialize(deserializer).map(|value| value.0)
    }

    pub(crate) mod opt {
        use serde::{Deserialize, Deserializer, Serialize, Serializer};

        use crate::ContentDigest;

        use super::B3;

        #[expect(
            clippy::ref_option,
            reason = "serde `with` adapters receive `&Option<T>`"
        )]
        pub(crate) fn serialize<S: Serializer>(
            value: &Option<ContentDigest>,
            serializer: S,
        ) -> Result<S::Ok, S::Error> {
            value.map(B3).serialize(serializer)
        }

        pub(crate) fn deserialize<'de, D: Deserializer<'de>>(
            deserializer: D,
        ) -> Result<Option<ContentDigest>, D::Error> {
            Ok(Option::<B3>::deserialize(deserializer)?.map(|value| value.0))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn h(hex: &str) -> [u8; 32] {
        parse_hex32(hex).expect("hex")
    }

    fn vector_leaves() -> Vec<Vec<u8>> {
        vec![
            vec![],
            vec![0x00],
            vec![0x10],
            vec![0x20, 0x21],
            vec![0x30, 0x31],
            vec![0x40, 0x41, 0x42, 0x43],
            (0x50..0x58).collect(),
            (0x60..0x70).collect(),
        ]
    }

    #[test]
    fn rfc6962_roots_match_certificate_transparency_vectors() {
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
        let hashes: Vec<[u8; 32]> = vector_leaves()
            .iter()
            .map(|leaf| rfc6962_leaf_hash(leaf))
            .collect();
        for (size, root) in expected.iter().enumerate() {
            assert_eq!(rfc6962_root(&hashes[..size]), h(root), "tree size {size}");
        }
    }

    #[test]
    fn rfc6962_inclusion_proofs_match_vectors_and_verify() {
        let hashes: Vec<[u8; 32]> = vector_leaves()
            .iter()
            .map(|leaf| rfc6962_leaf_hash(leaf))
            .collect();
        assert_eq!(
            rfc6962_inclusion_proof(&hashes, 0).expect("in range"),
            vec![
                h("96a296d224f285c67bee93c30f8a309157f0daa35dc5b87e410b78630a09cfc7"),
                h("5f083f0a1a33ca076a95279832580db3e0ef4584bdff1f54c8a360f50de3031e"),
                h("6b47aaf29ee3c2af9af889bc1fb9254dabd31177f16232dd6aab035ca39bf6e4"),
            ]
        );
        assert_eq!(
            rfc6962_inclusion_proof(&hashes[..7], 5).expect("in range"),
            vec![
                h("bc1a0643b12e4d2d7c77918f44e0f4f79a838b6cf9ec5b5c283e1f4d88599e6b"),
                h("b08693ec2e721597130641e8211e7eedccb4c26413963eee6c1e2ed16ffb1a5f"),
                h("d37ee418976dd95753c1c73862b9398fa2a2cf9b4ff0fdfe8b30cd95209614b7"),
            ]
        );
        for size in 1..=hashes.len() {
            let tree = &hashes[..size];
            let root = rfc6962_root(tree);
            let size_u64 = u64::try_from(size).expect("size");
            for index in 0..size {
                let proof = rfc6962_inclusion_proof(tree, index).expect("in range");
                let index_u64 = u64::try_from(index).expect("index");
                assert!(rfc6962_verify_inclusion(
                    &tree[index],
                    index_u64,
                    size_u64,
                    &proof,
                    &root
                ));
                let other = (index + 1) % size;
                if other != index {
                    assert!(!rfc6962_verify_inclusion(
                        &tree[other],
                        index_u64,
                        size_u64,
                        &proof,
                        &root
                    ));
                }
                let mut wrong_root = root;
                wrong_root[0] ^= 1;
                assert!(!rfc6962_verify_inclusion(
                    &tree[index],
                    index_u64,
                    size_u64,
                    &proof,
                    &wrong_root
                ));
                if size > 1 {
                    assert!(!rfc6962_verify_inclusion(
                        &tree[index],
                        index_u64,
                        size_u64,
                        &proof,
                        &rfc6962_root(&tree[..size - 1])
                    ));
                }
                if let Some((_, shorter)) = proof.split_last() {
                    assert!(!rfc6962_verify_inclusion(
                        &tree[index],
                        index_u64,
                        size_u64,
                        shorter,
                        &root
                    ));
                }
            }
            assert_eq!(rfc6962_inclusion_proof(tree, size), None);
            assert!(!rfc6962_verify_inclusion(
                &tree[0],
                size_u64,
                size_u64,
                &[],
                &root
            ));
        }
    }

    #[test]
    fn rfc9162_consistency_proofs_match_vectors_and_verify() {
        let hashes: Vec<[u8; 32]> = vector_leaves()
            .iter()
            .map(|leaf| rfc6962_leaf_hash(leaf))
            .collect();
        assert_eq!(
            rfc9162_consistency_proof(&hashes, 1).expect("in range"),
            vec![
                h("96a296d224f285c67bee93c30f8a309157f0daa35dc5b87e410b78630a09cfc7"),
                h("5f083f0a1a33ca076a95279832580db3e0ef4584bdff1f54c8a360f50de3031e"),
                h("6b47aaf29ee3c2af9af889bc1fb9254dabd31177f16232dd6aab035ca39bf6e4"),
            ]
        );
        assert_eq!(
            rfc9162_consistency_proof(&hashes, 6).expect("in range"),
            vec![
                h("0ebc5d3437fbe2db158b9f126a1d118e308181031d0a949f8dededebc558ef6a"),
                h("ca854ea128ed050b41b35ffc1b87b8eb2bde461e9e3b5596ece6b9d5975a0ae0"),
                h("d37ee418976dd95753c1c73862b9398fa2a2cf9b4ff0fdfe8b30cd95209614b7"),
            ]
        );
        assert_eq!(rfc9162_consistency_proof(&hashes, 9), None);

        let leaves: Vec<[u8; 32]> = (0_u8..20).map(|i| rfc6962_leaf_hash(&[i])).collect();
        let size = |n: usize| u64::try_from(n).expect("size");
        for second in 0..=leaves.len() {
            let second_root = rfc6962_root(&leaves[..second]);
            for first in 0..=second {
                let first_root = rfc6962_root(&leaves[..first]);
                let proof =
                    rfc9162_consistency_proof(&leaves[..second], first).expect("in range");
                let check = |first_root: &[u8; 32], second_root: &[u8; 32], proof: &[[u8; 32]]| {
                    verify_consistency_proof(
                        size(first),
                        size(second),
                        first_root,
                        second_root,
                        proof,
                    )
                };
                assert!(check(&first_root, &second_root, &proof), "{first} -> {second}");
                let mut wrong = first_root;
                wrong[0] ^= 1;
                assert!(!check(&wrong, &second_root, &proof), "{first} -> {second}");
                let mut long = proof.clone();
                long.push([0; 32]);
                assert!(!check(&first_root, &second_root, &long), "{first} -> {second}");
                if first > 0 && first < second {
                    let mut wrong = second_root;
                    wrong[0] ^= 1;
                    assert!(!check(&first_root, &wrong, &proof), "{first} -> {second}");
                    assert!(!check(&first_root, &second_root, &proof[1..]));
                    assert!(!check(&first_root, &second_root, &[]));
                    for index in 0..proof.len() {
                        let mut bad = proof.clone();
                        bad[index][0] ^= 1;
                        assert!(!check(&first_root, &second_root, &bad));
                    }
                }
                if first < second {
                    assert!(!verify_consistency_proof(
                        size(second),
                        size(first),
                        &second_root,
                        &first_root,
                        &proof
                    ));
                }
            }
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
        assert!(parse_blake3_digest(&sha.to_string()).is_err());
    }

    #[test]
    fn derive_key_contexts_are_domain_separated() {
        assert_eq!(
            v2_context(ArtifactKind::ImportPin, 1),
            "kayo/v2/ImportPin/1"
        );
        let a = derive_kind_digest(ArtifactKind::ImportPin, b"x");
        let b = derive_kind_digest(ArtifactKind::JudgeKey, b"x");
        assert_ne!(a, b);
        assert_eq!(
            a,
            ContentDigest::from_bytes(blake3::derive_key("kayo/v2/ImportPin/3", b"x"))
        );
        assert_ne!(a, crate::digest_bytes(b"x"));
    }

    #[test]
    fn base64_matches_rfc4648_vectors() {
        let cases: [(&[u8], &str); 7] = [
            (b"", ""),
            (b"f", "Zg=="),
            (b"fo", "Zm8="),
            (b"foo", "Zm9v"),
            (b"foob", "Zm9vYg=="),
            (b"fooba", "Zm9vYmE="),
            (b"foobar", "Zm9vYmFy"),
        ];
        for (input, expected) in cases {
            assert_eq!(base64_std(input), expected);
        }
    }
}
