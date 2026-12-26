//! Per-declaration [`ImportPin`] and pure-`BLAKE3` v2 digest helpers.

use serde::{Deserialize, Serialize};

use crate::{ArtifactKind, ContentDigest, update_len_prefixed};

use super::V2Error;
use super::edges::EdgeSet;

/// Format version folded into every v2 derive-key context (`kayo/v2/<kind>/<fmt_ver>`).
pub const V2_FMT_VER: u16 = 4;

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
    if let Some((prefix, hex)) = text.split_once(':') {
        if prefix != "blake3" {
            return Err(V2Error::Integrity(format!(
                "expected a blake3 digest, got `{text}`"
            )));
        }
        parse_hex32(hex).map(ContentDigest::from_bytes)
    } else {
        parse_hex32(text).map(ContentDigest::from_bytes)
    }
}

/// Serde adapter writing a `BLAKE3` [`ContentDigest`] as `blake3:<hex>` in human-readable
/// formats and as raw bytes otherwise.
pub mod b3 {
    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    use crate::ContentDigest;

    use super::{hex_lower, parse_blake3_digest};

    #[derive(Clone, Copy)]
    struct B3(ContentDigest);

    impl Serialize for B3 {
        fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
            if serializer.is_human_readable() {
                serializer.collect_str(&format_args!("blake3:{}", hex_lower(self.0.as_bytes())))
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

    /// Serializes a [`ContentDigest`] as `blake3:<hex>` (human-readable) or raw bytes.
    ///
    /// # Errors
    /// Propagates serializer errors.
    pub fn serialize<S: Serializer>(
        value: &ContentDigest,
        serializer: S,
    ) -> Result<S::Ok, S::Error> {
        B3(*value).serialize(serializer)
    }

    /// Deserializes a [`ContentDigest`] from `blake3:<hex>` (human-readable) or raw bytes.
    ///
    /// # Errors
    /// Propagates deserializer and digest-format errors.
    pub fn deserialize<'de, D: Deserializer<'de>>(
        deserializer: D,
    ) -> Result<ContentDigest, D::Error> {
        B3::deserialize(deserializer).map(|value| value.0)
    }

    /// Optional `blake3:<hex>` serde adapter.
    pub mod opt {
        use serde::{Deserialize, Deserializer, Serialize, Serializer};

        use crate::ContentDigest;

        use super::B3;

        /// Serializes an optional [`ContentDigest`].
        ///
        /// # Errors
        /// Propagates serializer errors.
        #[expect(
            clippy::ref_option,
            reason = "serde `with` adapters receive `&Option<T>`"
        )]
        pub fn serialize<S: Serializer>(
            value: &Option<ContentDigest>,
            serializer: S,
        ) -> Result<S::Ok, S::Error> {
            value.map(B3).serialize(serializer)
        }

        /// Deserializes an optional [`ContentDigest`].
        ///
        /// # Errors
        /// Propagates deserializer and digest-format errors.
        pub fn deserialize<'de, D: Deserializer<'de>>(
            deserializer: D,
        ) -> Result<Option<ContentDigest>, D::Error> {
            Ok(Option::<B3>::deserialize(deserializer)?.map(|value| value.0))
        }
    }
}

fn require_nonempty(label: &str, text: &str) -> Result<(), V2Error> {
    if text.is_empty() {
        return Err(V2Error::Invalid(format!("{label} must be non-empty")));
    }
    if text.chars().any(char::is_control) {
        return Err(V2Error::Invalid(format!(
            "{label} `{}` contains control characters",
            text.escape_debug()
        )));
    }
    Ok(())
}

/// Per-declaration import pin: the exact interface (and, for semantic edges, body) digest of
/// one imported declaration together with the typed edges the importer uses.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ImportPin {
    /// Resolved package identity.
    pub pkg_id: String,
    /// Fully qualified declaration path inside the package.
    pub decl_path: String,
    /// Interface digest of the declaration.
    #[serde(with = "b3")]
    pub def_interface: ContentDigest,
    /// Semantic (body) digest, required when [`EdgeSet::SEM`] is present.
    #[serde(default, with = "b3::opt")]
    pub def_semantic: Option<ContentDigest>,
    /// Typed edges from the importer to this declaration.
    pub edges: EdgeSet,
}

impl ImportPin {
    /// Returns `true` when an edge depends on the body of the declaration: every edge except
    /// [`EdgeSet::IFACE`] and [`EdgeSet::HOOK_IFACE`].
    #[must_use]
    pub const fn binds_semantic(&self) -> bool {
        !EdgeSet::IFACE
            .union(EdgeSet::HOOK_IFACE)
            .contains(self.edges)
    }

    /// Returns a copy without `def_semantic` unless [`Self::binds_semantic`].
    #[must_use]
    pub fn canonicalized(&self) -> Self {
        let mut out = self.clone();
        if !out.binds_semantic() {
            out.def_semantic = None;
        }
        out
    }

    /// Checks structural well-formedness.
    ///
    /// # Errors
    /// Returns [`V2Error::Invalid`] for empty identifiers, an empty edge set, or a
    /// [`EdgeSet::SEM`] edge without a semantic digest.
    pub fn validate(&self) -> Result<(), V2Error> {
        require_nonempty("import pin pkg_id", &self.pkg_id)?;
        require_nonempty("import pin decl_path", &self.decl_path)?;
        if self.edges.is_empty() {
            return Err(V2Error::Invalid(format!(
                "import pin `{}::{}` has an empty edge set",
                self.pkg_id, self.decl_path
            )));
        }
        if self.edges.contains(EdgeSet::SEM) && self.def_semantic.is_none() {
            return Err(V2Error::Invalid(format!(
                "import pin `{}::{}` has a SEM edge but no def_semantic digest",
                self.pkg_id, self.decl_path
            )));
        }
        Ok(())
    }

    /// Computes the `kayo/v2/ImportPin/<fmt_ver>` digest.
    ///
    /// `def_semantic` is an input only when [`Self::binds_semantic`], so a body edit of a
    /// declaration used through its interface alone keeps the digest.
    #[must_use]
    pub fn digest(&self) -> ContentDigest {
        let mut hasher = blake3::Hasher::new_derive_key(&v2_context(ArtifactKind::ImportPin, V2_FMT_VER));
        update_len_prefixed(&mut hasher, self.pkg_id.as_bytes());
        update_len_prefixed(&mut hasher, self.decl_path.as_bytes());
        hasher.update(self.def_interface.as_bytes());
        match self.def_semantic.as_ref().filter(|_| self.binds_semantic()) {
            Some(digest) => {
                hasher.update(&[1]);
                hasher.update(digest.as_bytes());
            }
            None => {
                hasher.update(&[0]);
            }
        }
        hasher.update(&self.edges.bits().to_le_bytes());
        ContentDigest::from_bytes(*hasher.finalize().as_bytes())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn d(byte: u8) -> ContentDigest {
        ContentDigest::from_bytes([byte; 32])
    }

    fn pin(decl: &str, edges: EdgeSet, sem: Option<u8>) -> ImportPin {
        ImportPin {
            pkg_id: "std".to_owned(),
            decl_path: decl.to_owned(),
            def_interface: d(decl.len().to_le_bytes()[0]),
            def_semantic: sem.map(d),
            edges,
        }
    }

    #[test]
    fn import_pin_validation_and_digest() {
        let good = pin("a::b", EdgeSet::IFACE | EdgeSet::SEM, Some(1));
        good.validate().expect("valid");
        assert!(pin("a::b", EdgeSet::SEM, None).validate().is_err());
        assert!(pin("a::b", EdgeSet::empty(), None).validate().is_err());
        assert!(pin("", EdgeSet::IFACE, None).validate().is_err());
        let mut changed = good.clone();
        changed.edges.insert(EdgeSet::TEST);
        assert_ne!(changed.digest(), good.digest());
        let mut body = good.clone();
        body.def_semantic = Some(d(2));
        assert_ne!(body.digest(), good.digest());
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
            ContentDigest::from_bytes(blake3::derive_key("kayo/v2/ImportPin/4", b"x"))
        );
        assert_ne!(a, crate::digest_bytes(b"x"));
    }

    #[test]
    fn parse_blake3_accepts_raw_or_prefixed() {
        let raw = "ab".repeat(32);
        let parsed = parse_blake3_digest(&raw).expect("raw");
        assert_eq!(
            parse_blake3_digest(&format!("blake3:{raw}")).expect("prefixed"),
            parsed
        );
        assert!(parse_blake3_digest(&format!("sha256:{raw}")).is_err());
        assert!(parse_blake3_digest(&"AB".repeat(32)).is_err());
    }
}
