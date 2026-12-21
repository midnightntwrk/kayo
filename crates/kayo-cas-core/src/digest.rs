//! Fixed-width 256-bit BLAKE3 [`ContentDigest`] shared by every content-addressed Kayo crate.

use std::fmt;

use serde::{Deserialize, Serialize};

/// Fixed-width 256-bit content digest used across bundles, caches, and oracles.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Serialize, Deserialize)]
pub struct ContentDigest([u8; 32]);

impl ContentDigest {
    /// Constructs a digest from raw bytes.
    #[must_use]
    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    /// Returns the raw 32-byte digest.
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

impl fmt::Debug for ContentDigest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ContentDigest({self})")
    }
}

impl fmt::Display for ContentDigest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for byte in self.0 {
            write!(f, "{byte:02x}")?;
        }
        Ok(())
    }
}

/// Computes the BLAKE3 [`ContentDigest`] of an arbitrary byte slice.
#[must_use]
pub fn digest_bytes(bytes: &[u8]) -> ContentDigest {
    let hash = blake3::hash(bytes);
    ContentDigest::from_bytes(*hash.as_bytes())
}

#[cfg(test)]
mod tests {
    use super::{ContentDigest, digest_bytes};

    #[test]
    fn content_digest_formats_as_lowercase_hex() {
        let mut bytes = [0_u8; 32];
        bytes[0] = 0xAB;
        bytes[31] = 0x01;
        let digest = ContentDigest::from_bytes(bytes);
        let hex = digest.to_string();
        assert_eq!(hex.len(), 64);
        assert!(hex.starts_with("ab"));
        assert!(hex.ends_with("01"));
        assert_eq!(format!("{digest:?}"), format!("ContentDigest({hex})"));
    }

    #[test]
    fn digest_bytes_matches_blake3() {
        assert_eq!(
            digest_bytes(b"kayo").as_bytes(),
            blake3::hash(b"kayo").as_bytes()
        );
    }
}
