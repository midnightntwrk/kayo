//! The validated `[package] name` newtype.

use std::fmt;
use std::str::FromStr;

use serde::{Deserialize, Serialize};
use thiserror::Error;

/// Maximum length of a [`PackageName`] in bytes.
pub const PACKAGE_NAME_MAX_LEN: usize = 64;

/// A package name matching `[A-Za-z][A-Za-z0-9_-]{0,63}`.
///
/// The grammar excludes path separators, `.`, `..`, NUL and every other byte that could change
/// the meaning of a path, so a [`PackageName`] is safe as a single path component or identifier.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(try_from = "String", into = "String")]
pub struct PackageName(String);

/// A string that is not a valid [`PackageName`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum PackageNameError {
    /// The name is empty.
    #[error("package name is empty")]
    Empty,
    /// The name is longer than [`PACKAGE_NAME_MAX_LEN`] bytes.
    #[error("package name {0:?} is longer than 64 bytes")]
    TooLong(String),
    /// The name does not start with an ASCII letter.
    #[error("package name {0:?} must start with an ASCII letter")]
    InvalidStart(String),
    /// The name contains a byte outside `[A-Za-z0-9_-]`.
    #[error("package name {name:?} contains byte 0x{byte:02x}; expected only [A-Za-z0-9_-]")]
    InvalidByte {
        /// Rejected name.
        name: String,
        /// First offending byte.
        byte: u8,
    },
}

impl PackageName {
    /// Validates `raw` as a package name.
    ///
    /// # Errors
    /// Returns [`PackageNameError`] when `raw` does not match `[A-Za-z][A-Za-z0-9_-]{0,63}`.
    pub fn parse(raw: &str) -> Result<Self, PackageNameError> {
        let Some(&first) = raw.as_bytes().first() else {
            return Err(PackageNameError::Empty);
        };
        if raw.len() > PACKAGE_NAME_MAX_LEN {
            return Err(PackageNameError::TooLong(raw.to_owned()));
        }
        if !first.is_ascii_alphabetic() {
            return Err(PackageNameError::InvalidStart(raw.to_owned()));
        }
        if let Some(byte) = raw
            .bytes()
            .find(|b| !(b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-')))
        {
            return Err(PackageNameError::InvalidByte {
                name: raw.to_owned(),
                byte,
            });
        }
        Ok(Self(raw.to_owned()))
    }

    /// Returns the name.
    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }

    /// Returns the owned name.
    #[must_use]
    pub fn into_string(self) -> String {
        self.0
    }
}

impl fmt::Display for PackageName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl AsRef<str> for PackageName {
    fn as_ref(&self) -> &str {
        &self.0
    }
}

impl FromStr for PackageName {
    type Err = PackageNameError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::parse(s)
    }
}

impl TryFrom<String> for PackageName {
    type Error = PackageNameError;

    fn try_from(value: String) -> Result<Self, Self::Error> {
        Self::parse(&value)
    }
}

impl TryFrom<&str> for PackageName {
    type Error = PackageNameError;

    fn try_from(value: &str) -> Result<Self, Self::Error> {
        Self::parse(value)
    }
}

impl From<PackageName> for String {
    fn from(name: PackageName) -> Self {
        name.0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn accepts_the_grammar() {
        let max = format!("a{}", "b".repeat(63));
        for ok in ["a", "Demo", "my-pkg_2", "x0", max.as_str()] {
            let name = PackageName::parse(ok).expect(ok);
            assert_eq!(name.as_str(), ok);
            assert_eq!(name.to_string(), ok);
        }
    }

    #[test]
    fn rejects_traversal_separators_and_garbage() {
        let too_long = "a".repeat(65);
        assert_eq!(PackageName::parse(""), Err(PackageNameError::Empty));
        assert!(matches!(
            PackageName::parse(&too_long),
            Err(PackageNameError::TooLong(_))
        ));
        for bad_start in ["..", ".", "1abc", "-x", "_x", "/abs"] {
            assert!(
                matches!(
                    PackageName::parse(bad_start),
                    Err(PackageNameError::InvalidStart(_))
                ),
                "{bad_start:?}"
            );
        }
        for (bad, byte) in [
            ("a/b", b'/'),
            ("a\\b", b'\\'),
            ("a..b", b'.'),
            ("a\0b", 0),
            ("a b", b' '),
            ("añ", 0xc3),
        ] {
            assert_eq!(
                PackageName::parse(bad),
                Err(PackageNameError::InvalidByte {
                    name: bad.to_owned(),
                    byte
                }),
                "{bad:?}"
            );
        }
    }

    #[test]
    fn serde_validates_on_deserialize() {
        let name: PackageName = serde_json::from_str("\"demo\"").expect("valid");
        assert_eq!(name.as_str(), "demo");
        assert_eq!(serde_json::to_string(&name).expect("ser"), "\"demo\"");
        assert!(serde_json::from_str::<PackageName>("\"../etc\"").is_err());
        assert_eq!("demo".parse::<PackageName>(), Ok(name));
    }
}
