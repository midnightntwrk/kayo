//! The per-user cache layout and the explicit cache mode.

use std::ffi::OsString;
use std::path::{Path, PathBuf};

/// Whether a command may use a persistent cache.
///
/// `--no-cache` resolves to [`CacheMode::Disabled`]; consumers must then bypass every persistent
/// cache and must never fall back to an implicit (for example repository-relative `.kayo/`)
/// directory.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CacheMode {
    /// No persistent cache is read or written.
    Disabled,
    /// The explicitly resolved cache directory.
    Dir(PathBuf),
}

impl CacheMode {
    /// Returns the cache directory, or `None` when disabled.
    #[must_use]
    pub fn dir(&self) -> Option<&Path> {
        match self {
            Self::Disabled => None,
            Self::Dir(dir) => Some(dir),
        }
    }

    /// Returns `true` for [`Self::Disabled`].
    #[must_use]
    pub const fn is_disabled(&self) -> bool {
        matches!(self, Self::Disabled)
    }
}

/// The single per-user cache root (`$KAYO_CACHE_DIR`, `$XDG_CACHE_HOME/kayo`, or
/// `$HOME/.cache/kayo`) and the fixed location of every cache family beneath it.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CacheRoot {
    base: PathBuf,
}

impl CacheRoot {
    /// Directory name of the Kayo cache inside the user cache directory.
    pub const APP_DIR: &'static str = "kayo";

    /// Environment variable overriding the per-user cache root directly.
    pub const ENV_VAR: &'static str = "KAYO_CACHE_DIR";

    /// Uses `base` as the cache root. Callers must pass an absolute path.
    #[must_use]
    pub fn new(base: impl Into<PathBuf>) -> Self {
        Self { base: base.into() }
    }

    /// Resolves the per-user cache root from the process environment.
    ///
    /// Checks `KAYO_CACHE_DIR`, then `XDG_CACHE_HOME`, then `HOME`.
    /// Returns `None` when none of them yields an absolute path; it never falls back to a
    /// working-directory-relative or shared temporary directory.
    #[must_use]
    #[expect(clippy::disallowed_methods, reason = "leaf crate without kayo-process; the only environment reads in this crate")]
    pub fn user_default() -> Option<Self> {
        Self::from_env_with_override(
            std::env::var_os(Self::ENV_VAR),
            std::env::var_os("XDG_CACHE_HOME"),
            std::env::var_os("HOME"),
        )
    }

    /// Resolves the per-user cache root from explicit `XDG_CACHE_HOME` and `HOME` values.
    ///
    /// Empty and relative values are ignored, as the XDG Base Directory specification requires.
    #[must_use]
    pub fn from_env_values(xdg_cache_home: Option<OsString>, home: Option<OsString>) -> Option<Self> {
        Self::from_env_with_override(None, xdg_cache_home, home)
    }

    /// Resolves the per-user cache root from explicit `KAYO_CACHE_DIR`, `XDG_CACHE_HOME`, and
    /// `HOME` values.
    ///
    /// An absolute `KAYO_CACHE_DIR` is used directly as the root; otherwise `XDG_CACHE_HOME/kayo`
    /// or `HOME/.cache/kayo` is used. Empty and relative values are ignored.
    #[must_use]
    pub fn from_env_with_override(
        kayo_cache_dir: Option<OsString>,
        xdg_cache_home: Option<OsString>,
        home: Option<OsString>,
    ) -> Option<Self> {
        let absolute = |value: Option<OsString>| {
            value
                .map(PathBuf::from)
                .filter(|path| path.is_absolute())
        };
        if let Some(dir) = absolute(kayo_cache_dir) {
            return Some(Self::new(dir));
        }
        absolute(xdg_cache_home)
            .or_else(|| absolute(home).map(|home| home.join(".cache")))
            .map(|dir| Self::new(dir.join(Self::APP_DIR)))
    }

    /// Returns the cache root directory.
    #[must_use]
    pub fn base(&self) -> &Path {
        &self.base
    }

    /// Content-addressed store (`<base>/cas`).
    #[must_use]
    pub fn cas(&self) -> PathBuf {
        self.base.join("cas")
    }

    /// Parent of private build directories (`<base>/build`).
    #[must_use]
    pub fn build(&self) -> PathBuf {
        self.base.join("build")
    }

    /// Native runner crates and their lock files (`<base>/native-runners`).
    #[must_use]
    pub fn native_runners(&self) -> PathBuf {
        self.base.join("native-runners")
    }

    /// `kayo fmt` clean index, kept outside the CAS (`<base>/fmt-clean`).
    #[must_use]
    pub fn fmt_clean(&self) -> PathBuf {
        self.base.join("fmt-clean")
    }

    /// Lean obligation projects (`<base>/obligations`).
    #[must_use]
    pub fn obligations(&self) -> PathBuf {
        self.base.join("obligations")
    }

    /// Lean comparison-leg projects (`<base>/lean-compare`).
    #[must_use]
    pub fn lean_compare(&self) -> PathBuf {
        self.base.join("lean-compare")
    }

    /// IDE Wasm component and toolchain cache (`<base>/ide-wasm`).
    #[must_use]
    pub fn ide_wasm(&self) -> PathBuf {
        self.base.join("ide-wasm")
    }

    /// Creates an exclusive `0700` scratch directory under [`Self::build`].
    ///
    /// # Errors
    /// Returns any error of [`super::private_build_dir`].
    #[cfg(not(target_arch = "wasm32"))]
    pub fn private_build_dir(&self, label: &str) -> std::io::Result<tempfile::TempDir> {
        super::private_build_dir(&self.build(), label)
    }

    /// Opens (creating if needed) the content-addressed store at [`Self::cas`].
    ///
    /// # Errors
    /// Returns any error of [`crate::store::CasStore::open`].
    #[cfg(all(feature = "store", not(target_arch = "wasm32")))]
    pub fn open_cas(&self) -> Result<crate::store::CasStore, crate::store::StoreError> {
        crate::store::CasStore::open(self.cas())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn layout_is_fixed_under_the_base() {
        let root = CacheRoot::new("/c/kayo");
        assert_eq!(root.base(), Path::new("/c/kayo"));
        assert_eq!(root.cas(), Path::new("/c/kayo/cas"));
        assert_eq!(root.build(), Path::new("/c/kayo/build"));
        assert_eq!(root.native_runners(), Path::new("/c/kayo/native-runners"));
        assert_eq!(root.fmt_clean(), Path::new("/c/kayo/fmt-clean"));
        assert_eq!(root.obligations(), Path::new("/c/kayo/obligations"));
        assert_eq!(root.lean_compare(), Path::new("/c/kayo/lean-compare"));
        assert_eq!(root.ide_wasm(), Path::new("/c/kayo/ide-wasm"));
    }

    #[cfg(unix)]
    #[test]
    fn env_resolution_requires_absolute_paths() {
        let os = |s: &str| Some(OsString::from(s));
        assert_eq!(
            CacheRoot::from_env_values(os("/xdg"), os("/home/u")),
            Some(CacheRoot::new("/xdg/kayo"))
        );
        assert_eq!(
            CacheRoot::from_env_values(os("rel/xdg"), os("/home/u")),
            Some(CacheRoot::new("/home/u/.cache/kayo"))
        );
        assert_eq!(
            CacheRoot::from_env_values(os(""), os("/home/u")),
            Some(CacheRoot::new("/home/u/.cache/kayo"))
        );
        assert_eq!(CacheRoot::from_env_values(None, os("home")), None);
        assert_eq!(CacheRoot::from_env_values(None, None), None);
        assert_eq!(
            CacheRoot::from_env_with_override(os("/kayo-custom"), os("/xdg"), os("/home/u")),
            Some(CacheRoot::new("/kayo-custom"))
        );
        assert_eq!(
            CacheRoot::from_env_with_override(os("rel/kayo"), os("/xdg"), os("/home/u")),
            Some(CacheRoot::new("/xdg/kayo"))
        );
        assert_eq!(
            CacheRoot::from_env_with_override(os(""), None, os("/home/u")),
            Some(CacheRoot::new("/home/u/.cache/kayo"))
        );
        assert_eq!(
            CacheRoot::from_env_with_override(os("rel/kayo"), None, None),
            None
        );
    }

    #[test]
    fn disabled_mode_has_no_directory() {
        assert!(CacheMode::Disabled.is_disabled());
        assert_eq!(CacheMode::Disabled.dir(), None);
        let mode = CacheMode::Dir(PathBuf::from("/c"));
        assert!(!mode.is_disabled());
        assert_eq!(mode.dir(), Some(Path::new("/c")));
    }
}
