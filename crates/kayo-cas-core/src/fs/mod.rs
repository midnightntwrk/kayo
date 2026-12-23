//! Fail-closed filesystem primitives shared by every Kayo writer and cache.
//!
//! - [`atomic_replace`]: the single atomic file writer (exclusive random temp, no symlink
//!   targets, optional compare-and-swap against an expected [`crate::FileStat`]).
//! - [`private_build_dir`]: exclusive `0700` scratch directories with RAII cleanup.
//! - `decode_bounded` (feature `zstd`): window- and output-bounded zstd decoding.
//! - [`CacheRoot`] and [`CacheMode`]: the one per-user cache layout, and an explicit disabled
//!   mode that never falls back to a repository-relative directory.
//! - [`PackageName`]: the validated `[package] name` newtype that is safe in paths.

mod cache_root;
#[cfg(feature = "zstd")]
mod codec;
mod package_name;
mod replace;

pub use cache_root::{CacheMode, CacheRoot};
#[cfg(feature = "zstd")]
pub use codec::{DecodeTooLarge, ZSTD_WINDOW_LOG_MAX, decode_bounded, decode_too_large};
pub use package_name::{PACKAGE_NAME_MAX_LEN, PackageName, PackageNameError};
#[cfg(not(target_arch = "wasm32"))]
pub use replace::{atomic_replace, private_build_dir};
pub use replace::{Durability, Perms, ReplaceRefusal, ReplaceSpec, TempPlacement, replace_refusal};
