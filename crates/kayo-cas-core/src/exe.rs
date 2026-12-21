//! Runtime fingerprint of the running executable image, pinned through an open file descriptor.

#[cfg(not(target_arch = "wasm32"))]
use std::fs::File;
#[cfg(not(target_arch = "wasm32"))]
use std::sync::OnceLock;

/// Sentinel `exe_digest` for an identity that must never key a persistent cache entry.
pub const EPHEMERAL_EXE_DIGEST: &str = "dev";

/// Compile-time `exe_digest` used on `wasm32`; deliberately not 64-hex, so never persistable.
pub const WASM32_EXE_DIGEST: &str = concat!(
    "wasm32-ephemeral:",
    env!("CARGO_PKG_NAME"),
    ":",
    env!("CARGO_PKG_VERSION")
);

#[cfg(not(target_arch = "wasm32"))]
const EXE_DIGEST_DOMAIN: &[u8] = b"kayo-cas-core:v2:exe-fingerprint\0";

/// Failure to derive a persistable fingerprint of the running executable.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum ExeFingerprintError {
    /// The running executable could not be opened.
    #[error("cannot open running executable: {0}")]
    Open(String),
    /// The running image is the dynamic loader, so its bytes do not identify the program.
    #[error("running image is the dynamic loader `{0}`; refusing a loader-scoped fingerprint")]
    DynamicLoader(String),
    /// The pinned executable could not be read.
    #[error("cannot read running executable: {0}")]
    Read(String),
    /// [`pin_current_exe`] was not called at process start on a platform that requires it.
    #[error("executable was not pinned at process start")]
    NotPinned,
}

#[cfg(not(target_arch = "wasm32"))]
static PINNED: OnceLock<Result<File, ExeFingerprintError>> = OnceLock::new();
#[cfg(not(target_arch = "wasm32"))]
static DIGEST: OnceLock<Result<String, ExeFingerprintError>> = OnceLock::new();

/// Opens and pins the running executable image for the lifetime of the process.
///
/// Every binary `main` must call this as its first statement.
///
/// # Errors
/// Returns [`ExeFingerprintError`] when the running image cannot be opened or is the dynamic
/// loader; the error is sticky for the life of the process.
pub fn pin_current_exe() -> Result<(), ExeFingerprintError> {
    #[cfg(not(target_arch = "wasm32"))]
    {
        PINNED
            .get_or_init(open_running_exe)
            .as_ref()
            .map(|_| ())
            .map_err(Clone::clone)
    }
    #[cfg(target_arch = "wasm32")]
    {
        Ok(())
    }
}

/// Returns the lower-hex `BLAKE3` digest of the pinned running executable, or `None` when no
/// persistable fingerprint is available.
#[must_use]
pub fn exe_fingerprint() -> Option<&'static str> {
    exe_fingerprint_status().ok()
}

/// Returns the digest of the pinned running executable, or the sticky reason it is unavailable.
///
/// # Errors
/// Returns [`ExeFingerprintError`] when the executable cannot be pinned or read.
pub fn exe_fingerprint_status() -> Result<&'static str, ExeFingerprintError> {
    #[cfg(target_arch = "wasm32")]
    {
        Ok(WASM32_EXE_DIGEST)
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        DIGEST
            .get_or_init(|| digest_reader(pinned_file()?))
            .as_deref()
            .map_err(Clone::clone)
    }
}

/// Returns `true` when `name` is the file name of an ELF dynamic loader (`ld-*.so*`, `ld.so*`).
#[must_use]
pub fn is_dynamic_loader_name(name: &str) -> bool {
    let base = name.strip_suffix(" (deleted)").unwrap_or(name);
    (base.starts_with("ld-") && base.contains(".so")) || base.starts_with("ld.so")
}

/// Filesystem metadata snapshot (`dev`/`ino`/`mtime`/`ctime`/`len` on Unix) used both for
/// pinned-executable fingerprinting and fail-closed clean-index stat validation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct FileStat {
    /// Device id (`0` on non-Unix).
    pub dev: u64,
    /// Inode number (`0` on non-Unix).
    pub ino: u64,
    /// Modification timestamp seconds since Unix epoch.
    pub mtime_secs: u64,
    /// Modification timestamp sub-second nanoseconds.
    pub mtime_nanos: u32,
    /// Status-change timestamp seconds (`0` on non-Unix).
    pub ctime_secs: i64,
    /// Status-change timestamp sub-second nanoseconds (`0` on non-Unix).
    pub ctime_nanos: i64,
    /// Byte length.
    pub len: u64,
}

/// Alias for [`FileStat`] representing the pinned running executable's metadata.
pub type ExeStat = FileStat;

impl FileStat {
    /// Builds a [`FileStat`] from an open file's [`std::fs::Metadata`], returning `None` on
    /// pre-epoch or unavailable modification timestamps so callers fail closed.
    #[cfg(not(target_arch = "wasm32"))]
    #[must_use]
    pub fn from_metadata(meta: &std::fs::Metadata) -> Option<Self> {
        let mtime = meta
            .modified()
            .ok()?
            .duration_since(std::time::UNIX_EPOCH)
            .ok()?;
        #[cfg(unix)]
        let (dev, ino, ctime_secs, ctime_nanos) = {
            use std::os::unix::fs::MetadataExt as _;
            (meta.dev(), meta.ino(), meta.ctime(), meta.ctime_nsec())
        };
        #[cfg(not(unix))]
        let (dev, ino, ctime_secs, ctime_nanos) = (0u64, 0u64, 0i64, 0i64);
        Some(Self {
            dev,
            ino,
            mtime_secs: mtime.as_secs(),
            mtime_nanos: mtime.subsec_nanos(),
            ctime_secs,
            ctime_nanos,
            len: meta.len(),
        })
    }

    /// Queries [`FileStat`] for `path` via `std::fs::metadata`.
    #[cfg(not(target_arch = "wasm32"))]
    #[must_use]
    pub fn from_path(path: &std::path::Path) -> Option<Self> {
        Self::from_metadata(&std::fs::metadata(path).ok()?)
    }
}

/// Returns [`ExeStat`] from `fstat` on the pinned running-executable file descriptor (honoring
/// [`is_dynamic_loader_name`] and avoiding path-replace TOCTOU across platforms).
#[must_use]
pub fn pinned_exe_stat() -> Option<ExeStat> {
    #[cfg(target_arch = "wasm32")]
    {
        None
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        FileStat::from_metadata(&pinned_file().ok()?.metadata().ok()?)
    }
}

/// Returns `true` when `text` is exactly 64 lowercase hexadecimal characters.
#[must_use]
pub fn is_lower_hex_digest(text: &str) -> bool {
    text.len() == 64
        && text
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn digest_reader(file: &File) -> Result<String, ExeFingerprintError> {
    use std::io::{Seek as _, SeekFrom};

    let mut reader: &File = file;
    reader
        .seek(SeekFrom::Start(0))
        .map_err(|e| ExeFingerprintError::Read(e.to_string()))?;
    let mut hasher = blake3::Hasher::new();
    hasher.update(EXE_DIGEST_DOMAIN);
    hasher
        .update_reader(&mut reader)
        .map_err(|e| ExeFingerprintError::Read(e.to_string()))?;
    Ok(hasher.finalize().to_hex().to_string())
}

#[cfg(target_os = "linux")]
fn pinned_file() -> Result<&'static File, ExeFingerprintError> {
    PINNED
        .get_or_init(open_running_exe)
        .as_ref()
        .map_err(Clone::clone)
}

#[cfg(all(not(target_os = "linux"), not(target_arch = "wasm32")))]
fn pinned_file() -> Result<&'static File, ExeFingerprintError> {
    PINNED.get().map_or(Err(ExeFingerprintError::NotPinned), |r| {
        r.as_ref().map_err(Clone::clone)
    })
}

#[cfg(target_os = "linux")]
fn open_running_exe() -> Result<File, ExeFingerprintError> {
    let target =
        std::fs::read_link("/proc/self/exe").map_err(|e| ExeFingerprintError::Open(e.to_string()))?;
    let name = target
        .file_name()
        .and_then(std::ffi::OsStr::to_str)
        .unwrap_or_default();
    if is_dynamic_loader_name(name) {
        return Err(ExeFingerprintError::DynamicLoader(name.to_owned()));
    }
    File::open("/proc/self/exe").map_err(|e| ExeFingerprintError::Open(e.to_string()))
}

#[cfg(all(not(target_os = "linux"), not(target_arch = "wasm32")))]
fn open_running_exe() -> Result<File, ExeFingerprintError> {
    let path = std::env::current_exe().map_err(|e| ExeFingerprintError::Open(e.to_string()))?;
    File::open(path).map_err(|e| ExeFingerprintError::Open(e.to_string()))
}

#[cfg(test)]
mod tests {
    use super::{
        EPHEMERAL_EXE_DIGEST, WASM32_EXE_DIGEST, is_dynamic_loader_name, is_lower_hex_digest,
    };
    use crate::ToolchainId;

    #[test]
    fn crate_has_no_build_script() {
        let manifest_dir = env!("CARGO_MANIFEST_DIR");
        assert!(
            !std::path::Path::new(manifest_dir).join("build.rs").exists(),
            "kayo-cas-core must not have a build script"
        );
        let manifest = std::fs::read_to_string(std::path::Path::new(manifest_dir).join("Cargo.toml"))
            .expect("read kayo-cas-core Cargo.toml");
        assert!(!manifest.contains("[build-dependencies]"));
    }

    #[test]
    fn dynamic_loader_names() {
        for name in [
            "ld-linux-x86-64.so.2",
            "ld-2.39.so",
            "ld-musl-x86_64.so.1",
            "ld.so",
            "ld-linux-aarch64.so.1 (deleted)",
        ] {
            assert!(is_dynamic_loader_name(name), "{name} must be a loader name");
        }
        for name in ["kayo", "ld", "lld", "kayo (deleted)", "old-ld.so"] {
            assert!(!is_dynamic_loader_name(name), "{name} must not be a loader name");
        }
    }

    #[test]
    fn lower_hex_classifier() {
        assert!(!is_lower_hex_digest(EPHEMERAL_EXE_DIGEST));
        assert!(!is_lower_hex_digest(WASM32_EXE_DIGEST));
        assert!(!is_lower_hex_digest(&"a".repeat(63)));
        assert!(!is_lower_hex_digest(&"A".repeat(64)));
        assert!(!is_lower_hex_digest(&"g".repeat(64)));
        assert!(is_lower_hex_digest(&"0123456789abcdef".repeat(4)));
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn exe_fingerprint_is_stable_lower_hex_on_linux() {
        super::pin_current_exe().expect("pin test executable");
        let first = super::exe_fingerprint().expect("fingerprint available on Linux");
        let second = super::exe_fingerprint().expect("fingerprint available on Linux");
        assert!(std::ptr::eq(first, second), "fingerprint must be memoized");
        assert!(is_lower_hex_digest(first));
        assert_eq!(super::exe_fingerprint_status(), Ok(first));
        assert!(ToolchainId::current().is_persistable());
    }

    #[cfg(unix)]
    #[test]
    fn digest_reader_follows_pinned_inode_across_rename() {
        let dir = std::env::temp_dir().join(format!(
            "kayo-cas-core-exe-rename-{}-{:?}",
            std::process::id(),
            std::thread::current().id()
        ));
        std::fs::create_dir_all(&dir).expect("create temp dir");
        let p = dir.join("exe");
        let q = dir.join("exe.new");
        std::fs::write(&p, b"image-A").expect("write A");
        let pinned = std::fs::File::open(&p).expect("open A");
        std::fs::write(&q, b"image-B").expect("write B");
        std::fs::rename(&q, &p).expect("rename B over A");

        let pinned_digest = super::digest_reader(&pinned).expect("digest pinned fd");
        let pinned_again = super::digest_reader(&pinned).expect("digest pinned fd twice");
        let a_digest = {
            std::fs::write(dir.join("a"), b"image-A").expect("write A copy");
            super::digest_reader(&std::fs::File::open(dir.join("a")).expect("open A copy"))
                .expect("digest A copy")
        };
        let b_digest =
            super::digest_reader(&std::fs::File::open(&p).expect("open B")).expect("digest B");
        assert_eq!(pinned_digest, a_digest);
        assert_eq!(pinned_digest, pinned_again, "re-reading the pinned fd must rewind");
        assert_ne!(pinned_digest, b_digest);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn toolchain_digest_sensitive_to_kore_lean() {
        assert_ne!(
            ToolchainId::ephemeral().digest(),
            ToolchainId::ephemeral().with_kore_lean_digest("x").digest()
        );
        assert!(!ToolchainId::ephemeral().is_persistable());
        let hex = ToolchainId {
            exe_digest: "a".repeat(64),
            ..ToolchainId::ephemeral()
        };
        assert!(hex.is_persistable());
    }
}
