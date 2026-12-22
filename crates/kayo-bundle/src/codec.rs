//! Postcard and Zstd payload framing, BLAKE3 checksum verification, and atomic file writes.

use std::fs::{self, OpenOptions};
use std::io::{self, Write};
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};

use kayo_kore::{ContentDigest, digest_bytes};
use serde::Serialize;
use serde::de::DeserializeOwned;

use crate::BundleError;

/// Default Zstd compression level used for bundle payloads and cold provenance tables.
pub const DEFAULT_COMPRESSION_LEVEL: i32 = 3;

const MAX_TEMP_ATTEMPTS: usize = 64;

static TEMP_FILE_COUNTER: AtomicU64 = AtomicU64::new(0);

/// Serializes `value` with Postcard and compresses the bytes into a Zstd frame.
///
/// # Errors
/// Returns [`BundleError::Codec`] if Postcard serialization fails or [`BundleError::Io`] if
/// Zstd compression fails.
pub fn encode_zstd_postcard<T: Serialize>(
    value: &T,
    compression_level: i32,
) -> Result<Vec<u8>, BundleError> {
    let raw = postcard::to_stdvec(value)?;
    let compressed = zstd::bulk::compress(&raw, compression_level)?;
    Ok(compressed)
}

/// Maximum decompressed size of one bundle payload or cold provenance table.
///
/// It equals the CAS store blob cap, so a bundle that the store can hold is always decodable.
pub const MAX_DECODED_BYTES: usize = 1 << 30;

/// Decompresses a Zstd frame with at most [`MAX_DECODED_BYTES`] of output and deserializes `T`
/// with Postcard.
///
/// # Errors
/// Returns [`BundleError::Io`] if Zstd decompression fails, the frame window exceeds
/// [`kayo_cas_core::fs::ZSTD_WINDOW_LOG_MAX`], or the output exceeds [`MAX_DECODED_BYTES`];
/// returns [`BundleError::Codec`] if Postcard deserialization fails.
pub fn decode_zstd_postcard<T: DeserializeOwned>(compressed: &[u8]) -> Result<T, BundleError> {
    decode_zstd_postcard_bounded(compressed, MAX_DECODED_BYTES)
}

/// Decompresses a Zstd frame with at most `max_bytes` of output and deserializes `T` with
/// Postcard.
///
/// # Errors
/// Same as [`decode_zstd_postcard`], with `max_bytes` as the output cap.
pub fn decode_zstd_postcard_bounded<T: DeserializeOwned>(
    compressed: &[u8],
    max_bytes: usize,
) -> Result<T, BundleError> {
    let raw = kayo_cas_core::fs::decode_bounded(compressed, max_bytes)?;
    let value = postcard::from_bytes(&raw)?;
    Ok(value)
}

/// Verifies that `bytes` match `expected` under BLAKE3.
///
/// # Errors
/// Returns [`BundleError::ChecksumMismatch`] when the computed digest differs from `expected`.
pub fn verify_checksum(bytes: &[u8], expected: ContentDigest) -> Result<(), BundleError> {
    let actual = digest_bytes(bytes);
    if actual != expected {
        return Err(BundleError::ChecksumMismatch { expected, actual });
    }
    Ok(())
}

/// Atomically persists `bytes` to `path` via a unique sibling temporary file, `sync_all`, and rename.
///
/// # Errors
/// Returns [`BundleError::Io`] if creating parent directories, writing, syncing, or renaming fails.
pub fn write_atomic(path: &Path, bytes: &[u8]) -> Result<(), BundleError> {
    let parent = path
        .parent()
        .filter(|dir| !dir.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    fs::create_dir_all(parent)?;

    let file_name = path
        .file_name()
        .and_then(std::ffi::OsStr::to_str)
        .unwrap_or("artifact");
    #[cfg(not(target_arch = "wasm32"))]
    let pid = std::process::id();
    #[cfg(target_arch = "wasm32")]
    let pid = 0_u32;

    let (tmp_path, mut file) = create_unique_temp_file(parent, file_name, pid)?;

    let write_result = file.write_all(bytes).and_then(|()| file.sync_all());
    drop(file);

    if let Err(err) = write_result {
        let _ = fs::remove_file(&tmp_path);
        return Err(BundleError::Io(err));
    }

    if let Err(err) = fs::rename(&tmp_path, path) {
        let _ = fs::remove_file(&tmp_path);
        return Err(BundleError::Io(err));
    }

    Ok(())
}

fn create_unique_temp_file(
    parent: &Path,
    file_name: &str,
    pid: u32,
) -> Result<(std::path::PathBuf, fs::File), BundleError> {
    for _ in 0..MAX_TEMP_ATTEMPTS {
        let seq = TEMP_FILE_COUNTER.fetch_add(1, Ordering::Relaxed);
        let tmp_path = parent.join(format!(".{file_name}.tmp.{pid}.{seq}"));
        match OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&tmp_path)
        {
            Ok(file) => return Ok((tmp_path, file)),
            Err(err) if err.kind() == io::ErrorKind::AlreadyExists => {}
            Err(err) => return Err(BundleError::Io(err)),
        }
    }

    Err(BundleError::Io(io::Error::new(
        io::ErrorKind::AlreadyExists,
        "failed to allocate unique temporary file for atomic bundle write",
    )))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bounded_decode_roundtrips_within_the_cap() {
        let value: Vec<u32> = (0..1000).collect();
        let compressed = encode_zstd_postcard(&value, DEFAULT_COMPRESSION_LEVEL).expect("encode");
        let decoded: Vec<u32> = decode_zstd_postcard(&compressed).expect("decode");
        assert_eq!(decoded, value);
    }

    #[test]
    fn bounded_decode_rejects_a_decompression_bomb() {
        let bomb = vec![0_u8; 1 << 20];
        let compressed = encode_zstd_postcard(&bomb, DEFAULT_COMPRESSION_LEVEL).expect("encode");
        assert!(compressed.len() < 4096, "highly compressible input");
        let err = decode_zstd_postcard_bounded::<Vec<u8>>(&compressed, 1 << 16)
            .expect_err("output past the cap must be refused");
        let BundleError::Io(io_err) = err else {
            panic!("expected an I/O error, got {err:?}");
        };
        assert!(kayo_cas_core::fs::decode_too_large(&io_err).is_some());
    }

    #[test]
    fn bounded_decode_rejects_frames_whose_window_exceeds_the_limit() {
        let window_log = u8::try_from(kayo_cas_core::fs::ZSTD_WINDOW_LOG_MAX + 1).expect("small");
        let mut frame = vec![0x28, 0xB5, 0x2F, 0xFD, 0x00, (window_log - 10) << 3];
        frame.extend_from_slice(&[0x09, 0x00, 0x00, 0x00]);
        assert!(matches!(
            decode_zstd_postcard::<u8>(&frame),
            Err(BundleError::Io(_))
        ));
    }
}
