//! Persisted v2 transparency log shared by `kayo sign-off` and `kayo revoke`.
//!
//! The log lives at `<crdt-dir>/transparency-log.ndjson` unless `--log` names another file. When
//! the subject's `kayo.lock` pins `min_checkpoint = "<tree_size>:<sha256 root hex>"`, the log is
//! opened anchored: it must exist and its first `tree_size` leaves must have that RFC 6962 root.
//! Every check-then-write runs under an exclusive `<log>.signoff.lock`.

use std::fs::{File, OpenOptions};
use std::path::{Path, PathBuf};

use kayo_cas_core::v2::{
    LogCheckpoint, TaggedDigest, TransparencyLog, V2Error, hex_lower, rfc6962_root,
};
use kayo_dsl::lang::lockfile::{CheckpointPin, KAYO_LOCK_FILE, KayoLock};

use crate::CliError;

/// Default log file name inside a CRDT directory.
pub const LOG_FILE: &str = "transparency-log.ndjson";

/// Log path: `explicit`, or `<crdt>/transparency-log.ndjson`.
#[must_use]
pub fn log_path(crdt: &Path, explicit: Option<&Path>) -> PathBuf {
    explicit.map_or_else(|| crdt.join(LOG_FILE), Path::to_path_buf)
}

/// Maps a log error to a fail-closed policy violation.
#[must_use]
pub fn log_err(err: &V2Error) -> CliError {
    CliError::PolicyViolation(format!("transparency log: {err}"))
}

/// `min_checkpoint` of the `kayo.lock` beside `subject` (a package directory, `kayo.toml`, a
/// `.kayo` file, or a gate JSON), if any.
///
/// # Errors
/// Returns [`CliError::PolicyViolation`] for an unreadable lockfile or malformed checkpoint.
pub fn min_checkpoint(subject: &Path) -> Result<Option<CheckpointPin>, CliError> {
    let dir = if subject.is_dir() {
        subject.to_path_buf()
    } else {
        subject.parent().map(Path::to_path_buf).unwrap_or_default()
    };
    let lock = dir.join(KAYO_LOCK_FILE);
    if !lock.is_file() {
        return Ok(None);
    }
    let parsed = KayoLock::load(&lock)
        .map_err(|e| CliError::PolicyViolation(format!("{KAYO_LOCK_FILE}: {e}")))?;
    parsed
        .min_checkpoint
        .as_deref()
        .map(CheckpointPin::parse)
        .transpose()
        .map_err(|e| CliError::PolicyViolation(format!("{KAYO_LOCK_FILE}: {e}")))
}

/// Opens the log at `path`, anchored to `pin` when given.
///
/// # Errors
/// Returns [`CliError::PolicyViolation`] when the log fails verification, is missing while
/// anchored, or does not extend the pinned checkpoint.
pub fn open_log(
    path: &Path,
    pin: Option<CheckpointPin>,
) -> Result<Box<TransparencyLog>, CliError> {
    let Some(pin) = pin else {
        return open_plain(path);
    };
    if !path.is_file() {
        return Err(CliError::PolicyViolation(format!(
            "{KAYO_LOCK_FILE} pins min_checkpoint {pin} but the transparency log is missing"
        )));
    }
    let probe = open_plain(path)?;
    let leaves = probe.leaf_hashes().map_err(|e| log_err(&e))?;
    let entries = probe.entries().map_err(|e| log_err(&e))?;
    let size = usize::try_from(pin.tree_size).unwrap_or(usize::MAX);
    let Some(prefix) = leaves.get(..size) else {
        return Err(CliError::PolicyViolation(format!(
            "transparency log has {} entries, fewer than min_checkpoint {pin}",
            leaves.len()
        )));
    };
    let root = rfc6962_root(prefix);
    if root != pin.digest {
        return Err(CliError::PolicyViolation(format!(
            "transparency log root {} does not match min_checkpoint {pin}",
            hex_lower(&root)
        )));
    }
    let head = size
        .checked_sub(1)
        .and_then(|i| entries.get(i))
        .map(|e| e.entry_blake3)
        .unwrap_or_default();
    let anchor = LogCheckpoint {
        tree_size: pin.tree_size,
        root: TaggedDigest::sha256(root),
        head_blake3: head,
    };
    drop(probe);
    open_pinned(path, &anchor)
}

#[inline(never)]
fn open_plain(path: &Path) -> Result<Box<TransparencyLog>, CliError> {
    TransparencyLog::open(path)
        .map(Box::new)
        .map_err(|e| log_err(&e))
}

#[inline(never)]
fn open_pinned(path: &Path, anchor: &LogCheckpoint) -> Result<Box<TransparencyLog>, CliError> {
    TransparencyLog::open_anchored(path, anchor)
        .map(Box::new)
        .map_err(|e| log_err(&e))
}

/// `<tree_size>:<sha256 root hex>` of the current log, the form `min_checkpoint` pins.
///
/// # Errors
/// Returns [`CliError::PolicyViolation`] if the log state is unavailable.
pub fn checkpoint_pin(log: &TransparencyLog) -> Result<String, CliError> {
    let cp = log.checkpoint().map_err(|e| log_err(&e))?;
    Ok(format!("{}:{}", cp.tree_size, hex_lower(&cp.root.bytes)))
}

/// Exclusive lock serializing check-then-write over one log.
pub struct WriteLock {
    file: File,
}

impl WriteLock {
    /// Acquires `<log>.signoff.lock`.
    ///
    /// # Errors
    /// Returns an I/O error when the lock file cannot be created or locked.
    pub fn acquire(log: &Path) -> Result<Self, CliError> {
        let mut name = log.file_name().unwrap_or_default().to_os_string();
        name.push(".signoff.lock");
        let path = log.with_file_name(name);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent)?;
        }
        let file = OpenOptions::new()
            .create(true)
            .truncate(false)
            .write(true)
            .open(path)?;
        file.lock()?;
        Ok(Self { file })
    }
}

impl Drop for WriteLock {
    fn drop(&mut self) {
        let _ = self.file.unlock();
    }
}
