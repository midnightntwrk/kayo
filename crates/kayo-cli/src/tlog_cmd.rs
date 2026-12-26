//! Persisted v2 transparency log shared by `kayo sign-off`, `kayo revoke`, `kayo resolve`,
//! `kayo refine`, `kayo hillclimb`, and `kayo cache gc`.
//!
//! Each log file is anchored by its sibling `checkpoint.toml` (advanced monotonically after
//! every append) and any adjacent `kayo.lock` `min_checkpoint` pin. An anchored log must exist
//! and the first `tree_size` leaves of every pin must match its RFC 6962 `SHA-256` root.

use std::fs::{File, OpenOptions};
use std::path::{Path, PathBuf};

use kayo_dsl::lang::lockfile::{CheckpointPin, KAYO_LOCK_FILE, KayoLock};
use kayo_lang_verify::lang::v2_store::{
    LogCheckpoint, TaggedDigest, TransparencyLog, V2Error, hex_lower, rfc6962_root,
};
use serde::{Deserialize, Serialize};

use crate::CliError;

/// Default transparency-log file name.
pub const LOG_FILE: &str = "transparency-log.ndjson";

/// Checked-in anchor of a transparency log.
pub const CHECKPOINT_FILE: &str = "checkpoint.toml";

const CHECKPOINT_SCHEMA: &str = "kayo-v2-log-checkpoint";

#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct CheckpointToml {
    schema: String,
    min_checkpoint: String,
}

/// Normalizes a `--log` path: if `path` is an existing directory, resolves to
/// `<path>/transparency-log.ndjson`; otherwise returns `path`.
#[must_use]
pub fn resolve_log_file(path: &Path) -> PathBuf {
    if path.is_dir() {
        path.join(LOG_FILE)
    } else {
        path.to_path_buf()
    }
}

/// Returns the sibling checkpoint file for `log_file`: `checkpoint.toml` when the log is named
/// `transparency-log.ndjson`, otherwise `<log_name>.checkpoint.toml`.
#[must_use]
pub fn checkpoint_path(log_file: &Path) -> PathBuf {
    if log_file.file_name().is_some_and(|n| n == LOG_FILE) {
        log_file.with_file_name(CHECKPOINT_FILE)
    } else {
        let mut name = log_file.file_name().unwrap_or_default().to_os_string();
        name.push(".checkpoint.toml");
        log_file.with_file_name(name)
    }
}

/// Auto-discovers `<dir>/transparency-log.ndjson` beside `subject`, if it exists as a file.
#[must_use]
pub fn discover_log(subject: &Path) -> Option<PathBuf> {
    let dir = if subject.is_dir() {
        subject.to_path_buf()
    } else {
        subject.parent().map(Path::to_path_buf).unwrap_or_default()
    };
    let candidate = dir.join(LOG_FILE);
    candidate.is_file().then_some(candidate)
}

/// `min_checkpoint` of the checkpoint anchor file beside `log_file`, if present.
///
/// # Errors
/// Returns [`CliError::PolicyViolation`] for an unreadable or malformed checkpoint file.
pub fn log_checkpoint(log_file: &Path) -> Result<Option<CheckpointPin>, CliError> {
    let path = checkpoint_path(log_file);
    let bad = |e: String| CliError::PolicyViolation(format!("{CHECKPOINT_FILE}: {e}"));
    let text = match std::fs::read_to_string(&path) {
        Ok(text) => text,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            if std::fs::symlink_metadata(&path).is_ok() {
                return Err(bad("dangling or unreadable entry".to_owned()));
            }
            return Ok(None);
        }
        Err(e) => return Err(bad(e.to_string())),
    };
    let parsed: CheckpointToml = toml::from_str(&text).map_err(|e| bad(e.to_string()))?;
    if parsed.schema != CHECKPOINT_SCHEMA {
        return Err(bad(format!(
            "schema `{}` is not `{CHECKPOINT_SCHEMA}`",
            parsed.schema
        )));
    }
    CheckpointPin::parse(&parsed.min_checkpoint)
        .map(Some)
        .map_err(|e| bad(e.to_string()))
}

/// Every checkpoint pin anchoring `log_file`: its sibling checkpoint file and, when `subject`
/// is supplied, any `kayo.lock` `min_checkpoint` beside `subject`.
///
/// # Errors
/// Returns the errors of [`log_checkpoint`] and [`min_checkpoint`].
pub fn log_pins(log_file: &Path, subject: Option<&Path>) -> Result<Vec<CheckpointPin>, CliError> {
    let mut pins: Vec<CheckpointPin> = log_checkpoint(log_file)?.into_iter().collect();
    if let Some(subject) = subject {
        pins.extend(min_checkpoint(subject)?);
    }
    Ok(pins)
}

/// Advances the sibling checkpoint file of `log_file` to the current checkpoint of `log`, which
/// must extend any pinned checkpoint, and returns the new pin.
///
/// # Errors
/// Returns [`CliError::PolicyViolation`] when the log is shorter than the pinned checkpoint or
/// diverges from it, and I/O errors when the file cannot be written.
pub fn advance_checkpoint(log_file: &Path, log: &TransparencyLog) -> Result<String, CliError> {
    let pin = checkpoint_pin(log)?;
    let current = CheckpointPin::parse(&pin)
        .map_err(|e| CliError::PolicyViolation(format!("transparency log checkpoint: {e}")))?;
    if let Some(old) = log_checkpoint(log_file)? {
        let leaves = log.leaf_hashes().map_err(|e| log_err(&e))?;
        let size = usize::try_from(old.tree_size).unwrap_or(usize::MAX);
        let extends = leaves
            .get(..size)
            .is_some_and(|p| rfc6962_root(p) == old.digest);
        if old.tree_size > current.tree_size || !extends {
            return Err(CliError::PolicyViolation(format!(
                "transparency log checkpoint {pin} does not extend {CHECKPOINT_FILE} {old}; refusing to move the anchor backwards"
            )));
        }
        if old.tree_size == current.tree_size {
            return Ok(pin);
        }
    }
    let text = toml::to_string(&CheckpointToml {
        schema: CHECKPOINT_SCHEMA.to_owned(),
        min_checkpoint: pin.clone(),
    })
    .map_err(|e| CliError::PolicyViolation(format!("{CHECKPOINT_FILE}: {e}")))?;
    let cp_path = checkpoint_path(log_file);
    if let Some(parent) = cp_path.parent().filter(|p| !p.as_os_str().is_empty()) {
        std::fs::create_dir_all(parent)?;
    }
    kayo_cas_core::atomic_replace(&cp_path, text.as_bytes())?;
    Ok(pin)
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

/// Opens the log at `path`, anchored to every pin of `pins` (plain when `pins` is empty).
///
/// # Errors
/// Returns [`CliError::PolicyViolation`] when the log fails verification, is missing while
/// anchored, or does not extend every pinned checkpoint.
pub fn open_log(path: &Path, pins: &[CheckpointPin]) -> Result<Box<TransparencyLog>, CliError> {
    let Some(widest) = pins.iter().max_by_key(|p| p.tree_size) else {
        return open_plain(path);
    };
    if !path.is_file() {
        return Err(CliError::PolicyViolation(format!(
            "min_checkpoint {widest} anchors the transparency log but `{}` is missing",
            path.file_name()
                .map_or_else(String::new, |n| n.to_string_lossy().into_owned())
        )));
    }
    let probe = open_plain(path)?;
    let leaves = probe.leaf_hashes().map_err(|e| log_err(&e))?;
    let entries = probe.entries().map_err(|e| log_err(&e))?;
    for pin in pins {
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
    }
    let size = usize::try_from(widest.tree_size).unwrap_or(usize::MAX);
    let head = size
        .checked_sub(1)
        .and_then(|i| entries.get(i))
        .map(|e| e.entry_blake3)
        .unwrap_or_default();
    let anchor = LogCheckpoint {
        tree_size: widest.tree_size,
        root: TaggedDigest::sha256(widest.digest),
        head_blake3: head,
    };
    drop(probe);
    open_pinned(path, &anchor)
}

/// Opens an explicit `--log` or auto-discovered `<subject_dir>/transparency-log.ndjson` for
/// read-only verification / revocation checking.
///
/// # Errors
/// Returns [`CliError::PolicyViolation`] when the log fails integrity or anchor checks.
pub fn open_log_for_check(
    explicit: Option<&Path>,
    subject: &Path,
) -> Result<Option<Box<TransparencyLog>>, CliError> {
    let Some(path) = explicit
        .map(resolve_log_file)
        .or_else(|| discover_log(subject))
    else {
        return Ok(None);
    };
    let pins = log_pins(&path, Some(subject))?;
    if !path.is_file() && pins.is_empty() && explicit.is_none() {
        return Ok(None);
    }
    open_log(&path, &pins).map(Some)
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
        if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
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
