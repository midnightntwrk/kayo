//! P3 append-only local NDJSON transparency log with a `prev_blake3` hash chain, permanent
//! revocations, and RFC 6962 `SHA-256` checkpoints.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, Metadata, OpenOptions};
use std::io::{ErrorKind, Read as _};
use std::path::{Path, PathBuf};
use std::sync::{RwLock, RwLockReadGuard};
use std::time::{Duration, SystemTime};

use serde::{Deserialize, Serialize};

use crate::{ArtifactKind, ContentDigest};

use super::V2Error;
use super::hash::{
    DigestAlg, TaggedDigest, b3, base64_std, derive_kind_digest, rfc6962_inclusion_proof,
    rfc6962_leaf_hash, rfc6962_root, rfc9162_consistency_proof,
};
use super::records::{EdgeCert, LogEvent, RevocationRecord, RevocationScope, log_entry_digest};

/// Domain prefix of the canonical `BLAKE3`-bearing leaf bytes fed to RFC 6962 hashing.
pub const LOG_LEAF_MAGIC: &[u8] = b"kayo/v2/log-leaf/1\0";

/// One hash-chained transparency-log entry (one NDJSON line).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LogEntry {
    /// Zero-based sequence number.
    pub seq: u64,
    /// Predecessor's [`Self::entry_blake3`] (all-zero for `seq == 0`).
    #[serde(with = "b3")]
    pub prev_blake3: ContentDigest,
    /// Hash-chain digest of this entry ([`log_entry_digest`]).
    #[serde(with = "b3")]
    pub entry_blake3: ContentDigest,
    /// Logged event.
    pub event: LogEvent,
}

impl LogEntry {
    /// Returns the canonical leaf bytes `LOG_LEAF_MAGIC || seq_le || prev_blake3 ||
    /// entry_blake3`.
    #[must_use]
    pub fn leaf_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(LOG_LEAF_MAGIC.len() + 8 + 64);
        out.extend_from_slice(LOG_LEAF_MAGIC);
        out.extend_from_slice(&self.seq.to_le_bytes());
        out.extend_from_slice(self.prev_blake3.as_bytes());
        out.extend_from_slice(self.entry_blake3.as_bytes());
        out
    }

    /// Returns the RFC 6962 leaf hash of [`Self::leaf_bytes`].
    #[must_use]
    pub fn leaf_hash(&self) -> [u8; 32] {
        rfc6962_leaf_hash(&self.leaf_bytes())
    }
}

/// RFC 6962 `SHA-256` checkpoint over every log leaf.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LogCheckpoint {
    /// Number of leaves.
    pub tree_size: u64,
    /// RFC 6962 Merkle tree hash (`sha256`).
    pub root: TaggedDigest,
    /// `BLAKE3` hash-chain head (all-zero for an empty log).
    #[serde(with = "b3")]
    pub head_blake3: ContentDigest,
}

impl LogCheckpoint {
    /// Returns the C2SP `tlog-checkpoint` note body `<origin>\n<size>\n<base64 root>\n`.
    ///
    /// # Errors
    /// Returns [`V2Error::Invalid`] if `origin` is empty or contains a newline or another
    /// control character, or if the root is not a `SHA-256` digest.
    pub fn c2sp_body(&self, origin: &str) -> Result<String, V2Error> {
        if origin.is_empty() || origin.chars().any(char::is_control) {
            return Err(V2Error::Invalid(format!(
                "C2SP checkpoint origin `{}` must be one non-empty line",
                origin.escape_debug()
            )));
        }
        self.require_sha256_root()?;
        Ok(format!(
            "{origin}\n{}\n{}\n",
            self.tree_size,
            base64_std(&self.root.bytes)
        ))
    }

    fn require_sha256_root(&self) -> Result<(), V2Error> {
        if self.root.alg != DigestAlg::Sha256 {
            return Err(V2Error::Invalid(format!(
                "checkpoint root {} is not a sha256 digest",
                self.root
            )));
        }
        Ok(())
    }

    /// Computes the internal `kayo/v2/TransparencyCheckpoint/1` digest.
    #[must_use]
    pub fn digest(&self) -> ContentDigest {
        let mut bytes = Vec::with_capacity(8 + 33 + 32);
        bytes.extend_from_slice(&self.tree_size.to_le_bytes());
        bytes.extend_from_slice(&self.root.to_wire());
        bytes.extend_from_slice(self.head_blake3.as_bytes());
        derive_kind_digest(ArtifactKind::TransparencyCheckpoint, &bytes)
    }
}

const STAMP_SETTLE: Duration = Duration::from_millis(100);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct FileStamp {
    len: u64,
    modified: SystemTime,
    unix: [i128; 3],
}

impl FileStamp {
    fn of(meta: &Metadata) -> std::io::Result<Self> {
        #[cfg(unix)]
        let unix = {
            use std::os::unix::fs::MetadataExt as _;
            [
                i128::from(meta.dev()),
                i128::from(meta.ino()),
                i128::from(meta.ctime()) * 1_000_000_000 + i128::from(meta.ctime_nsec()),
            ]
        };
        #[cfg(not(unix))]
        let unix = [0; 3];
        Ok(Self {
            len: meta.len(),
            modified: meta.modified()?,
            unix,
        })
    }

    /// Returns `true` when a later write is certain to change the stamp: the file was last
    /// modified longer ago than the coarsest expected timestamp granularity.
    fn is_settled(&self) -> bool {
        self.modified
            .elapsed()
            .is_ok_and(|elapsed| elapsed >= STAMP_SETTLE)
    }
}

#[derive(Clone, Debug, Default)]
pub(super) struct LogState {
    entries: Vec<LogEntry>,
    leaf_hashes: Vec<[u8; 32]>,
    prefix_len: usize,
    prefix_hasher: blake3::Hasher,
    stamp: Option<FileStamp>,
    revoked: BTreeSet<RevocationScope>,
    verdicts: BTreeMap<ContentDigest, BTreeSet<ContentDigest>>,
    records: BTreeSet<ContentDigest>,
}

impl LogState {
    fn head(&self) -> ContentDigest {
        self.entries
            .last()
            .map_or_else(ContentDigest::default, |entry| entry.entry_blake3)
    }

    fn is_scope_revoked(&self, cert: &ContentDigest, verdict: &ContentDigest) -> bool {
        self.revoked.contains(&RevocationScope::Cert(*cert))
            || self.revoked.contains(&RevocationScope::Verdict(*verdict))
    }

    pub(super) fn is_revoked(&self, digest: &ContentDigest) -> bool {
        self.is_scope_revoked(digest, digest)
            || self
                .scopes_of(digest)
                .iter()
                .any(|scope| self.revoked.contains(scope))
    }

    pub(super) fn has_record(&self, record: &ContentDigest) -> bool {
        self.records.contains(record)
    }

    /// Returns every scope covering certificate identity `cert`, as far as logged events link
    /// `cert` to its verdict.
    pub(super) fn scopes_of(&self, cert: &ContentDigest) -> Vec<RevocationScope> {
        std::iter::once(RevocationScope::Cert(*cert))
            .chain(
                self.verdicts
                    .get(cert)
                    .into_iter()
                    .flatten()
                    .map(|verdict| RevocationScope::Verdict(*verdict)),
            )
            .collect()
    }

    fn check_revocation(&self, record: &RevocationRecord) -> Result<(), V2Error> {
        let Some(next) = &record.superseded_by else {
            return Ok(());
        };
        if self.is_revoked(next) {
            return Err(V2Error::Revoked(*next));
        }
        if self.scopes_of(next).contains(&record.scope) {
            return Err(V2Error::Invalid(format!(
                "revocation of {} covers its own replacement {next}",
                record.scope.digest()
            )));
        }
        Ok(())
    }

    /// Checks `event` against the current state without mutating it.
    pub(super) fn check(&self, event: &LogEvent) -> Result<(), V2Error> {
        event.validate()?;
        if let Some(record) = event.record_digest()
            && self.has_record(&record)
        {
            return Err(V2Error::Duplicate(record));
        }
        match event {
            LogEvent::Inclusion {
                cert_digest,
                verdict_digest,
            }
            | LogEvent::SignOff(super::SignOffRecord {
                cert_digest,
                verdict_digest,
                ..
            }) => {
                if self.is_revoked(cert_digest)
                    || self.is_scope_revoked(cert_digest, verdict_digest)
                {
                    return Err(V2Error::Revoked(*cert_digest));
                }
                Ok(())
            }
            LogEvent::Supersede { old, new } => {
                for cert in [old, new] {
                    if self.is_revoked(cert) {
                        return Err(V2Error::Revoked(*cert));
                    }
                }
                Ok(())
            }
            LogEvent::Revocation(record) => self.check_revocation(record),
            LogEvent::KeyEvent { .. } => Ok(()),
        }
    }

    fn apply(&mut self, event: &LogEvent) {
        if let Some(record) = event.record_digest() {
            self.records.insert(record);
        }
        match event {
            LogEvent::Revocation(record) => {
                self.revoked.insert(record.scope);
            }
            LogEvent::Inclusion {
                cert_digest,
                verdict_digest,
            }
            | LogEvent::SignOff(super::SignOffRecord {
                cert_digest,
                verdict_digest,
                ..
            }) => {
                self.verdicts
                    .entry(*cert_digest)
                    .or_default()
                    .insert(*verdict_digest);
            }
            LogEvent::Supersede { .. } | LogEvent::KeyEvent { .. } => {}
        }
    }

    /// Checks and appends `event`, returning the new entry and its newline-terminated NDJSON
    /// line.
    pub(super) fn push(&mut self, event: LogEvent) -> Result<(LogEntry, String), V2Error> {
        self.check(&event)?;
        let seq = u64::try_from(self.entries.len())
            .map_err(|_| V2Error::Integrity("transparency log length overflow".to_owned()))?;
        let prev_blake3 = self.head();
        let entry = LogEntry {
            seq,
            prev_blake3,
            entry_blake3: log_entry_digest(seq, &prev_blake3, &event),
            event,
        };
        let mut line = serde_json::to_string(&entry)
            .map_err(|err| V2Error::Serialization(format!("log entry encode: {err}")))?;
        line.push('\n');
        self.apply(&entry.event);
        self.leaf_hashes.push(entry.leaf_hash());
        self.prefix_hasher.update(line.as_bytes());
        self.prefix_len += line.len();
        self.entries.push(entry.clone());
        Ok((entry, line))
    }

    /// Returns the state after `bytes`, which must start with the prefix already verified by
    /// `self`; only the tail is parsed.
    fn extended(&self, bytes: &[u8]) -> Result<Self, V2Error> {
        let known = self.entries.len();
        let Some((prefix, tail)) = bytes.split_at_checked(self.prefix_len) else {
            return Err(V2Error::Integrity(format!(
                "transparency log history was truncated to {} bytes (verified {} bytes, {known} entries)",
                bytes.len(),
                self.prefix_len
            )));
        };
        if blake3::hash(prefix) != self.prefix_hasher.finalize() {
            return Err(V2Error::Integrity(format!(
                "transparency log history was rewritten within the {known} verified entries"
            )));
        }
        let mut next = self.clone();
        next.replay(tail)?;
        Ok(next)
    }

    fn replay(&mut self, tail: &[u8]) -> Result<(), V2Error> {
        if tail.last().is_some_and(|last| *last != b'\n') {
            return Err(V2Error::Integrity(
                "transparency log ends with a torn (unterminated) line".to_owned(),
            ));
        }
        let text = std::str::from_utf8(tail)
            .map_err(|err| V2Error::Integrity(format!("transparency log is not UTF-8: {err}")))?;
        for line in text.split_inclusive('\n') {
            let number = self.entries.len() + 1;
            let entry: LogEntry = serde_json::from_str(line).map_err(|err| {
                V2Error::Integrity(format!("transparency log line {number}: {err}"))
            })?;
            let expected_seq = u64::try_from(self.entries.len()).unwrap_or(u64::MAX);
            if entry.seq != expected_seq || entry.prev_blake3 != self.head() {
                return Err(V2Error::Integrity(format!(
                    "transparency log hash chain broken at line {number}"
                )));
            }
            let (pushed, canonical) = self.push(entry.event.clone()).map_err(|err| {
                V2Error::Integrity(format!(
                    "transparency log line {number} replays invalidly: {err}"
                ))
            })?;
            if pushed != entry {
                return Err(V2Error::Integrity(format!(
                    "transparency log entry digest mismatch at line {number}"
                )));
            }
            if canonical != line {
                return Err(V2Error::Integrity(format!(
                    "transparency log line {number} is not in canonical NDJSON form"
                )));
            }
        }
        Ok(())
    }

    /// Checks that this state extends the history committed by `anchor`.
    fn check_anchor(&self, anchor: &LogCheckpoint) -> Result<(), V2Error> {
        anchor.require_sha256_root()?;
        let size = usize::try_from(anchor.tree_size).unwrap_or(usize::MAX);
        let Some(prefix) = self.leaf_hashes.get(..size) else {
            return Err(V2Error::Integrity(format!(
                "transparency log has {} entries, fewer than the {} of the anchored checkpoint",
                self.leaf_hashes.len(),
                anchor.tree_size
            )));
        };
        let head = size
            .checked_sub(1)
            .and_then(|last| self.entries.get(last))
            .map_or_else(ContentDigest::default, |entry| entry.entry_blake3);
        if rfc6962_root(prefix) != anchor.root.bytes || head != anchor.head_blake3 {
            return Err(V2Error::Integrity(format!(
                "transparency log is inconsistent with the anchored checkpoint of {} entries",
                anchor.tree_size
            )));
        }
        Ok(())
    }
}

/// P3 append-only local transparency log stored as canonical NDJSON.
///
/// The log is never garbage-collected. Opening verifies the full hash chain and the canonical
/// encoding. Every later load re-hashes the prefix already verified by this handle whenever the
/// file metadata changed, refuses any history that does not extend it, and verifies the new
/// tail. Appends rewrite the file atomically and durably (temp + `fsync` + `rename` + directory
/// `fsync`) under an exclusive sibling `.lock` file.
///
/// A handle detects only rewrites of the history it has observed; [`Self::open_anchored`]
/// extends that protection across processes.
#[derive(Debug)]
pub struct TransparencyLog {
    path: PathBuf,
    lock_path: PathBuf,
    state: RwLock<LogState>,
}

struct LogLock {
    file: File,
}

impl LogLock {
    fn open(path: &Path, exclusive: bool) -> Result<Self, V2Error> {
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent)?;
        }
        let file = OpenOptions::new()
            .create(true)
            .read(true)
            .write(true)
            .truncate(false)
            .open(path)?;
        if exclusive {
            file.lock()?;
        } else {
            file.lock_shared()?;
        }
        Ok(Self { file })
    }
}

impl Drop for LogLock {
    fn drop(&mut self) {
        let _ = self.file.unlock();
    }
}

fn poisoned() -> V2Error {
    V2Error::Integrity("transparency log state lock poisoned".to_owned())
}

impl TransparencyLog {
    /// Opens the NDJSON log at `path`, verifying its full hash chain.
    ///
    /// A missing log opens as an empty log; [`Self::open_anchored`] rejects it instead. The log
    /// file is not created, but its parent directory and the sibling `.lock` file are.
    ///
    /// # Errors
    /// Returns [`V2Error::Integrity`] on any chain, digest, replay, or canonical-form failure.
    pub fn open(path: impl Into<PathBuf>) -> Result<Self, V2Error> {
        let path = path.into();
        let mut lock_name = path.file_name().unwrap_or_default().to_os_string();
        lock_name.push(".lock");
        let lock_path = path.with_file_name(lock_name);
        let log = Self {
            path,
            lock_path,
            state: RwLock::new(LogState::default()),
        };
        log.refresh()?;
        Ok(log)
    }

    /// Opens the NDJSON log at `path` and requires it to extend the trusted `min_checkpoint`.
    ///
    /// # Errors
    /// Returns [`V2Error::Integrity`] if the log is missing, has fewer than
    /// `min_checkpoint.tree_size` entries, or its first `tree_size` entries do not have the
    /// checkpoint's root and hash-chain head; [`V2Error::Invalid`] if the checkpoint root is not
    /// a `SHA-256` digest; or any error of [`Self::open`].
    pub fn open_anchored(
        path: impl Into<PathBuf>,
        min_checkpoint: &LogCheckpoint,
    ) -> Result<Self, V2Error> {
        let path = path.into();
        if !path.try_exists()? {
            return Err(V2Error::Integrity(format!(
                "anchored transparency log {} is missing",
                path.display()
            )));
        }
        let log = Self::open(path)?;
        log.read_state()?.check_anchor(min_checkpoint)?;
        Ok(log)
    }

    /// Returns the NDJSON log path.
    #[must_use]
    pub fn path(&self) -> &Path {
        &self.path
    }

    /// Loads the on-disk log into `state`, returning its bytes. The caller holds the file lock.
    fn load_locked(&self, state: &mut LogState) -> Result<Vec<u8>, V2Error> {
        let mut bytes = Vec::new();
        let stamp = match File::open(&self.path) {
            Ok(mut file) => {
                let stamp = FileStamp::of(&file.metadata()?)?;
                file.read_to_end(&mut bytes)?;
                stamp.is_settled().then_some(stamp)
            }
            Err(err) if err.kind() == ErrorKind::NotFound => None,
            Err(err) => return Err(err.into()),
        };
        let mut next = state.extended(&bytes)?;
        next.stamp = stamp;
        *state = next;
        Ok(bytes)
    }

    fn read_state(&self) -> Result<RwLockReadGuard<'_, LogState>, V2Error> {
        self.state.read().map_err(|_| poisoned())
    }

    /// Reloads appends made by other handles or processes, refusing rewritten history.
    ///
    /// Unchanged file metadata (device, inode, length, modification and change times) skips the
    /// load; any change re-hashes the verified prefix.
    ///
    /// # Errors
    /// Returns [`V2Error::Integrity`] if the on-disk log fails verification or no longer
    /// extends the history already observed.
    pub fn refresh(&self) -> Result<(), V2Error> {
        if let Some(known) = self.read_state()?.stamp
            && let Ok(meta) = fs::metadata(&self.path)
            && FileStamp::of(&meta)? == known
        {
            return Ok(());
        }
        let lock = LogLock::open(&self.lock_path, false)?;
        let mut state = self.state.write().map_err(|_| poisoned())?;
        self.load_locked(&mut state)?;
        drop(state);
        drop(lock);
        Ok(())
    }

    /// Atomically appends `event`, returning the new entry.
    ///
    /// # Errors
    /// Returns [`V2Error::Revoked`] when including, signing off, or superseding toward a revoked
    /// certificate, [`V2Error::Duplicate`] for an already-logged record, or any I/O or
    /// integrity error.
    pub fn append(&self, event: LogEvent) -> Result<LogEntry, V2Error> {
        let (mut entries, ()) = self.transact(|_| Ok((vec![event], ())))?;
        entries
            .pop()
            .ok_or_else(|| V2Error::Integrity("append produced no entry".to_owned()))
    }

    /// Atomically appends every event in order; nothing is written if any event is rejected.
    ///
    /// # Errors
    /// Returns the first rejection, or any I/O or integrity error.
    pub fn append_all(&self, events: Vec<LogEvent>) -> Result<Vec<LogEntry>, V2Error> {
        self.transact(|_| Ok((events, ())))
            .map(|(entries, ())| entries)
    }

    /// Runs `plan` against the freshest on-disk state under the exclusive lock and atomically
    /// appends the events it returns.
    pub(super) fn transact<T>(
        &self,
        plan: impl FnOnce(&LogState) -> Result<(Vec<LogEvent>, T), V2Error>,
    ) -> Result<(Vec<LogEntry>, T), V2Error> {
        let lock = LogLock::open(&self.lock_path, true)?;
        let mut state = self.state.write().map_err(|_| poisoned())?;
        let mut bytes = self.load_locked(&mut state)?;
        let (events, extra) = plan(&state)?;
        let mut appended = Vec::with_capacity(events.len());
        if !events.is_empty() {
            let mut next = state.clone();
            next.stamp = None;
            for event in events {
                let (entry, line) = next.push(event)?;
                bytes.extend_from_slice(line.as_bytes());
                appended.push(entry);
            }
            crate::atomic_replace(&self.path, &bytes)?;
            *state = next;
        }
        drop(state);
        drop(lock);
        Ok((appended, extra))
    }

    /// Returns `true` once a [`LogEvent::Revocation`] covering `digest` has been observed;
    /// revocation is permanent.
    ///
    /// `digest` is a certificate identity or a verdict digest. A certificate identity is also
    /// revoked by its verdict when a logged inclusion or sign-off links the two; callers holding
    /// the certificate must use [`Self::is_cert_revoked`], which needs no link. Fails closed
    /// (returns `true`) if the state lock is poisoned. Call [`Self::refresh`] first to observe
    /// revocations appended by other processes.
    #[must_use]
    pub fn is_revoked(&self, digest: &ContentDigest) -> bool {
        self.state
            .read()
            .map_or(true, |state| state.is_revoked(digest))
    }

    /// Returns `true` once a revocation of `cert` or of its verdict has been observed. Fails
    /// closed (returns `true`) if the state lock is poisoned.
    #[must_use]
    pub fn is_cert_revoked(&self, cert: &EdgeCert) -> bool {
        self.is_revoked(&cert.digest()) || self.is_revoked(&cert.verdict_digest())
    }

    /// Returns every revoked certificate and verdict.
    ///
    /// # Errors
    /// Returns [`V2Error::Integrity`] if the state lock is poisoned.
    pub fn revoked(&self) -> Result<BTreeSet<RevocationScope>, V2Error> {
        Ok(self.read_state()?.revoked.clone())
    }

    /// Returns the number of entries.
    ///
    /// # Errors
    /// Returns [`V2Error::Integrity`] if the state lock is poisoned.
    pub fn len(&self) -> Result<usize, V2Error> {
        Ok(self.read_state()?.entries.len())
    }

    /// Returns `true` when the log has no entries.
    ///
    /// # Errors
    /// Returns [`V2Error::Integrity`] if the state lock is poisoned.
    pub fn is_empty(&self) -> Result<bool, V2Error> {
        Ok(self.read_state()?.entries.is_empty())
    }

    /// Returns a copy of every entry in sequence order.
    ///
    /// # Errors
    /// Returns [`V2Error::Integrity`] if the state lock is poisoned.
    pub fn entries(&self) -> Result<Vec<LogEntry>, V2Error> {
        Ok(self.read_state()?.entries.clone())
    }

    /// Returns the RFC 6962 leaf hashes of every entry in sequence order.
    ///
    /// # Errors
    /// Returns [`V2Error::Integrity`] if the state lock is poisoned.
    pub fn leaf_hashes(&self) -> Result<Vec<[u8; 32]>, V2Error> {
        Ok(self.read_state()?.leaf_hashes.clone())
    }

    /// Computes the RFC 6962 `SHA-256` Merkle tree hash over every log leaf.
    ///
    /// # Errors
    /// Returns [`V2Error::Integrity`] if the state lock is poisoned.
    pub fn checkpoint_sha256(&self) -> Result<[u8; 32], V2Error> {
        Ok(rfc6962_root(&self.read_state()?.leaf_hashes))
    }

    /// Returns the current [`LogCheckpoint`].
    ///
    /// # Errors
    /// Returns [`V2Error::Integrity`] if the state lock is poisoned.
    pub fn checkpoint(&self) -> Result<LogCheckpoint, V2Error> {
        let state = self.read_state()?;
        Ok(LogCheckpoint {
            tree_size: u64::try_from(state.leaf_hashes.len()).unwrap_or(u64::MAX),
            root: TaggedDigest::sha256(rfc6962_root(&state.leaf_hashes)),
            head_blake3: state.head(),
        })
    }

    /// Returns the RFC 6962 inclusion proof for entry `seq` against the current checkpoint.
    ///
    /// # Errors
    /// Returns [`V2Error::Integrity`] if the state lock is poisoned.
    pub fn inclusion_proof(&self, seq: u64) -> Result<Option<Vec<[u8; 32]>>, V2Error> {
        let Ok(index) = usize::try_from(seq) else {
            return Ok(None);
        };
        Ok(rfc6962_inclusion_proof(
            &self.read_state()?.leaf_hashes,
            index,
        ))
    }

    /// Returns the RFC 9162 consistency proof between the first `first_size` entries and the
    /// current checkpoint, or `None` if the log is shorter.
    ///
    /// # Errors
    /// Returns [`V2Error::Integrity`] if the state lock is poisoned.
    pub fn consistency_proof(&self, first_size: u64) -> Result<Option<Vec<[u8; 32]>>, V2Error> {
        let Ok(first_size) = usize::try_from(first_size) else {
            return Ok(None);
        };
        Ok(rfc9162_consistency_proof(
            &self.read_state()?.leaf_hashes,
            first_size,
        ))
    }

    /// Returns the P4 GC roots: every digest referenced by a log entry whose certificate is not
    /// revoked, plus every revocation record digest.
    ///
    /// # Errors
    /// Returns [`V2Error::Integrity`] if the state lock is poisoned.
    pub fn gc_roots(&self) -> Result<BTreeSet<ContentDigest>, V2Error> {
        let state = self.read_state()?;
        let mut roots = BTreeSet::new();
        let mut keep = |digest: &ContentDigest| {
            if !state.is_revoked(digest) {
                roots.insert(*digest);
            }
        };
        for entry in &state.entries {
            match &entry.event {
                LogEvent::Inclusion { cert_digest, .. } => keep(cert_digest),
                LogEvent::SignOff(record) => {
                    if !state.is_revoked(&record.cert_digest) {
                        keep(&record.cert_digest);
                        keep(&record.digest());
                    }
                }
                LogEvent::Revocation(record) => {
                    if let Some(next) = &record.superseded_by {
                        keep(next);
                    }
                }
                LogEvent::Supersede { old, new } => {
                    keep(old);
                    keep(new);
                }
                LogEvent::KeyEvent {
                    material_digest, ..
                } => keep(material_digest),
            }
        }
        for entry in &state.entries {
            if let LogEvent::Revocation(record) = &entry.event {
                roots.insert(record.digest());
            }
        }
        drop(state);
        Ok(roots)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::v2::records::tests::{d, sample_cert};
    use crate::v2::{
        SignOffRecord, ToolchainDigest, rfc6962_verify_inclusion, verify_consistency_proof,
    };

    fn include(cert: u8) -> LogEvent {
        LogEvent::Inclusion {
            cert_digest: d(cert),
            verdict_digest: d(cert | 0x80),
        }
    }

    fn revocation(cert: u8) -> RevocationRecord {
        RevocationRecord {
            scope: RevocationScope::Cert(d(cert)),
            revoker: "sec".to_owned(),
            reason: "unsound premise".to_owned(),
            superseded_by: None,
        }
    }

    fn signoff(cert: u8, signer: &str) -> SignOffRecord {
        SignOffRecord {
            cert_digest: d(cert),
            verdict_digest: d(cert | 0x80),
            signer: signer.to_owned(),
            comment: "lgtm".to_owned(),
        }
    }

    #[test]
    fn append_reopen_checkpoint_and_inclusion_proofs() {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("transparency").join("log.ndjson");
        let log = TransparencyLog::open(&path).expect("open");
        assert!(log.is_empty().expect("empty"));
        assert_eq!(log.checkpoint_sha256().expect("root"), rfc6962_root(&[]));
        log.append(include(1))
            .expect("inclusion");
        log.append(LogEvent::SignOff(signoff(1, "alice")))
            .expect("signoff");
        log.append_all(vec![
            LogEvent::KeyEvent {
                key_id: "ci-1".to_owned(),
                action: crate::v2::KeyAction::Register,
                material_digest: d(9),
            },
            LogEvent::Supersede {
                old: d(1),
                new: d(2),
            },
            include(2),
        ])
        .expect("batch");
        let entries = log.entries().expect("entries");
        assert_eq!(entries.len(), 5);
        for pair in entries.windows(2) {
            assert_eq!(pair[1].prev_blake3, pair[0].entry_blake3);
        }
        assert_eq!(entries[0].prev_blake3, ContentDigest::default());

        let reopened = TransparencyLog::open(&path).expect("reopen");
        assert_eq!(reopened.entries().expect("entries"), entries);
        let checkpoint = reopened.checkpoint().expect("checkpoint");
        assert_eq!(checkpoint.tree_size, 5);
        assert_eq!(
            checkpoint.root.bytes,
            log.checkpoint_sha256().expect("root")
        );
        assert_eq!(checkpoint.head_blake3, entries[4].entry_blake3);
        let body = checkpoint.c2sp_body("kayo.local/log").expect("origin");
        assert!(body.starts_with("kayo.local/log\n5\n"));
        assert!(body.ends_with("=\n"));
        for entry in &entries {
            let proof = reopened
                .inclusion_proof(entry.seq)
                .expect("proof")
                .expect("in range");
            assert!(rfc6962_verify_inclusion(
                &entry.leaf_hash(),
                entry.seq,
                checkpoint.tree_size,
                &proof,
                &checkpoint.root.bytes
            ));
        }
        assert_eq!(reopened.inclusion_proof(5).expect("proof"), None);
    }

    #[test]
    fn tampering_and_torn_lines_fail_closed() {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("log.ndjson");
        let log = TransparencyLog::open(&path).expect("open");
        log.append(include(1))
            .expect("inclusion");
        log.append(LogEvent::SignOff(signoff(1, "alice")))
            .expect("signoff");
        let good = fs::read_to_string(&path).expect("read");

        fs::write(&path, good.replace("alice", "mallory")).expect("tamper");
        assert!(matches!(
            TransparencyLog::open(&path),
            Err(V2Error::Integrity(_))
        ));
        fs::write(&path, &good[..good.len() - 1]).expect("torn");
        assert!(matches!(
            TransparencyLog::open(&path),
            Err(V2Error::Integrity(_))
        ));
        let first_line_len = good.find('\n').expect("newline") + 1;
        fs::write(&path, &good[first_line_len..]).expect("drop head");
        assert!(matches!(
            TransparencyLog::open(&path),
            Err(V2Error::Integrity(_))
        ));
        fs::write(&path, good.replace("\":", "\": ")).expect("non-canonical");
        assert!(matches!(
            TransparencyLog::open(&path),
            Err(V2Error::Integrity(_))
        ));

        fs::write(&path, &good).expect("restore");
        let observer = TransparencyLog::open(&path).expect("observer");
        let head = observer.entries().expect("entries")[0].entry_blake3;
        let forked_event = include(3);
        let forked = LogEntry {
            seq: 1,
            prev_blake3: head,
            entry_blake3: log_entry_digest(1, &head, &forked_event),
            event: forked_event,
        };
        let forked_line = serde_json::to_string(&forked).expect("json");
        fs::write(&path, format!("{}{forked_line}\n", &good[..first_line_len])).expect("fork");
        TransparencyLog::open(&path).expect("fork is self-consistent");
        assert!(matches!(observer.refresh(), Err(V2Error::Integrity(_))));
    }

    #[test]
    fn revocation_is_permanent_and_dominates() {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("log.ndjson");
        let log = TransparencyLog::open(&path).expect("open");
        let other = TransparencyLog::open(&path).expect("second handle");
        log.append(include(1))
            .expect("inclusion");
        log.append(LogEvent::SignOff(signoff(1, "alice")))
            .expect("signoff");
        assert!(matches!(
            log.append(LogEvent::SignOff(signoff(1, "alice"))),
            Err(V2Error::Duplicate(_))
        ));
        let roots_before = log.gc_roots().expect("roots");
        assert!(roots_before.contains(&d(1)));

        let rev = revocation(1);
        other
            .append(LogEvent::Revocation(rev.clone()))
            .expect("revoke");
        assert!(!log.is_revoked(&d(1)), "stale handle until refresh");
        log.refresh().expect("refresh");
        assert!(log.is_revoked(&d(1)));
        assert!(matches!(
            log.append(include(1)),
            Err(V2Error::Revoked(_))
        ));
        assert!(matches!(
            log.append(LogEvent::SignOff(signoff(1, "bob"))),
            Err(V2Error::Revoked(_))
        ));
        assert!(matches!(
            log.append(LogEvent::Supersede {
                old: d(5),
                new: d(1)
            }),
            Err(V2Error::Revoked(_))
        ));
        assert!(matches!(
            log.append(LogEvent::Revocation(rev.clone())),
            Err(V2Error::Duplicate(_))
        ));
        let roots = log.gc_roots().expect("roots");
        assert!(!roots.contains(&d(1)));
        assert!(!roots.contains(&signoff(1, "alice").digest()));
        assert!(roots.contains(&rev.digest()));

        drop(log);
        drop(other);
        let reopened = TransparencyLog::open(&path).expect("reopen");
        assert!(reopened.is_revoked(&d(1)));
        assert_eq!(reopened.revoked().expect("revoked").len(), 1);
    }

    #[test]
    fn verdict_revocation_survives_manifest_sandbox_and_toolchain_mutation() {
        let dir = tempfile::tempdir().expect("tempdir");
        let log = TransparencyLog::open(dir.path().join("log.ndjson")).expect("open");
        let cert = sample_cert(1);
        let mut manifest_newline = cert.clone();
        manifest_newline.dep_manifest_digest = d(0x61);
        let mut unsandboxed = cert.clone();
        unsandboxed.comparator_cfg_digest = d(0x62);
        let mut swapped_bwrap = cert.clone();
        swapped_bwrap.toolchain_id = ToolchainDigest::from_lean_toolchain(d(0x64));
        log.append(LogEvent::inclusion(&cert)).expect("include");
        log.append(LogEvent::inclusion(&manifest_newline))
            .expect("include variant");
        log.append_all(
            RevocationRecord::for_cert(&cert, "sec", "unsound", None)
                .map(LogEvent::Revocation)
                .to_vec(),
        )
        .expect("revoke");
        for variant in [&cert, &manifest_newline, &unsandboxed, &swapped_bwrap] {
            assert!(log.is_cert_revoked(variant));
            for event in [
                LogEvent::inclusion(variant),
                LogEvent::SignOff(SignOffRecord::new(variant, "mallory", "")),
            ] {
                assert!(matches!(log.append(event), Err(V2Error::Revoked(_))));
            }
        }
        assert!(log.is_revoked(&manifest_newline.digest()), "linked by its inclusion");
        assert!(!log.gc_roots().expect("roots").contains(&manifest_newline.digest()));
        let mut other_claim = cert;
        other_claim.subject_bound_impl = d(0x63);
        other_claim.claim_digest = d(0x63);
        assert!(!log.is_cert_revoked(&other_claim));
        log.append(LogEvent::inclusion(&other_claim))
            .expect("fixed implementation");
    }

    #[test]
    fn replacements_may_not_be_revoked() {
        let dir = tempfile::tempdir().expect("tempdir");
        let log = TransparencyLog::open(dir.path().join("log.ndjson")).expect("open");
        log.append(include(3)).expect("include");
        log.append(LogEvent::Revocation(revocation(1)))
            .expect("revoke");
        let mut dangling = revocation(2);
        dangling.superseded_by = Some(d(1));
        assert!(matches!(
            log.append(LogEvent::Revocation(dangling)),
            Err(V2Error::Revoked(digest)) if digest == d(1)
        ));
        for (old, new) in [(1, 2), (2, 1)] {
            assert!(matches!(
                log.append(LogEvent::Supersede {
                    old: d(old),
                    new: d(new)
                }),
                Err(V2Error::Revoked(digest)) if digest == d(1)
            ));
        }
        let own_verdict = RevocationRecord {
            scope: RevocationScope::Verdict(d(0x83)),
            superseded_by: Some(d(3)),
            ..revocation(3)
        };
        assert!(matches!(
            log.append(LogEvent::Revocation(own_verdict)),
            Err(V2Error::Invalid(_))
        ));
    }

    fn rewrite_last(path: &Path, event: LogEvent) -> String {
        let text = fs::read_to_string(path).expect("read");
        let start = text[..text.len() - 1].rfind('\n').map_or(0, |at| at + 1);
        let last: LogEntry = serde_json::from_str(&text[start..]).expect("entry");
        let forged = LogEntry {
            entry_blake3: log_entry_digest(last.seq, &last.prev_blake3, &event),
            event,
            ..last
        };
        let line = serde_json::to_string(&forged).expect("json");
        format!("{}{line}\n", &text[..start])
    }

    #[test]
    fn same_length_revocation_swap_is_caught_on_refresh() {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("log.ndjson");
        let log = TransparencyLog::open(&path).expect("open");
        log.append(include(1)).expect("include");
        let line_len =
            |event: &LogEvent| serde_json::to_string(event).expect("json").len();
        let mut record = revocation(1);
        record.reason.clear();
        let bare = line_len(&LogEvent::Revocation(record.clone()));
        record.reason = "x".repeat(line_len(&include(2)) - bare);
        log.append(LogEvent::Revocation(record)).expect("revoke");

        for settle in [false, true] {
            let good = fs::read(&path).expect("read");
            if settle {
                std::thread::sleep(STAMP_SETTLE * 2);
            }
            log.refresh().expect("refresh");
            assert!(!settle || log.read_state().expect("state").stamp.is_some());
            let forged = rewrite_last(&path, include(2));
            assert_eq!(forged.len(), good.len());
            fs::write(&path, &forged).expect("tamper");
            let fresh = TransparencyLog::open(&path).expect("forgery is self-consistent");
            assert!(!fresh.is_revoked(&d(1)));
            assert!(matches!(log.refresh(), Err(V2Error::Integrity(_))));
            assert!(matches!(
                log.append(include(4)),
                Err(V2Error::Integrity(_))
            ));
            assert!(log.is_revoked(&d(1)), "the verified state is kept");
            fs::write(&path, &good).expect("restore");
            log.refresh().expect("restored");
        }

        let good = fs::read(&path).expect("read");
        let swapped = dir.path().join("swapped");
        fs::write(&swapped, &good).expect("copy");
        fs::rename(&swapped, &path).expect("swap identical inode");
        log.refresh().expect("identical content under a new inode");
        fs::write(&swapped, rewrite_last(&path, include(2))).expect("forge");
        fs::rename(&swapped, &path).expect("swap forged inode");
        assert!(matches!(log.refresh(), Err(V2Error::Integrity(_))));
        fs::remove_file(&path).expect("delete");
        assert!(matches!(log.refresh(), Err(V2Error::Integrity(_))));
    }

    #[test]
    fn open_anchored_fails_closed() {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("sub").join("log.ndjson");
        let writer_path = dir.path().join("writer.ndjson");
        let log = TransparencyLog::open(&writer_path).expect("open");
        let empty = log.checkpoint().expect("empty checkpoint");
        for cert in 1..=3 {
            log.append(include(cert)).expect("include");
        }
        let anchor = log.checkpoint().expect("anchor");
        assert!(matches!(
            TransparencyLog::open_anchored(&path, &anchor),
            Err(V2Error::Integrity(_))
        ));
        assert!(!path.parent().expect("parent").exists());
        for cert in 4..=7 {
            log.append(include(cert)).expect("include");
        }
        for checkpoint in [empty, anchor, log.checkpoint().expect("latest")] {
            TransparencyLog::open_anchored(&writer_path, &checkpoint).expect("consistent");
        }
        let latest = log.checkpoint().expect("latest");
        let proof = log.consistency_proof(3).expect("proof").expect("in range");
        assert!(verify_consistency_proof(
            anchor.tree_size,
            latest.tree_size,
            &anchor.root.bytes,
            &latest.root.bytes,
            &proof
        ));
        assert_eq!(log.consistency_proof(8).expect("proof"), None);

        let good = fs::read_to_string(&writer_path).expect("read");
        let two_lines: String = good.split_inclusive('\n').take(2).collect();
        fs::write(&writer_path, &two_lines).expect("truncate");
        assert!(matches!(
            TransparencyLog::open_anchored(&writer_path, &anchor),
            Err(V2Error::Integrity(_))
        ));
        let fork = TransparencyLog::open(&writer_path).expect("truncated log");
        for cert in 5..=9 {
            fork.append(include(cert)).expect("fork");
        }
        assert!(matches!(
            TransparencyLog::open_anchored(&writer_path, &anchor),
            Err(V2Error::Integrity(_))
        ));
        fs::write(&writer_path, &good).expect("restore");
        let wrong_alg = LogCheckpoint {
            root: TaggedDigest::blake3(ContentDigest::from_bytes(anchor.root.bytes)),
            ..anchor
        };
        assert!(matches!(
            TransparencyLog::open_anchored(&writer_path, &wrong_alg),
            Err(V2Error::Invalid(_))
        ));
        assert!(wrong_alg.c2sp_body("kayo.local/log").is_err());
        for origin in ["", "a\nb", "a\rb"] {
            assert!(matches!(anchor.c2sp_body(origin), Err(V2Error::Invalid(_))));
        }
        let mut json = serde_json::to_value(anchor).expect("json");
        serde_json::from_value::<LogCheckpoint>(json.clone()).expect("round trip");
        json["extra"] = serde_json::Value::Bool(true);
        assert!(serde_json::from_value::<LogCheckpoint>(json).is_err());
    }

    #[test]
    fn concurrent_refresh_and_append_never_report_a_rewrite() {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("log.ndjson");
        let shared = TransparencyLog::open(&path).expect("open");
        let other = TransparencyLog::open(&path).expect("second handle");
        std::thread::scope(|scope| {
            for log in [&shared, &other] {
                scope.spawn(move || {
                    for cert in 1..=25 {
                        log.append(include(cert)).expect("append");
                    }
                });
                for _ in 0..2 {
                    scope.spawn(move || {
                        for _ in 0..200 {
                            log.refresh().expect("refresh");
                        }
                    });
                }
            }
        });
        shared.refresh().expect("refresh");
        assert_eq!(shared.len().expect("len"), 50);
    }
}
