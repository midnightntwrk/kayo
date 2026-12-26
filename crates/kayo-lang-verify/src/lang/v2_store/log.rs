//! Append-only local NDJSON transparency log with a `prev_blake3` hash chain, permanent
//! revocations, RFC 6962 `SHA-256` checkpoints, and CAS GC-root projection.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, Metadata, OpenOptions};
use std::io::{ErrorKind, Read as _};
use std::path::{Path, PathBuf};
use std::sync::{RwLock, RwLockReadGuard};
use std::time::{Duration, SystemTime};

use kayo_cas_core::v2::{V2Error, b3, derive_kind_digest};
use kayo_cas_core::{ArtifactKind, ContentDigest};
use serde::{Deserialize, Serialize};

use super::hash::{DigestAlg, TaggedDigest, rfc6962_leaf_hash, rfc6962_root};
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
    fn require_sha256_root(&self) -> Result<(), V2Error> {
        if self.root.alg != DigestAlg::Sha256 {
            return Err(V2Error::Invalid(format!(
                "checkpoint root {} is not a sha256 digest",
                self.root
            )));
        }
        Ok(())
    }

    /// Computes the internal `kayo/v2/TransparencyCheckpoint/<fmt_ver>` digest.
    #[must_use]
    pub fn digest(&self) -> ContentDigest {
        let mut bytes = Vec::with_capacity(8 + 33 + 32);
        bytes.extend_from_slice(&self.tree_size.to_le_bytes());
        bytes.extend_from_slice(&self.root.to_wire());
        bytes.extend_from_slice(self.head_blake3.as_bytes());
        derive_kind_digest(ArtifactKind::TransparencyCheckpoint, &bytes)
    }
}

/// One unsuperseded revocation in a transparency log.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ActiveRevocation {
    /// Revoked scope (`Cert` or `Verdict`).
    pub scope: RevocationScope,
    /// Revoker identity.
    pub revoker: String,
    /// Revocation reason.
    pub reason: String,
    /// Optional replacement certificate identity.
    pub superseded_by: Option<ContentDigest>,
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

    fn is_settled(&self) -> bool {
        self.modified
            .elapsed()
            .is_ok_and(|elapsed| elapsed >= STAMP_SETTLE)
    }
}

#[derive(Clone, Debug, Default)]
struct LogState {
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

    fn is_revoked(&self, digest: &ContentDigest) -> bool {
        self.is_scope_revoked(digest, digest)
            || self
                .scopes_of(digest)
                .iter()
                .any(|scope| self.revoked.contains(scope))
    }

    fn has_record(&self, record: &ContentDigest) -> bool {
        self.records.contains(record)
    }

    fn scopes_of(&self, cert: &ContentDigest) -> Vec<RevocationScope> {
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

    fn check(&self, event: &LogEvent) -> Result<(), V2Error> {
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
            LogEvent::Supersede { .. } => {}
        }
    }

    fn push(&mut self, event: LogEvent) -> Result<(LogEntry, String), V2Error> {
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

/// Append-only local transparency log stored as canonical NDJSON.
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
    /// Returns [`V2Error::Integrity`] if the log is missing, truncated, or diverges from
    /// `min_checkpoint`.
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
    /// Returns [`V2Error::Revoked`], [`V2Error::Duplicate`], or any I/O or integrity error.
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

    fn transact<T>(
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
            kayo_cas_core::atomic_replace(&self.path, &bytes)?;
            *state = next;
        }
        drop(state);
        drop(lock);
        Ok((appended, extra))
    }

    /// Returns `true` once a [`LogEvent::Revocation`] covering `digest` has been observed.
    #[must_use]
    pub fn is_revoked(&self, digest: &ContentDigest) -> bool {
        self.state
            .read()
            .map_or(true, |state| state.is_revoked(digest))
    }

    /// Returns `true` once a revocation of `cert` or of its verdict has been observed.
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

    /// Returns every revocation in this log that is not superseded by an unrevoked signed-off
    /// replacement certificate.
    ///
    /// # Errors
    /// Returns [`V2Error::Integrity`] if the state lock is poisoned.
    pub fn active_revocations(&self) -> Result<Vec<ActiveRevocation>, V2Error> {
        let state = self.read_state()?;
        let live_signoffs: BTreeSet<ContentDigest> = state
            .entries
            .iter()
            .filter_map(|entry| match &entry.event {
                LogEvent::SignOff(record) if !state.is_revoked(&record.cert_digest) => {
                    Some(record.cert_digest)
                }
                _ => None,
            })
            .collect();
        let mut out = Vec::new();
        for entry in &state.entries {
            let LogEvent::Revocation(record) = &entry.event else {
                continue;
            };
            let replaced = record
                .superseded_by
                .as_ref()
                .is_some_and(|next| live_signoffs.contains(next));
            if !replaced {
                out.push(ActiveRevocation {
                    scope: record.scope,
                    revoker: record.revoker.clone(),
                    reason: record.reason.clone(),
                    superseded_by: record.superseded_by,
                });
            }
        }
        Ok(out)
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

    /// Returns the CAS GC roots: every digest referenced by a log entry whose certificate is not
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
    use crate::lang::v2_store::records::tests::{d, sample_cert};
    use crate::lang::v2_store::{SignOffRecord, ToolchainDigest};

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
    fn append_reopen_checkpoint_and_gc_roots() {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("transparency").join("log.ndjson");
        let log = TransparencyLog::open(&path).expect("open");
        assert!(log.is_empty().expect("empty"));
        assert_eq!(log.checkpoint_sha256().expect("root"), rfc6962_root(&[]));
        log.append(include(1)).expect("inclusion");
        let s1 = signoff(1, "alice");
        log.append(LogEvent::SignOff(s1.clone())).expect("signoff");
        log.append_all(vec![
            LogEvent::Supersede {
                old: d(1),
                new: d(2),
            },
            include(2),
        ])
        .expect("batch");
        let cp = log.checkpoint().expect("cp");
        assert_eq!(cp.tree_size, 4);
        assert_eq!(log.len().expect("len"), 4);

        let reopened = TransparencyLog::open_anchored(&path, &cp).expect("anchored reopen");
        assert_eq!(reopened.checkpoint().expect("cp"), cp);

        let rev = revocation(1);
        reopened
            .append(LogEvent::Revocation(rev.clone()))
            .expect("revoke");
        assert!(reopened.is_revoked(&d(1)));
        assert!(reopened.append(include(1)).is_err());

        let roots = reopened.gc_roots().expect("gc_roots");
        assert!(!roots.contains(&d(1)));
        assert!(!roots.contains(&s1.digest()));
        assert!(roots.contains(&d(2)));
        assert!(roots.contains(&rev.digest()));

        let active = reopened.active_revocations().expect("active");
        assert_eq!(active.len(), 1);
        assert_eq!(active[0].scope, RevocationScope::Cert(d(1)));
    }

    #[test]
    fn verdict_revocation_covers_cross_toolchain_certs() {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("log.ndjson");
        let log = TransparencyLog::open(&path).expect("open");
        let c1 = sample_cert(1);
        let mut c2 = c1.clone();
        c2.toolchain_id = ToolchainDigest::from_lean_toolchain(d(77));
        assert_ne!(c1.digest(), c2.digest());
        assert_eq!(c1.verdict_digest(), c2.verdict_digest());

        log.append(LogEvent::Revocation(RevocationRecord {
            scope: RevocationScope::Verdict(c1.verdict_digest()),
            revoker: "sec".to_owned(),
            reason: "broken law".to_owned(),
            superseded_by: None,
        }))
        .expect("revoke verdict");
        assert!(log.is_cert_revoked(&c1));
        assert!(log.is_cert_revoked(&c2));
    }

    #[test]
    fn superseded_revocation_is_not_active_once_replacement_is_signed_off() {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("log.ndjson");
        let log = TransparencyLog::open(&path).expect("open");
        let c1 = sample_cert(1);
        let c2 = sample_cert(2);
        log.append(LogEvent::SignOff(SignOffRecord::new(&c1, "alice", "v1")))
            .expect("sign c1");
        log.append(LogEvent::Revocation(RevocationRecord {
            scope: RevocationScope::Cert(c1.digest()),
            revoker: "sec".to_owned(),
            reason: "superseded".to_owned(),
            superseded_by: Some(c2.digest()),
        }))
        .expect("revoke c1");
        assert_eq!(log.active_revocations().expect("active").len(), 1);
        log.append(LogEvent::SignOff(SignOffRecord::new(&c2, "alice", "v2")))
            .expect("sign c2");
        assert!(log.active_revocations().expect("active").is_empty());
    }
}
