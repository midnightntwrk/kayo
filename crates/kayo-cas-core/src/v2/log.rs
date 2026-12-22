//! P3 append-only local NDJSON transparency log with a `prev_blake3` hash chain, permanent
//! revocations, and RFC 6962 `SHA-256` checkpoints.

use std::collections::BTreeSet;
use std::fs::{self, File, OpenOptions};
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::sync::{RwLock, RwLockReadGuard};

use serde::{Deserialize, Serialize};

use crate::{ArtifactKind, ContentDigest};

use super::V2Error;
use super::hash::{
    TaggedDigest, b3, base64_std, derive_kind_digest, rfc6962_inclusion_proof, rfc6962_leaf_hash,
    rfc6962_root,
};
use super::records::{LogEvent, log_entry_digest};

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
    #[must_use]
    pub fn c2sp_body(&self, origin: &str) -> String {
        format!(
            "{origin}\n{}\n{}\n",
            self.tree_size,
            base64_std(&self.root.bytes)
        )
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

#[derive(Clone, Debug, Default)]
pub(super) struct LogState {
    entries: Vec<LogEntry>,
    leaf_hashes: Vec<[u8; 32]>,
    bytes: Vec<u8>,
    revoked: BTreeSet<ContentDigest>,
    records: BTreeSet<ContentDigest>,
}

impl LogState {
    fn head(&self) -> ContentDigest {
        self.entries
            .last()
            .map_or_else(ContentDigest::default, |entry| entry.entry_blake3)
    }

    pub(super) fn is_revoked(&self, cert: &ContentDigest) -> bool {
        self.revoked.contains(cert)
    }

    /// Checks `event` against the current state without mutating it.
    pub(super) fn check(&self, event: &LogEvent) -> Result<(), V2Error> {
        event.validate()?;
        if let Some(record) = event.record_digest()
            && self.records.contains(&record)
        {
            return Err(V2Error::Duplicate(record));
        }
        match event {
            LogEvent::Inclusion { cert_digest }
            | LogEvent::SignOff(super::SignOffRecord { cert_digest, .. })
                if self.is_revoked(cert_digest) =>
            {
                Err(V2Error::Revoked(*cert_digest))
            }
            LogEvent::Supersede { new, .. } if self.is_revoked(new) => Err(V2Error::Revoked(*new)),
            LogEvent::Inclusion { .. }
            | LogEvent::SignOff(_)
            | LogEvent::Revocation(_)
            | LogEvent::Supersede { .. }
            | LogEvent::KeyEvent { .. } => Ok(()),
        }
    }

    fn apply(&mut self, event: &LogEvent) {
        if let Some(record) = event.record_digest() {
            self.records.insert(record);
        }
        if let LogEvent::Revocation(record) = event {
            self.revoked.insert(record.cert_digest);
        }
    }

    /// Checks and appends `event`, returning the new entry and its NDJSON line.
    pub(super) fn push(&mut self, event: LogEvent) -> Result<LogEntry, V2Error> {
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
        let line = serde_json::to_string(&entry)
            .map_err(|err| V2Error::Serialization(format!("log entry encode: {err}")))?;
        self.apply(&entry.event);
        self.leaf_hashes.push(entry.leaf_hash());
        self.bytes.extend_from_slice(line.as_bytes());
        self.bytes.push(b'\n');
        self.entries.push(entry.clone());
        Ok(entry)
    }

    fn parse(bytes: &[u8]) -> Result<Self, V2Error> {
        if bytes.last().is_some_and(|last| *last != b'\n') {
            return Err(V2Error::Integrity(
                "transparency log ends with a torn (unterminated) line".to_owned(),
            ));
        }
        let text = std::str::from_utf8(bytes)
            .map_err(|err| V2Error::Integrity(format!("transparency log is not UTF-8: {err}")))?;
        let mut state = Self::default();
        for (idx, line) in text.split_terminator('\n').enumerate() {
            let entry: LogEntry = serde_json::from_str(line).map_err(|err| {
                V2Error::Integrity(format!("transparency log line {}: {err}", idx + 1))
            })?;
            let expected_seq = u64::try_from(idx).unwrap_or(u64::MAX);
            if entry.seq != expected_seq || entry.prev_blake3 != state.head() {
                return Err(V2Error::Integrity(format!(
                    "transparency log hash chain broken at line {}",
                    idx + 1
                )));
            }
            let pushed = state.push(entry.event.clone()).map_err(|err| {
                V2Error::Integrity(format!(
                    "transparency log line {} replays invalidly: {err}",
                    idx + 1
                ))
            })?;
            if pushed != entry {
                return Err(V2Error::Integrity(format!(
                    "transparency log entry digest mismatch at line {}",
                    idx + 1
                )));
            }
        }
        if state.bytes != bytes {
            return Err(V2Error::Integrity(
                "transparency log is not in canonical NDJSON form".to_owned(),
            ));
        }
        Ok(state)
    }
}

/// P3 append-only local transparency log stored as canonical NDJSON.
///
/// The log is never garbage-collected. Every load re-verifies the full hash chain and the
/// canonical encoding, and a refresh refuses any history that does not extend the history
/// already observed by this handle. Appends rewrite the file atomically
/// (temp + `fsync` + `rename`) under an exclusive sibling `.lock` file.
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
    /// Opens (without creating) the NDJSON log at `path`, verifying its full hash chain.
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
        let lock = LogLock::open(&log.lock_path, false)?;
        let state = log.read_disk_state()?;
        drop(lock);
        *log.state.write().map_err(|_| poisoned())? = state;
        Ok(log)
    }

    /// Returns the NDJSON log path.
    #[must_use]
    pub fn path(&self) -> &Path {
        &self.path
    }

    fn read_disk_state(&self) -> Result<LogState, V2Error> {
        match fs::read(&self.path) {
            Ok(bytes) => LogState::parse(&bytes),
            Err(err) if err.kind() == ErrorKind::NotFound => Ok(LogState::default()),
            Err(err) => Err(err.into()),
        }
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
        let disk_len = match fs::metadata(&self.path) {
            Ok(meta) => meta.len(),
            Err(err) if err.kind() == ErrorKind::NotFound => 0,
            Err(err) => return Err(err.into()),
        };
        let known_len = u64::try_from(self.read_state()?.bytes.len()).unwrap_or(u64::MAX);
        if disk_len == known_len {
            return Ok(());
        }
        let lock = LogLock::open(&self.lock_path, false)?;
        let fresh = self.read_disk_state()?;
        drop(lock);
        self.adopt(fresh)
    }

    fn adopt(&self, fresh: LogState) -> Result<(), V2Error> {
        let mut guard = self.state.write().map_err(|_| poisoned())?;
        let known = guard.entries.len();
        let extends = fresh.entries.len() >= known
            && (known == 0 || fresh.entries[known - 1].entry_blake3 == guard.head());
        if !extends {
            return Err(V2Error::Integrity(format!(
                "transparency log history was rewritten (observed {known} entries, disk has {})",
                fresh.entries.len()
            )));
        }
        *guard = fresh;
        drop(guard);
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
        let fresh = self.read_disk_state()?;
        self.adopt(fresh.clone())?;
        let (events, extra) = plan(&fresh)?;
        if events.is_empty() {
            drop(lock);
            return Ok((Vec::new(), extra));
        }
        let mut next = fresh;
        let mut appended = Vec::with_capacity(events.len());
        for event in events {
            appended.push(next.push(event)?);
        }
        crate::atomic_replace(&self.path, &next.bytes)?;
        let mut guard = self.state.write().map_err(|_| poisoned())?;
        *guard = next;
        drop(guard);
        drop(lock);
        Ok((appended, extra))
    }

    /// Returns `true` once a [`LogEvent::Revocation`] for `cert` has been observed; revocation
    /// is permanent. Fails closed (returns `true`) if the state lock is poisoned. Call
    /// [`Self::refresh`] first to observe revocations appended by other processes.
    #[must_use]
    pub fn is_revoked(&self, cert: &ContentDigest) -> bool {
        self.state
            .read()
            .map_or(true, |state| state.is_revoked(cert))
    }

    /// Returns every revoked certificate identity.
    ///
    /// # Errors
    /// Returns [`V2Error::Integrity`] if the state lock is poisoned.
    pub fn revoked(&self) -> Result<BTreeSet<ContentDigest>, V2Error> {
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
                LogEvent::Inclusion { cert_digest } => keep(cert_digest),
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
    use crate::v2::records::tests::d;
    use crate::v2::{RevocationRecord, SignOffRecord, rfc6962_verify_inclusion};

    fn revocation(cert: u8) -> RevocationRecord {
        RevocationRecord {
            cert_digest: d(cert),
            revoker: "sec".to_owned(),
            reason: "unsound premise".to_owned(),
            superseded_by: None,
        }
    }

    fn signoff(cert: u8, signer: &str) -> SignOffRecord {
        SignOffRecord {
            cert_digest: d(cert),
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
        log.append(LogEvent::Inclusion { cert_digest: d(1) })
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
            LogEvent::Inclusion { cert_digest: d(2) },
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
        let body = checkpoint.c2sp_body("kayo.local/log");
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
        log.append(LogEvent::Inclusion { cert_digest: d(1) })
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
        let forked_event = LogEvent::Inclusion { cert_digest: d(3) };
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
        log.append(LogEvent::Inclusion { cert_digest: d(1) })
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
            log.append(LogEvent::Inclusion { cert_digest: d(1) }),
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
}
