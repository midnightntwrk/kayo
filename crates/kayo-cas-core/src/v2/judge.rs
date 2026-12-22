//! P2 sweepable judge index: `JudgeKey` → `EdgeCert` memoization on top of `store::CasStore`
//! that never serves or re-inserts a revoked certificate.

use std::collections::BTreeSet;
use std::fs::{File, OpenOptions};
use std::path::PathBuf;

use serde::{Deserialize, Serialize};

use crate::store::{CasStore, StoreError};
use crate::{ArtifactKind, ContentDigest};

use super::V2Error;
use super::hash::V2_FMT_VER;
use super::log::TransparencyLog;
use super::records::{EdgeCert, JudgeKey};

/// Ref table mapping [`JudgeKey::digest`] to the `EdgeCert` CAS blob digest.
pub const JUDGE_INDEX_NAMESPACE: &str = "v2-judge";

/// Ref table mapping [`EdgeCert::digest`] (certificate identity) to its CAS blob digest.
pub const CERT_INDEX_NAMESPACE: &str = "v2-cert";

const JUDGE_LOCK_FILE_NAME: &str = "v2-judge.lock";

/// Result of a successful [`JudgeIndex::put`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct JudgePut {
    /// Judge key digest.
    pub judge_key: ContentDigest,
    /// Certificate identity ([`EdgeCert::digest`]).
    pub cert_digest: ContentDigest,
    /// CAS blob digest of the stored canonical certificate.
    pub blob: ContentDigest,
    /// Identity of the different certificate previously memoized under the same key. It remains
    /// reachable through [`JudgeIndex::get_cert`].
    pub replaced: Option<ContentDigest>,
}

/// Counters reported by [`JudgeIndex::sweep_unreferenced`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct JudgeSweepReport {
    /// Judge-index entries inspected.
    pub inspected: u64,
    /// Judge-index entries kept.
    pub kept: u64,
    /// Entries dropped because their key was not referenced.
    pub dropped_unreferenced: u64,
    /// Entries dropped because their certificate is revoked.
    pub dropped_revoked: u64,
    /// Entries dropped because their blob was missing or failed verification.
    pub dropped_dangling: u64,
    /// Certificate-identity refs dropped.
    pub cert_refs_dropped: u64,
}

/// Locked, sweepable P2 judge index stored as two named ref tables of a [`CasStore`].
///
/// Certificate and verdict revocations recorded in the [`TransparencyLog`] are checked (after a
/// refresh) on every read and write, so a revoked certificate can never be served or re-inserted, even after
/// a [`Self::sweep_unreferenced`] followed by CAS garbage collection.
#[derive(Clone, Debug)]
pub struct JudgeIndex {
    store: CasStore,
    lock_path: PathBuf,
}

struct JudgeLock {
    file: File,
}

impl JudgeLock {
    fn open(index: &JudgeIndex, exclusive: bool) -> Result<Self, V2Error> {
        let file = OpenOptions::new()
            .create(true)
            .read(true)
            .write(true)
            .truncate(false)
            .open(&index.lock_path)?;
        if exclusive {
            file.lock()?;
        } else {
            file.lock_shared()?;
        }
        Ok(Self { file })
    }
}

impl Drop for JudgeLock {
    fn drop(&mut self) {
        let _ = self.file.unlock();
    }
}

enum Loaded {
    Missing,
    Cert(Box<EdgeCert>),
}

impl JudgeIndex {
    /// Opens the judge index of `store`.
    #[must_use]
    pub fn open(store: CasStore) -> Self {
        let lock_path = store.root().join(JUDGE_LOCK_FILE_NAME);
        Self { store, lock_path }
    }

    /// Returns the underlying [`CasStore`].
    #[must_use]
    pub const fn store(&self) -> &CasStore {
        &self.store
    }

    fn load_blob(&self, blob: &ContentDigest) -> Result<Loaded, V2Error> {
        let Some(envelope) = self.store.get_blob_envelope(blob)? else {
            return Ok(Loaded::Missing);
        };
        if envelope.kind != ArtifactKind::EdgeCert || envelope.schema != V2_FMT_VER {
            return Err(V2Error::Integrity(format!(
                "judge index blob {blob} is {:?} schema {}, expected EdgeCert schema {V2_FMT_VER}",
                envelope.kind, envelope.schema
            )));
        }
        let cert: EdgeCert = postcard::from_bytes(&envelope.payload)
            .map_err(|err| V2Error::Integrity(format!("judge index blob {blob}: {err}")))?;
        if cert != cert.canonicalized() {
            return Err(V2Error::Integrity(format!(
                "judge index blob {blob} is not a canonical EdgeCert"
            )));
        }
        Ok(Loaded::Cert(Box::new(cert)))
    }

    /// Deletes ref `key` under the exclusive lock if it still points at `blob`.
    fn purge_stale(
        &self,
        namespace: &str,
        key: &ContentDigest,
        blob: &ContentDigest,
    ) -> Result<(), V2Error> {
        let lock = JudgeLock::open(self, true)?;
        if self.store.get_ref(namespace, key)?.as_ref() == Some(blob) {
            self.store.delete_ref(namespace, key)?;
        }
        drop(lock);
        Ok(())
    }

    fn indexed_cert(&self, judge_key: &ContentDigest) -> Result<Option<ContentDigest>, V2Error> {
        let Some(blob) = self.store.get_ref(JUDGE_INDEX_NAMESPACE, judge_key)? else {
            return Ok(None);
        };
        Ok(match self.load_or_missing(&blob)? {
            Loaded::Cert(cert) => Some(cert.digest()),
            Loaded::Missing => None,
        })
    }

    /// Stores `cert` in the CAS and indexes it by its [`JudgeKey`] and identity.
    ///
    /// The latest certificate of a key wins; [`JudgePut::replaced`] reports a different one that
    /// it displaced, for example one with another dependency manifest or premise set.
    ///
    /// # Errors
    /// Returns [`V2Error::Revoked`] if the certificate or its verdict is revoked (before or
    /// during the write), [`V2Error::Invalid`] if it is malformed, or any store or log error.
    pub fn put(&self, log: &TransparencyLog, cert: &EdgeCert) -> Result<JudgePut, V2Error> {
        cert.validate()?;
        let cert_digest = cert.digest();
        let judge_key = cert.judge_key().digest();
        let lock = JudgeLock::open(self, true)?;
        log.refresh()?;
        if log.is_cert_revoked(cert) {
            return Err(V2Error::Revoked(cert_digest));
        }
        let replaced = self
            .indexed_cert(&judge_key)?
            .filter(|previous| *previous != cert_digest);
        let blob = self.store.put_typed_with_refs(
            ArtifactKind::EdgeCert,
            V2_FMT_VER,
            &[],
            &cert.canonicalized(),
        )?;
        self.store
            .put_ref(CERT_INDEX_NAMESPACE, &cert_digest, blob)?;
        self.store
            .put_ref(JUDGE_INDEX_NAMESPACE, &judge_key, blob)?;
        log.refresh()?;
        if log.is_cert_revoked(cert) {
            self.store.delete_ref(JUDGE_INDEX_NAMESPACE, &judge_key)?;
            self.store.delete_ref(CERT_INDEX_NAMESPACE, &cert_digest)?;
            return Err(V2Error::Revoked(cert_digest));
        }
        drop(lock);
        Ok(JudgePut {
            judge_key,
            cert_digest,
            blob,
            replaced,
        })
    }

    /// Looks up the memoized certificate for `key`.
    ///
    /// A dangling entry is purged and reported as a miss.
    ///
    /// # Errors
    /// Returns [`V2Error::Revoked`] (after purging the entry) if the stored certificate or its
    /// verdict is revoked, [`V2Error::Integrity`] if the stored certificate does not match
    /// `key`, or any store or log error.
    pub fn get(&self, log: &TransparencyLog, key: &JudgeKey) -> Result<Option<EdgeCert>, V2Error> {
        let key_digest = key.digest();
        let lock = JudgeLock::open(self, false)?;
        log.refresh()?;
        let Some(blob) = self.store.get_ref(JUDGE_INDEX_NAMESPACE, &key_digest)? else {
            return Ok(None);
        };
        let loaded = self.load_blob(&blob)?;
        drop(lock);
        let Loaded::Cert(cert) = loaded else {
            self.purge_stale(JUDGE_INDEX_NAMESPACE, &key_digest, &blob)?;
            return Ok(None);
        };
        if cert.judge_key().digest() != key_digest {
            return Err(V2Error::Integrity(format!(
                "judge index entry {key_digest} holds a certificate for a different key"
            )));
        }
        if log.is_cert_revoked(&cert) {
            let cert_digest = cert.digest();
            self.purge_stale(JUDGE_INDEX_NAMESPACE, &key_digest, &blob)?;
            self.purge_stale(CERT_INDEX_NAMESPACE, &cert_digest, &blob)?;
            return Err(V2Error::Revoked(cert_digest));
        }
        Ok(Some(*cert))
    }

    /// Looks up a certificate by its identity ([`EdgeCert::digest`]).
    ///
    /// # Errors
    /// Returns [`V2Error::Revoked`] (after purging the identity ref) if the certificate or its
    /// verdict is revoked, [`V2Error::Integrity`] on an identity mismatch, or any store or log
    /// error.
    pub fn get_cert(
        &self,
        log: &TransparencyLog,
        cert_digest: &ContentDigest,
    ) -> Result<Option<EdgeCert>, V2Error> {
        let lock = JudgeLock::open(self, false)?;
        log.refresh()?;
        let blob = self.store.get_ref(CERT_INDEX_NAMESPACE, cert_digest)?;
        let loaded = match &blob {
            Some(blob) if !log.is_revoked(cert_digest) => self.load_blob(blob)?,
            _ => Loaded::Missing,
        };
        drop(lock);
        let revoked = match &loaded {
            Loaded::Cert(cert) if cert.digest() != *cert_digest => {
                return Err(V2Error::Integrity(format!(
                    "certificate ref {cert_digest} holds a different certificate"
                )));
            }
            Loaded::Cert(cert) => log.is_cert_revoked(cert),
            Loaded::Missing => log.is_revoked(cert_digest),
        };
        if revoked {
            if let Some(blob) = &blob {
                self.purge_stale(CERT_INDEX_NAMESPACE, cert_digest, blob)?;
            }
            return Err(V2Error::Revoked(*cert_digest));
        }
        Ok(match loaded {
            Loaded::Cert(cert) => Some(*cert),
            Loaded::Missing => None,
        })
    }

    /// Loads a blob for a sweep, treating an integrity failure as missing.
    fn load_or_missing(&self, blob: &ContentDigest) -> Result<Loaded, V2Error> {
        match self.load_blob(blob) {
            Err(V2Error::Integrity(_) | V2Error::Store(StoreError::Integrity(_))) => {
                Ok(Loaded::Missing)
            }
            loaded => loaded,
        }
    }

    fn is_ref_revoked(
        &self,
        log: &TransparencyLog,
        cert_digest: &ContentDigest,
        blob: &ContentDigest,
    ) -> Result<bool, V2Error> {
        Ok(log.is_revoked(cert_digest)
            || matches!(self.load_or_missing(blob)?, Loaded::Cert(cert) if log.is_cert_revoked(&cert)))
    }

    /// Sweeps judge-index entries whose key is not in `referenced`, whose certificate is
    /// revoked, or whose blob is missing or corrupt, then drops identity refs that are revoked
    /// or neither held by a surviving entry nor a log GC root. Swept blobs become garbage for
    /// the next `CasStore` GC.
    ///
    /// # Errors
    /// Returns any store or log error; per-entry integrity failures are swept, not raised.
    pub fn sweep_unreferenced(
        &self,
        log: &TransparencyLog,
        referenced: &BTreeSet<ContentDigest>,
    ) -> Result<JudgeSweepReport, V2Error> {
        let lock = JudgeLock::open(self, true)?;
        log.refresh()?;
        let log_roots = log.gc_roots()?;
        let mut report = JudgeSweepReport::default();
        let mut live_blobs = BTreeSet::new();
        for (key, blob) in self.store.list_refs(JUDGE_INDEX_NAMESPACE)? {
            report.inspected += 1;
            let loaded = self.load_or_missing(&blob)?;
            let drop_counter = match &loaded {
                Loaded::Missing => Some(&mut report.dropped_dangling),
                Loaded::Cert(cert) if log.is_cert_revoked(cert) => {
                    Some(&mut report.dropped_revoked)
                }
                Loaded::Cert(cert) if cert.judge_key().digest() != key => {
                    Some(&mut report.dropped_dangling)
                }
                Loaded::Cert(_) if !referenced.contains(&key) => {
                    Some(&mut report.dropped_unreferenced)
                }
                Loaded::Cert(_) => None,
            };
            if let Some(counter) = drop_counter {
                *counter += 1;
                self.store.delete_ref(JUDGE_INDEX_NAMESPACE, &key)?;
            } else {
                report.kept += 1;
                live_blobs.insert(blob);
            }
        }
        for (cert_digest, blob) in self.store.list_refs(CERT_INDEX_NAMESPACE)? {
            let keep = (live_blobs.contains(&blob) || log_roots.contains(&cert_digest))
                && !self.is_ref_revoked(log, &cert_digest, &blob)?;
            if !keep {
                report.cert_refs_dropped += 1;
                self.store.delete_ref(CERT_INDEX_NAMESPACE, &cert_digest)?;
            }
        }
        drop(lock);
        Ok(report)
    }

    /// Resolves the log's P4 GC roots to the CAS blob digests of their indexed certificates,
    /// for use as a `store::ActiveKeySource::Digests` root set.
    ///
    /// # Errors
    /// Returns any store or log error.
    pub fn cas_roots(&self, log: &TransparencyLog) -> Result<BTreeSet<ContentDigest>, V2Error> {
        let lock = JudgeLock::open(self, false)?;
        log.refresh()?;
        let roots = log.gc_roots()?;
        let mut blobs = BTreeSet::new();
        for (cert, blob) in self.store.list_refs(CERT_INDEX_NAMESPACE)? {
            if roots.contains(&cert) && !self.is_ref_revoked(log, &cert, &blob)? {
                blobs.insert(blob);
            }
        }
        drop(lock);
        Ok(blobs)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::store::{ActiveKeySource, GcOptions};
    use crate::v2::records::tests::{d, sample_cert};
    use crate::v2::{LogEvent, RevocationRecord, RevocationScope, SignOffRecord};

    fn fixture() -> (tempfile::TempDir, JudgeIndex, TransparencyLog) {
        let dir = tempfile::tempdir().expect("tempdir");
        let store = CasStore::open(dir.path().join("cas")).expect("cas");
        let index = JudgeIndex::open(store);
        let log = TransparencyLog::open(dir.path().join("transparency/log.ndjson")).expect("log");
        (dir, index, log)
    }

    fn revoke(log: &TransparencyLog, cert: ContentDigest) {
        log.append(LogEvent::Revocation(RevocationRecord {
            scope: RevocationScope::Cert(cert),
            revoker: "sec".to_owned(),
            reason: "unsound".to_owned(),
            superseded_by: None,
        }))
        .expect("revoke");
    }

    #[test]
    fn put_get_and_dep_manifest_bump_is_a_hit() {
        let (_dir, index, log) = fixture();
        let cert = sample_cert(1);
        let put = index.put(&log, &cert).expect("put");
        assert_eq!(put.cert_digest, cert.digest());
        let got = index
            .get(&log, &cert.judge_key())
            .expect("get")
            .expect("hit");
        assert_eq!(got, cert.canonicalized());
        let mut bumped = cert.clone();
        bumped.dep_manifest_digest = d(0x42);
        assert_eq!(
            index.get(&log, &bumped.judge_key()).expect("get"),
            Some(cert.canonicalized())
        );
        let mut other = cert.clone();
        other.import_pins[0].def_semantic = Some(d(0x43));
        assert_eq!(index.get(&log, &other.judge_key()).expect("get"), None);
        assert_eq!(
            index.get_cert(&log, &cert.digest()).expect("get_cert"),
            Some(cert.canonicalized())
        );
    }

    #[test]
    fn sweep_drops_unreferenced_and_keeps_referenced() {
        let (_dir, index, log) = fixture();
        let keep = sample_cert(1);
        let drop_me = sample_cert(2);
        index.put(&log, &keep).expect("put keep");
        index.put(&log, &drop_me).expect("put drop");
        let referenced = BTreeSet::from([keep.judge_key().digest()]);
        let report = index.sweep_unreferenced(&log, &referenced).expect("sweep");
        assert_eq!(report.inspected, 2);
        assert_eq!(report.kept, 1);
        assert_eq!(report.dropped_unreferenced, 1);
        assert_eq!(report.cert_refs_dropped, 1);
        assert!(index.get(&log, &keep.judge_key()).expect("get").is_some());
        assert!(
            index
                .get(&log, &drop_me.judge_key())
                .expect("get")
                .is_none()
        );

        let gc = index
            .store()
            .gc_with_config(&[], GcOptions::default())
            .expect("gc");
        assert_eq!(gc.swept_entries, 1);
        assert_eq!(gc.kept_entries, 1);
    }

    #[test]
    fn logged_signoff_roots_certificate_across_sweep() {
        let (_dir, index, log) = fixture();
        let cert = sample_cert(1);
        let put = index.put(&log, &cert).expect("put");
        log.append(LogEvent::SignOff(SignOffRecord::new(&cert, "alice", "")))
        .expect("signoff");
        let report = index
            .sweep_unreferenced(&log, &BTreeSet::new())
            .expect("sweep");
        assert_eq!(report.dropped_unreferenced, 1);
        assert_eq!(report.cert_refs_dropped, 0);
        assert_eq!(
            index.cas_roots(&log).expect("roots"),
            BTreeSet::from([put.blob])
        );
        index
            .store()
            .gc_with_config(
                &[ActiveKeySource::Digests(
                    index.cas_roots(&log).expect("roots"),
                )],
                GcOptions::default(),
            )
            .expect("gc");
        assert_eq!(
            index.get_cert(&log, &put.cert_digest).expect("get_cert"),
            Some(cert.canonicalized())
        );
    }

    #[test]
    fn revoked_cert_cannot_resurrect_after_full_gc_and_sweep() {
        let (dir, index, log) = fixture();
        let cert = sample_cert(1);
        let survivor = sample_cert(7);
        let put = index.put(&log, &cert).expect("put");
        index.put(&log, &survivor).expect("put survivor");
        log.append(LogEvent::inclusion(&cert))
        .expect("include");

        let other_process = TransparencyLog::open(log.path()).expect("second handle");
        revoke(&other_process, put.cert_digest);

        let referenced = BTreeSet::from([cert.judge_key().digest(), survivor.judge_key().digest()]);
        let report = index.sweep_unreferenced(&log, &referenced).expect("sweep");
        assert!(log.is_revoked(&put.cert_digest));
        assert_eq!(report.inspected, 2);
        assert_eq!(report.kept, 1);
        assert_eq!(report.dropped_revoked, 1);
        assert_eq!(report.cert_refs_dropped, 1);
        let gc = index
            .store()
            .gc_with_config(
                &[ActiveKeySource::Digests(
                    index.cas_roots(&log).expect("roots"),
                )],
                GcOptions::default(),
            )
            .expect("gc");
        assert_eq!(gc.swept_entries, 1);
        assert!(index.store().get_blob(&put.blob).expect("blob").is_none());
        assert!(!log.gc_roots().expect("roots").contains(&put.cert_digest));

        assert!(matches!(
            index.put(&log, &cert),
            Err(V2Error::Revoked(digest)) if digest == put.cert_digest
        ));
        assert!(matches!(
            index.get_cert(&log, &put.cert_digest),
            Err(V2Error::Revoked(_))
        ));
        assert!(index.get(&log, &cert.judge_key()).expect("miss").is_none());
        assert!(matches!(
            log.append(LogEvent::inclusion(&cert)),
            Err(V2Error::Revoked(_))
        ));

        let stale_blob = index
            .store()
            .put_typed_with_refs(
                ArtifactKind::EdgeCert,
                V2_FMT_VER,
                &[],
                &cert.canonicalized(),
            )
            .expect("stale writer blob");
        index
            .store()
            .put_ref(
                JUDGE_INDEX_NAMESPACE,
                &cert.judge_key().digest(),
                stale_blob,
            )
            .expect("stale writer ref");
        assert!(matches!(
            index.get(&log, &cert.judge_key()),
            Err(V2Error::Revoked(_))
        ));
        assert!(
            index
                .get(&log, &cert.judge_key())
                .expect("purged")
                .is_none()
        );

        drop(index);
        drop(log);
        let reopened_log =
            TransparencyLog::open(dir.path().join("transparency/log.ndjson")).expect("reopen");
        let reopened =
            JudgeIndex::open(CasStore::open(dir.path().join("cas")).expect("cas reopen"));
        assert!(reopened_log.is_revoked(&put.cert_digest));
        assert!(matches!(
            reopened.put(&reopened_log, &cert),
            Err(V2Error::Revoked(_))
        ));
        assert!(
            reopened
                .get(&reopened_log, &survivor.judge_key())
                .expect("survivor")
                .is_some()
        );
    }

    #[test]
    fn corrupt_or_mismatched_entries_are_swept_as_dangling() {
        let (_dir, index, log) = fixture();
        let cert = sample_cert(1);
        let wrong = index
            .store()
            .put_blob(ArtifactKind::OutcomeRecord, b"not a cert")
            .expect("blob");
        index
            .store()
            .put_ref(JUDGE_INDEX_NAMESPACE, &cert.judge_key().digest(), wrong)
            .expect("ref");
        assert!(matches!(
            index.get(&log, &cert.judge_key()),
            Err(V2Error::Integrity(_))
        ));
        let report = index
            .sweep_unreferenced(&log, &BTreeSet::from([cert.judge_key().digest()]))
            .expect("sweep");
        assert_eq!(report.dropped_dangling, 1);
        assert!(index.get(&log, &cert.judge_key()).expect("miss").is_none());
    }

    #[test]
    fn hidden_subject_body_edit_is_a_cache_miss() {
        let (_dir, index, log) = fixture();
        let cert = sample_cert(1);
        index.put(&log, &cert).expect("put");
        let mut impl_edit = cert.clone();
        impl_edit.subject_bound_impl = d(0x44);
        let mut spec_edit = cert.clone();
        spec_edit.subject_bound_spec = d(0x45);
        for edited in [&impl_edit, &spec_edit] {
            assert_eq!(edited.stmt_digest, cert.stmt_digest);
            assert_eq!(index.get(&log, &edited.judge_key()).expect("get"), None);
        }
        assert_eq!(index.put(&log, &impl_edit).expect("put").replaced, None);
        assert_eq!(
            index.get(&log, &cert.judge_key()).expect("get"),
            Some(cert.canonicalized())
        );
    }

    #[test]
    fn verdict_revocation_blocks_manifest_and_sandbox_variants() {
        let (_dir, index, log) = fixture();
        let cert = sample_cert(1);
        let mut manifest_newline = cert.clone();
        manifest_newline.dep_manifest_digest = d(0x61);
        let mut unsandboxed = cert.clone();
        unsandboxed.comparator_cfg_digest = d(0x62);
        index.put(&log, &unsandboxed).expect("put variant");
        log.append(LogEvent::SignOff(SignOffRecord::new(&unsandboxed, "ci", "")))
            .expect("sign variant");
        for record in RevocationRecord::for_cert(&cert, "sec", "unsound", None) {
            log.append(LogEvent::Revocation(record)).expect("revoke");
        }
        for variant in [&cert, &manifest_newline, &unsandboxed] {
            assert!(matches!(
                index.put(&log, variant),
                Err(V2Error::Revoked(digest)) if digest == variant.digest()
            ));
        }
        assert!(index.cas_roots(&log).expect("roots").is_empty());
        assert!(matches!(
            index.get_cert(&log, &unsandboxed.digest()),
            Err(V2Error::Revoked(_))
        ));
        assert!(matches!(
            index.get(&log, &unsandboxed.judge_key()),
            Err(V2Error::Revoked(_))
        ));
        assert_eq!(index.get(&log, &unsandboxed.judge_key()).expect("purged"), None);
    }

    #[test]
    fn put_reports_a_displaced_certificate() {
        let (_dir, index, log) = fixture();
        let cert = sample_cert(1);
        let mut conditional = cert.clone();
        conditional.premises.push("p".to_owned());
        assert_eq!(index.put(&log, &cert).expect("put").replaced, None);
        assert_eq!(index.put(&log, &cert).expect("again").replaced, None);
        assert_eq!(
            index.put(&log, &conditional).expect("displace").replaced,
            Some(cert.digest())
        );
        assert_eq!(
            index.get_cert(&log, &cert.digest()).expect("get_cert"),
            Some(cert.canonicalized())
        );
    }
}
