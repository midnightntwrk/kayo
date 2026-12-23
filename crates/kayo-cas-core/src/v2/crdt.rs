//! Git/jj-friendly 2-phase CRDT set of sign-offs and revocations stored as immutable,
//! digest-named TOML files (`signoffs/<blake3_hex>.toml`, `revocations/<blake3_hex>.toml`),
//! merged into the [`TransparencyLog`] by a single CI writer in deterministic digest order.
//!
//! Only revocations are merged into the log by default.
//! A CRDT sign-off file is unsigned: anyone who can write the directory can drop a record
//! naming any signer for any certificate digest.
//! Sign-off files are therefore git-reviewed artifacts, not log events.
//! The log accepts a sign-off only from an authenticated path: the live `kayo sign-off` append
//! of its own accepted run, or [`TransparencyLog::merge_crdt_with_authenticated_signoffs`]
//! with a caller-supplied authenticator.
//! Merging an unauthenticated revocation is safe, because a revocation can only remove trust.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::io::{ErrorKind, Read as _};
use std::path::{Path, PathBuf};

use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};

use crate::ContentDigest;

use super::V2Error;
use super::hash::{V2_FMT_VER, b3, parse_hex32};
use super::log::{LogState, TransparencyLog};
use super::records::{LogEvent, RevocationRecord, RevocationScope, SignOffRecord};

/// Directory (under the CRDT root) holding sign-off records.
pub const SIGNOFFS_DIR: &str = "signoffs";

/// Directory (under the CRDT root) holding revocation records.
pub const REVOCATIONS_DIR: &str = "revocations";

/// Maximum size in bytes of one CRDT record file.
pub const MAX_CRDT_FILE_BYTES: u64 = 1024 * 1024;

const SIGNOFF_SCHEMA: &str = "kayo-v2-signoff";
const REVOCATION_SCHEMA: &str = "kayo-v2-revocation";

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct SignOffToml {
    schema: String,
    fmt_ver: u16,
    #[serde(with = "b3")]
    cert_digest: ContentDigest,
    #[serde(with = "b3")]
    verdict_digest: ContentDigest,
    signer: String,
    comment: String,
}

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum ScopeKind {
    Cert,
    Verdict,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct RevocationToml {
    schema: String,
    fmt_ver: u16,
    scope: ScopeKind,
    #[serde(with = "b3")]
    digest: ContentDigest,
    revoker: String,
    reason: String,
    #[serde(default, with = "b3::opt")]
    superseded_by: Option<ContentDigest>,
}

trait CrdtRecord: Sized {
    type Wire: Serialize + DeserializeOwned;
    const DIR: &'static str;
    const SCHEMA: &'static str;

    fn to_wire(&self) -> Self::Wire;
    fn from_wire(wire: Self::Wire) -> Result<Self, V2Error>;
    fn validate(&self) -> Result<(), V2Error>;
    fn digest(&self) -> ContentDigest;
}

fn check_header(schema: &str, fmt_ver: u16, expected: &str) -> Result<(), V2Error> {
    if schema != expected || fmt_ver != V2_FMT_VER {
        return Err(V2Error::Integrity(format!(
            "CRDT record header `{schema}` v{fmt_ver} does not match `{expected}` v{V2_FMT_VER}"
        )));
    }
    Ok(())
}

impl CrdtRecord for SignOffRecord {
    type Wire = SignOffToml;
    const DIR: &'static str = SIGNOFFS_DIR;
    const SCHEMA: &'static str = SIGNOFF_SCHEMA;

    fn to_wire(&self) -> SignOffToml {
        SignOffToml {
            schema: SIGNOFF_SCHEMA.to_owned(),
            fmt_ver: V2_FMT_VER,
            cert_digest: self.cert_digest,
            verdict_digest: self.verdict_digest,
            signer: self.signer.clone(),
            comment: self.comment.clone(),
        }
    }

    fn from_wire(wire: SignOffToml) -> Result<Self, V2Error> {
        check_header(&wire.schema, wire.fmt_ver, SIGNOFF_SCHEMA)?;
        Ok(Self {
            cert_digest: wire.cert_digest,
            verdict_digest: wire.verdict_digest,
            signer: wire.signer,
            comment: wire.comment,
        })
    }

    fn validate(&self) -> Result<(), V2Error> {
        Self::validate(self)
    }

    fn digest(&self) -> ContentDigest {
        Self::digest(self)
    }
}

impl CrdtRecord for RevocationRecord {
    type Wire = RevocationToml;
    const DIR: &'static str = REVOCATIONS_DIR;
    const SCHEMA: &'static str = REVOCATION_SCHEMA;

    fn to_wire(&self) -> RevocationToml {
        RevocationToml {
            schema: REVOCATION_SCHEMA.to_owned(),
            fmt_ver: V2_FMT_VER,
            scope: match self.scope {
                RevocationScope::Cert(_) => ScopeKind::Cert,
                RevocationScope::Verdict(_) => ScopeKind::Verdict,
            },
            digest: *self.scope.digest(),
            revoker: self.revoker.clone(),
            reason: self.reason.clone(),
            superseded_by: self.superseded_by,
        }
    }

    fn from_wire(wire: RevocationToml) -> Result<Self, V2Error> {
        check_header(&wire.schema, wire.fmt_ver, REVOCATION_SCHEMA)?;
        Ok(Self {
            scope: match wire.scope {
                ScopeKind::Cert => RevocationScope::Cert(wire.digest),
                ScopeKind::Verdict => RevocationScope::Verdict(wire.digest),
            },
            revoker: wire.revoker,
            reason: wire.reason,
            superseded_by: wire.superseded_by,
        })
    }

    fn validate(&self) -> Result<(), V2Error> {
        Self::validate(self)
    }

    fn digest(&self) -> ContentDigest {
        Self::digest(self)
    }
}

/// Reads at most [`MAX_CRDT_FILE_BYTES`] of `path`, failing closed on a larger file.
fn read_bounded(path: &Path) -> Result<Vec<u8>, V2Error> {
    let file = File::open(path)?;
    let mut bytes = Vec::new();
    file.take(MAX_CRDT_FILE_BYTES + 1).read_to_end(&mut bytes)?;
    if bytes.len() as u64 > MAX_CRDT_FILE_BYTES {
        return Err(V2Error::Integrity(format!(
            "CRDT file {} exceeds {MAX_CRDT_FILE_BYTES} bytes",
            path.display()
        )));
    }
    Ok(bytes)
}

fn write_record<R: CrdtRecord>(dir: &Path, record: &R) -> Result<PathBuf, V2Error> {
    record.validate()?;
    let text = toml::to_string(&record.to_wire())
        .map_err(|err| V2Error::Serialization(format!("{} TOML encode: {err}", R::SCHEMA)))?;
    if text.len() as u64 > MAX_CRDT_FILE_BYTES {
        return Err(V2Error::Invalid(format!(
            "{} record exceeds {MAX_CRDT_FILE_BYTES} bytes",
            R::SCHEMA
        )));
    }
    let path = dir.join(R::DIR).join(format!("{}.toml", record.digest()));
    match read_bounded(&path) {
        Ok(existing) if existing == text.as_bytes() => return Ok(path),
        Ok(_) => {
            return Err(V2Error::Integrity(format!(
                "CRDT file {} already exists with different contents",
                path.display()
            )));
        }
        Err(V2Error::Io(err)) if err.kind() == ErrorKind::NotFound => {}
        Err(err) => return Err(err),
    }
    crate::atomic_replace(&path, text.as_bytes())?;
    Ok(path)
}

fn read_records<R: CrdtRecord>(dir: &Path) -> Result<BTreeMap<ContentDigest, R>, V2Error> {
    let sub = dir.join(R::DIR);
    let read_dir = match fs::read_dir(&sub) {
        Ok(read_dir) => read_dir,
        Err(err) if err.kind() == ErrorKind::NotFound => return Ok(BTreeMap::new()),
        Err(err) => return Err(err.into()),
    };
    let mut out = BTreeMap::new();
    for dirent in read_dir {
        let path = dirent?.path();
        let Some(name) = path.file_name().and_then(|name| name.to_str()) else {
            return Err(V2Error::Integrity(format!(
                "non-UTF-8 CRDT file name in {}",
                sub.display()
            )));
        };
        if name.starts_with('.') {
            if name.strip_suffix(".toml").is_some() {
                return Err(V2Error::Integrity(format!(
                    "hidden CRDT record {}",
                    path.display()
                )));
            }
            continue;
        }
        let Some(stem) = name.strip_suffix(".toml") else {
            return Err(V2Error::Integrity(format!(
                "unexpected CRDT file {}",
                path.display()
            )));
        };
        let expected = ContentDigest::from_bytes(parse_hex32(stem)?);
        let text = String::from_utf8(read_bounded(&path)?)
            .map_err(|err| V2Error::Integrity(format!("{}: {err}", path.display())))?;
        let wire: R::Wire = toml::from_str(&text)
            .map_err(|err| V2Error::Integrity(format!("{}: {err}", path.display())))?;
        let record = R::from_wire(wire)?;
        record.validate()?;
        if record.digest() != expected {
            return Err(V2Error::Integrity(format!(
                "{} content digest {} does not match its file name",
                path.display(),
                record.digest()
            )));
        }
        out.insert(expected, record);
    }
    Ok(out)
}

/// Writes `record` to `dir/signoffs/<blake3_hex>.toml` (deterministic TOML, atomic temp +
/// `fsync` + `rename`; idempotent).
///
/// # Errors
/// Returns [`V2Error::Invalid`] for a malformed or oversized record, [`V2Error::Integrity`] if
/// the file already exists with different contents, or any serialization or I/O error.
pub fn write_signoff_crdt_toml(dir: &Path, record: &SignOffRecord) -> Result<PathBuf, V2Error> {
    write_record(dir, record)
}

/// Writes `record` to `dir/revocations/<blake3_hex>.toml` (deterministic TOML, atomic temp +
/// `fsync` + `rename`; idempotent).
///
/// # Errors
/// Returns [`V2Error::Invalid`] for a malformed or oversized record, [`V2Error::Integrity`] if
/// the file already exists with different contents, or any serialization or I/O error.
pub fn write_revocation_crdt_toml(
    dir: &Path,
    record: &RevocationRecord,
) -> Result<PathBuf, V2Error> {
    write_record(dir, record)
}

/// Verified contents of a CRDT directory, each list in ascending digest order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CrdtSnapshot {
    /// Sign-off records in ascending digest order.
    pub signoffs: Vec<SignOffRecord>,
    /// Revocation records in ascending digest order.
    pub revocations: Vec<RevocationRecord>,
}

/// Counters reported by [`load_crdt_dir`], [`TransparencyLog::merge_crdt`],
/// [`TransparencyLog::merge_revocations_crdt`], and
/// [`TransparencyLog::merge_crdt_with_authenticated_signoffs`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CrdtMergeReport {
    /// Revocations appended.
    pub appended_revocations: u64,
    /// Sign-offs appended; always `0` except through
    /// [`TransparencyLog::merge_crdt_with_authenticated_signoffs`].
    pub appended_signoffs: u64,
    /// Records skipped because they were already logged.
    pub skipped_duplicates: u64,
    /// Sign-offs skipped because their certificate or verdict is revoked.
    pub skipped_revoked: u64,
}

/// Reads and verifies every record of a CRDT directory; a missing directory is empty.
///
/// # Errors
/// Returns [`V2Error::Integrity`] for an unexpected, hidden, or oversized file, malformed TOML,
/// a header mismatch, or a record whose digest does not match its file name.
pub fn read_crdt_dir(dir: &Path) -> Result<CrdtSnapshot, V2Error> {
    Ok(CrdtSnapshot {
        signoffs: read_records::<SignOffRecord>(dir)?.into_values().collect(),
        revocations: read_records::<RevocationRecord>(dir)?
            .into_values()
            .collect(),
    })
}

/// Reads a CRDT directory and merges its revocations into `log` (single-writer CI).
///
/// Sign-off files are verified but never appended; see [`TransparencyLog::merge_crdt`].
///
/// # Errors
/// Returns any error of [`read_crdt_dir`] or [`TransparencyLog::merge_crdt`].
pub fn load_crdt_dir(dir: &Path, log: &TransparencyLog) -> Result<CrdtMergeReport, V2Error> {
    let snapshot = read_crdt_dir(dir)?;
    log.merge_crdt(&snapshot)
}

/// Orders not-yet-logged `revocations` so that a revocation naming a replacement precedes any
/// revocation of that replacement, with ties in digest order.
fn order_revocations(
    state: &LogState,
    revocations: &[RevocationRecord],
) -> Result<Vec<RevocationRecord>, V2Error> {
    let mut pending: BTreeMap<ContentDigest, &RevocationRecord> = revocations
        .iter()
        .map(|record| (record.digest(), record))
        .collect();
    let mut blocked_by: BTreeMap<ContentDigest, usize> = BTreeMap::new();
    let mut blocks: BTreeMap<ContentDigest, Vec<ContentDigest>> = BTreeMap::new();
    let mut by_scope: BTreeMap<RevocationScope, Vec<ContentDigest>> = BTreeMap::new();
    for (digest, record) in &pending {
        by_scope.entry(record.scope).or_default().push(*digest);
    }
    for (digest, record) in &pending {
        let Some(next) = &record.superseded_by else {
            continue;
        };
        for scope in state.scopes_of(next) {
            for later in by_scope.get(&scope).into_iter().flatten() {
                *blocked_by.entry(*later).or_default() += 1;
                blocks.entry(*digest).or_default().push(*later);
            }
        }
    }
    let mut ready: BTreeSet<ContentDigest> = pending
        .keys()
        .filter(|digest| !blocked_by.contains_key(*digest))
        .copied()
        .collect();
    let mut ordered = Vec::with_capacity(pending.len());
    while let Some(digest) = ready.pop_first() {
        ordered.extend(pending.remove(&digest).cloned());
        for later in blocks.remove(&digest).unwrap_or_default() {
            if let Some(count) = blocked_by.get_mut(&later) {
                *count -= 1;
                if *count == 0 {
                    ready.insert(later);
                }
            }
        }
    }
    if let Some(digest) = pending.keys().next() {
        return Err(V2Error::Invalid(format!(
            "revocation record {digest} is in or behind a cycle of revoked replacements"
        )));
    }
    Ok(ordered)
}

impl TransparencyLog {
    /// Atomically appends every not-yet-logged revocation of `snapshot` in digest order,
    /// except that a revocation naming a replacement precedes the revocation of that
    /// replacement. `snapshot.signoffs` is ignored. Merging the same snapshot twice appends
    /// nothing.
    ///
    /// # Errors
    /// Returns [`V2Error::Revoked`] for a new revocation whose replacement is already revoked in
    /// the log, [`V2Error::Invalid`] for a cycle of revoked replacements, or any I/O or
    /// integrity error; nothing is written on failure.
    pub fn merge_revocations_crdt(
        &self,
        snapshot: &CrdtSnapshot,
    ) -> Result<CrdtMergeReport, V2Error> {
        self.merge_records(&snapshot.revocations, &[])
    }

    /// Merges the CRDT `snapshot` into the log; identical to
    /// [`Self::merge_revocations_crdt`].
    ///
    /// Unsigned `signoffs/*.toml` records are never appended: the files are git-reviewed
    /// artifacts that anyone with write access to the directory can forge, whereas the log
    /// accepts only authenticated sign-offs (the live `kayo sign-off` append or
    /// [`Self::merge_crdt_with_authenticated_signoffs`]) and revocations.
    ///
    /// # Errors
    /// Returns any error of [`Self::merge_revocations_crdt`].
    pub fn merge_crdt(&self, snapshot: &CrdtSnapshot) -> Result<CrdtMergeReport, V2Error> {
        self.merge_revocations_crdt(snapshot)
    }

    /// Atomically appends every not-yet-logged revocation of `snapshot` (ordered as in
    /// [`Self::merge_revocations_crdt`]), then every sign-off in digest order, skipping
    /// sign-offs for revoked certificates or verdicts.
    ///
    /// `authenticate` must verify each sign-off against a registered signer key (or an
    /// equivalent out-of-band proof); it runs on every sign-off before the log is locked, and
    /// the first error aborts the merge.
    /// The caller owns the trust decision: an authenticator that accepts unconditionally
    /// reintroduces the laundering of unsigned files that [`Self::merge_crdt`] prevents.
    ///
    /// # Errors
    /// Returns the first error of `authenticate`, or any error of
    /// [`Self::merge_revocations_crdt`]; nothing is written on failure.
    pub fn merge_crdt_with_authenticated_signoffs(
        &self,
        snapshot: &CrdtSnapshot,
        mut authenticate: impl FnMut(&SignOffRecord) -> Result<(), V2Error>,
    ) -> Result<CrdtMergeReport, V2Error> {
        for record in &snapshot.signoffs {
            authenticate(record)?;
        }
        self.merge_records(&snapshot.revocations, &snapshot.signoffs)
    }

    fn merge_records(
        &self,
        revocations: &[RevocationRecord],
        signoffs: &[SignOffRecord],
    ) -> Result<CrdtMergeReport, V2Error> {
        let (_, report) = self.transact(|state| {
            let mut sim = state.clone();
            let mut report = CrdtMergeReport::default();
            let mut events = Vec::new();
            let (logged, new): (Vec<_>, Vec<_>) = revocations
                .iter()
                .cloned()
                .partition(|record| state.has_record(&record.digest()));
            report.skipped_duplicates += logged.len() as u64;
            let candidates = order_revocations(state, &new)?
                .into_iter()
                .map(LogEvent::Revocation)
                .chain(signoffs.iter().cloned().map(LogEvent::SignOff));
            for event in candidates {
                match sim.check(&event) {
                    Ok(()) => {
                        match &event {
                            LogEvent::Revocation(_) => report.appended_revocations += 1,
                            _ => report.appended_signoffs += 1,
                        }
                        sim.push(event.clone())?;
                        events.push(event);
                    }
                    Err(V2Error::Duplicate(_)) => report.skipped_duplicates += 1,
                    Err(V2Error::Revoked(_)) if matches!(event, LogEvent::SignOff(_)) => {
                        report.skipped_revoked += 1;
                    }
                    Err(err) => return Err(err),
                }
            }
            Ok((events, report))
        })?;
        Ok(report)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::v2::records::tests::d;

    fn signoff(cert: u8, signer: &str) -> SignOffRecord {
        SignOffRecord {
            cert_digest: d(cert),
            verdict_digest: d(cert | 0x80),
            signer: signer.to_owned(),
            comment: "reviewed \"carefully\"\nline two".to_owned(),
        }
    }

    fn revocation(cert: u8) -> RevocationRecord {
        RevocationRecord {
            scope: RevocationScope::Cert(d(cert)),
            revoker: "sec".to_owned(),
            reason: "premise unsound".to_owned(),
            superseded_by: Some(d(0xaa)),
        }
    }

    /// Merges revocations and sign-offs, standing in for a verified signing path.
    fn merge_trusting_signoffs(
        dir: &Path,
        log: &TransparencyLog,
    ) -> Result<CrdtMergeReport, V2Error> {
        log.merge_crdt_with_authenticated_signoffs(&read_crdt_dir(dir)?, |_| Ok(()))
    }

    #[test]
    fn crdt_files_roundtrip_deterministically() {
        let dir = tempfile::tempdir().expect("tempdir");
        let s1 = signoff(1, "alice");
        let r1 = revocation(2);
        let p1 = write_signoff_crdt_toml(dir.path(), &s1).expect("write signoff");
        let p2 = write_revocation_crdt_toml(dir.path(), &r1).expect("write revocation");
        assert_eq!(
            p1,
            dir.path()
                .join("signoffs")
                .join(format!("{}.toml", s1.digest()))
        );
        assert_eq!(
            p2,
            dir.path()
                .join("revocations")
                .join(format!("{}.toml", r1.digest()))
        );
        let first = fs::read(&p1).expect("read");
        write_signoff_crdt_toml(dir.path(), &s1).expect("idempotent");
        assert_eq!(fs::read(&p1).expect("read"), first);
        let text = String::from_utf8(first).expect("utf8");
        assert!(text.starts_with("schema = \"kayo-v2-signoff\"\nfmt_ver = 4\n"));
        assert!(text.contains(&format!("cert_digest = \"blake3:{}\"", d(1))));

        let no_supersede = RevocationRecord {
            superseded_by: None,
            ..revocation(3)
        };
        write_revocation_crdt_toml(dir.path(), &no_supersede).expect("write");

        let snapshot = read_crdt_dir(dir.path()).expect("read");
        assert_eq!(snapshot.signoffs, vec![s1]);
        let mut expected = vec![r1, no_supersede];
        expected.sort_by_key(RevocationRecord::digest);
        assert_eq!(snapshot.revocations, expected);
        assert_eq!(
            read_crdt_dir(&dir.path().join("missing")).expect("empty"),
            CrdtSnapshot::default()
        );
    }

    #[test]
    fn tampered_or_misnamed_crdt_files_fail_closed() {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = write_signoff_crdt_toml(dir.path(), &signoff(1, "alice")).expect("write");
        let good = fs::read_to_string(&path).expect("read");
        fs::write(&path, good.replace("alice", "mallory")).expect("tamper");
        assert!(matches!(
            read_crdt_dir(dir.path()),
            Err(V2Error::Integrity(_))
        ));
        fs::write(&path, format!("{good}extra = 1\n")).expect("unknown field");
        assert!(matches!(
            read_crdt_dir(dir.path()),
            Err(V2Error::Integrity(_))
        ));
        fs::write(&path, good.replace("kayo-v2-signoff", "kayo-v2-revocation"))
            .expect("wrong schema");
        assert!(read_crdt_dir(dir.path()).is_err());
        fs::write(&path, &good).expect("restore");
        fs::write(path.with_file_name("notes.txt"), "x").expect("stray");
        assert!(matches!(
            read_crdt_dir(dir.path()),
            Err(V2Error::Integrity(_))
        ));
        fs::remove_file(path.with_file_name("notes.txt")).expect("cleanup");
        fs::write(path.with_file_name(".scratch.tmp"), "x").expect("dotfile");
        assert_eq!(read_crdt_dir(dir.path()).expect("ok").signoffs.len(), 1);
    }

    #[test]
    fn merge_is_deterministic_idempotent_and_revocation_wins() {
        let crdt_a = tempfile::tempdir().expect("tempdir");
        let crdt_b = tempfile::tempdir().expect("tempdir");
        let records_s = [signoff(1, "alice"), signoff(1, "bob"), signoff(2, "carol")];
        let records_r = [revocation(2), revocation(4)];
        for record in &records_s {
            write_signoff_crdt_toml(crdt_a.path(), record).expect("write");
        }
        for record in &records_r {
            write_revocation_crdt_toml(crdt_a.path(), record).expect("write");
        }
        for record in records_s.iter().rev() {
            write_signoff_crdt_toml(crdt_b.path(), record).expect("write");
        }
        for record in records_r.iter().rev() {
            write_revocation_crdt_toml(crdt_b.path(), record).expect("write");
        }

        let logs = tempfile::tempdir().expect("tempdir");
        let log_a = TransparencyLog::open(logs.path().join("a.ndjson")).expect("log a");
        let log_b = TransparencyLog::open(logs.path().join("b.ndjson")).expect("log b");
        let report_a = merge_trusting_signoffs(crdt_a.path(), &log_a).expect("merge a");
        let report_b = merge_trusting_signoffs(crdt_b.path(), &log_b).expect("merge b");
        assert_eq!(report_a, report_b);
        assert_eq!(report_a.appended_revocations, 2);
        assert_eq!(report_a.appended_signoffs, 2);
        assert_eq!(report_a.skipped_revoked, 1);
        assert_eq!(
            fs::read(log_a.path()).expect("a"),
            fs::read(log_b.path()).expect("b")
        );
        assert_eq!(
            log_a.checkpoint_sha256().expect("a"),
            log_b.checkpoint_sha256().expect("b")
        );
        assert!(log_a.is_revoked(&d(2)));
        assert!(log_a.is_revoked(&d(4)));
        assert!(!log_a.is_revoked(&d(1)));

        let again = merge_trusting_signoffs(crdt_a.path(), &log_a).expect("merge again");
        assert_eq!(again.appended_revocations + again.appended_signoffs, 0);
        assert_eq!(again.skipped_duplicates, 4);
        assert_eq!(again.skipped_revoked, 1);
        assert_eq!(log_a.len().expect("len"), 4);
    }

    /// R2 P1-4: a forged, unsigned `signoffs/*.toml` must never reach the transparency log
    /// through the default merge, while revocations from the same directory still do.
    #[test]
    fn unsigned_crdt_signoffs_are_never_laundered_into_the_log() {
        let dir = tempfile::tempdir().expect("tempdir");
        let forged = signoff(1, "ci@kayo");
        write_signoff_crdt_toml(dir.path(), &forged).expect("write forged");
        let revoked = RevocationRecord {
            superseded_by: None,
            ..revocation(2)
        };
        write_revocation_crdt_toml(dir.path(), &revoked).expect("write revocation");
        let logs = tempfile::tempdir().expect("tempdir");
        let log = TransparencyLog::open(logs.path().join("log.ndjson")).expect("log");

        let report = load_crdt_dir(dir.path(), &log).expect("merge");
        assert_eq!(report.appended_revocations, 1);
        assert_eq!(report.appended_signoffs, 0);
        let snapshot = read_crdt_dir(dir.path()).expect("read");
        for merged in [
            log.merge_crdt(&snapshot).expect("merge_crdt"),
            log.merge_revocations_crdt(&snapshot).expect("revocations"),
        ] {
            assert_eq!(merged.appended_revocations + merged.appended_signoffs, 0);
            assert_eq!(merged.skipped_duplicates, 1);
        }
        assert!(log.is_revoked(&d(2)));
        let has_signoff = |log: &TransparencyLog| {
            log.entries()
                .expect("entries")
                .iter()
                .any(|entry| matches!(entry.event, LogEvent::SignOff(_)))
        };
        assert!(!has_signoff(&log));
        assert_eq!(log.len().expect("len"), 1);

        let rejected = log.merge_crdt_with_authenticated_signoffs(&snapshot, |record| {
            Err(V2Error::Invalid(format!(
                "no signature from `{}`",
                record.signer
            )))
        });
        assert!(matches!(rejected, Err(V2Error::Invalid(_))));
        assert!(!has_signoff(&log));
        assert_eq!(log.len().expect("len"), 1);

        let accepted = log
            .merge_crdt_with_authenticated_signoffs(&snapshot, |_| Ok(()))
            .expect("authenticated merge");
        assert_eq!(accepted.appended_signoffs, 1);
        assert!(has_signoff(&log));
    }

    #[test]
    fn conflicting_oversized_and_hidden_files_fail_closed() {
        let dir = tempfile::tempdir().expect("tempdir");
        let record = signoff(1, "alice");
        let path = write_signoff_crdt_toml(dir.path(), &record).expect("write");
        let good = fs::read(&path).expect("read");
        fs::write(&path, "tampered").expect("tamper");
        assert!(matches!(
            write_signoff_crdt_toml(dir.path(), &record),
            Err(V2Error::Integrity(_))
        ));
        assert_eq!(fs::read(&path).expect("read"), b"tampered");

        let mut padded = good.clone();
        padded.resize(usize::try_from(MAX_CRDT_FILE_BYTES).expect("size") + 1, b'\n');
        fs::write(&path, &padded).expect("oversize");
        assert!(matches!(
            read_crdt_dir(dir.path()),
            Err(V2Error::Integrity(message)) if message.contains("exceeds")
        ));
        let huge = SignOffRecord {
            comment: "x".repeat(padded.len()),
            ..record
        };
        assert!(matches!(
            write_signoff_crdt_toml(dir.path(), &huge),
            Err(V2Error::Invalid(_))
        ));
        fs::write(&path, &good).expect("restore");

        let revoked = write_revocation_crdt_toml(dir.path(), &revocation(2)).expect("write");
        let name = revoked.file_name().and_then(|n| n.to_str()).expect("name");
        fs::rename(&revoked, revoked.with_file_name(format!(".{name}"))).expect("hide");
        assert!(matches!(
            read_crdt_dir(dir.path()),
            Err(V2Error::Integrity(_))
        ));
    }

    #[test]
    fn verdict_revocation_roundtrips_and_drops_variant_signoffs() {
        let dir = tempfile::tempdir().expect("tempdir");
        let verdict = RevocationRecord {
            scope: RevocationScope::Verdict(d(0x81)),
            superseded_by: None,
            ..revocation(1)
        };
        write_revocation_crdt_toml(dir.path(), &verdict).expect("write");
        for cert in [1, 2] {
            let mut variant = signoff(cert, "alice");
            variant.verdict_digest = d(0x81);
            write_signoff_crdt_toml(dir.path(), &variant).expect("write");
        }
        assert_eq!(
            read_crdt_dir(dir.path()).expect("read").revocations,
            vec![verdict]
        );
        let log = TransparencyLog::open(dir.path().join("log.ndjson")).expect("log");
        let report = merge_trusting_signoffs(dir.path(), &log).expect("merge");
        assert_eq!(report.appended_revocations, 1);
        assert_eq!(report.skipped_revoked, 2);
        assert_eq!(report.appended_signoffs, 0);
    }

    #[test]
    fn merge_orders_replacement_chains_and_rejects_revoked_replacements() {
        let logs = tempfile::tempdir().expect("tempdir");
        let replaced_by = |cert: u8, next: u8| RevocationRecord {
            superseded_by: Some(d(next)),
            ..revocation(cert)
        };
        let chain: Vec<RevocationRecord> = (1..12).map(|c| replaced_by(c, c + 1)).collect();
        let merge = |name: &str, revocations: Vec<RevocationRecord>| {
            let log = TransparencyLog::open(logs.path().join(name)).expect("log");
            let result = log.merge_crdt(&CrdtSnapshot {
                signoffs: Vec::new(),
                revocations,
            });
            (log, result)
        };
        let (log, report) = merge("a", chain.clone());
        assert_eq!(report.expect("chain").appended_revocations, 11);
        let (reversed, _) = merge("b", chain.iter().rev().cloned().collect());
        assert_eq!(
            log.checkpoint().expect("a"),
            reversed.checkpoint().expect("b")
        );

        let (cycle, result) = merge("c", vec![replaced_by(1, 2), replaced_by(2, 1)]);
        assert!(matches!(result, Err(V2Error::Invalid(_))));
        assert!(cycle.is_empty().expect("nothing written"));

        assert!(matches!(
            log.merge_crdt(&CrdtSnapshot {
                signoffs: Vec::new(),
                revocations: vec![replaced_by(0x20, 1)],
            }),
            Err(V2Error::Revoked(digest)) if digest == d(1)
        ));
    }
}
