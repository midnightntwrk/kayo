//! Git/jj-friendly 2-phase CRDT set of sign-offs and revocations stored as immutable,
//! digest-named TOML files (`signoffs/<blake3_hex>.toml`, `revocations/<blake3_hex>.toml`),
//! merged into the [`TransparencyLog`] by a single CI writer in deterministic digest order.

use std::collections::BTreeMap;
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};

use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};

use crate::ContentDigest;

use super::V2Error;
use super::hash::{V2_FMT_VER, b3, parse_hex32};
use super::log::TransparencyLog;
use super::records::{LogEvent, RevocationRecord, SignOffRecord};

/// Directory (under the CRDT root) holding sign-off records.
pub const SIGNOFFS_DIR: &str = "signoffs";

/// Directory (under the CRDT root) holding revocation records.
pub const REVOCATIONS_DIR: &str = "revocations";

const SIGNOFF_SCHEMA: &str = "kayo-v2-signoff";
const REVOCATION_SCHEMA: &str = "kayo-v2-revocation";

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct SignOffToml {
    schema: String,
    fmt_ver: u16,
    #[serde(with = "b3")]
    cert_digest: ContentDigest,
    signer: String,
    comment: String,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct RevocationToml {
    schema: String,
    fmt_ver: u16,
    #[serde(with = "b3")]
    cert_digest: ContentDigest,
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
            signer: self.signer.clone(),
            comment: self.comment.clone(),
        }
    }

    fn from_wire(wire: SignOffToml) -> Result<Self, V2Error> {
        check_header(&wire.schema, wire.fmt_ver, SIGNOFF_SCHEMA)?;
        Ok(Self {
            cert_digest: wire.cert_digest,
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
            cert_digest: self.cert_digest,
            revoker: self.revoker.clone(),
            reason: self.reason.clone(),
            superseded_by: self.superseded_by,
        }
    }

    fn from_wire(wire: RevocationToml) -> Result<Self, V2Error> {
        check_header(&wire.schema, wire.fmt_ver, REVOCATION_SCHEMA)?;
        Ok(Self {
            cert_digest: wire.cert_digest,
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

fn write_record<R: CrdtRecord>(dir: &Path, record: &R) -> Result<PathBuf, V2Error> {
    record.validate()?;
    let text = toml::to_string(&record.to_wire())
        .map_err(|err| V2Error::Serialization(format!("{} TOML encode: {err}", R::SCHEMA)))?;
    let path = dir.join(R::DIR).join(format!("{}.toml", record.digest()));
    match fs::read(&path) {
        Ok(existing) if existing == text.as_bytes() => return Ok(path),
        Ok(_) => {}
        Err(err) if err.kind() == ErrorKind::NotFound => {}
        Err(err) => return Err(err.into()),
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
            continue;
        }
        let Some(stem) = name.strip_suffix(".toml") else {
            return Err(V2Error::Integrity(format!(
                "unexpected CRDT file {}",
                path.display()
            )));
        };
        let expected = ContentDigest::from_bytes(parse_hex32(stem)?);
        let text = fs::read_to_string(&path)?;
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
/// Returns [`V2Error::Invalid`] for a malformed record, or any serialization or I/O error.
pub fn write_signoff_crdt_toml(dir: &Path, record: &SignOffRecord) -> Result<PathBuf, V2Error> {
    write_record(dir, record)
}

/// Writes `record` to `dir/revocations/<blake3_hex>.toml` (deterministic TOML, atomic temp +
/// `fsync` + `rename`; idempotent).
///
/// # Errors
/// Returns [`V2Error::Invalid`] for a malformed record, or any serialization or I/O error.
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

/// Counters reported by [`load_crdt_dir`] and [`TransparencyLog::merge_crdt`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CrdtMergeReport {
    /// Revocations appended.
    pub appended_revocations: u64,
    /// Sign-offs appended.
    pub appended_signoffs: u64,
    /// Records skipped because they were already logged.
    pub skipped_duplicates: u64,
    /// Sign-offs skipped because their certificate is revoked.
    pub skipped_revoked: u64,
}

/// Reads and verifies every record of a CRDT directory; a missing directory is empty.
///
/// # Errors
/// Returns [`V2Error::Integrity`] for an unexpected file, malformed TOML, a header mismatch,
/// or a record whose digest does not match its file name.
pub fn read_crdt_dir(dir: &Path) -> Result<CrdtSnapshot, V2Error> {
    Ok(CrdtSnapshot {
        signoffs: read_records::<SignOffRecord>(dir)?.into_values().collect(),
        revocations: read_records::<RevocationRecord>(dir)?
            .into_values()
            .collect(),
    })
}

/// Reads a CRDT directory and merges it into `log` (single-writer CI).
///
/// # Errors
/// Returns any error of [`read_crdt_dir`] or [`TransparencyLog::merge_crdt`].
pub fn load_crdt_dir(dir: &Path, log: &TransparencyLog) -> Result<CrdtMergeReport, V2Error> {
    let snapshot = read_crdt_dir(dir)?;
    log.merge_crdt(&snapshot)
}

impl TransparencyLog {
    /// Atomically appends every not-yet-logged record of `snapshot`: revocations first (in
    /// digest order), then sign-offs (in digest order), skipping sign-offs for revoked
    /// certificates. Merging the same snapshot twice appends nothing.
    ///
    /// # Errors
    /// Returns any I/O or integrity error; nothing is written on failure.
    pub fn merge_crdt(&self, snapshot: &CrdtSnapshot) -> Result<CrdtMergeReport, V2Error> {
        let (_, report) = self.transact(|state| {
            let mut sim = state.clone();
            let mut report = CrdtMergeReport::default();
            let mut events = Vec::new();
            let candidates = snapshot
                .revocations
                .iter()
                .cloned()
                .map(LogEvent::Revocation)
                .chain(snapshot.signoffs.iter().cloned().map(LogEvent::SignOff));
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
                    Err(V2Error::Revoked(_)) => report.skipped_revoked += 1,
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
            signer: signer.to_owned(),
            comment: "reviewed \"carefully\"\nline two".to_owned(),
        }
    }

    fn revocation(cert: u8) -> RevocationRecord {
        RevocationRecord {
            cert_digest: d(cert),
            revoker: "sec".to_owned(),
            reason: "premise unsound".to_owned(),
            superseded_by: Some(d(0xaa)),
        }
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
        assert!(text.starts_with("schema = \"kayo-v2-signoff\"\nfmt_ver = 1\n"));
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
        let report_a = load_crdt_dir(crdt_a.path(), &log_a).expect("merge a");
        let report_b = load_crdt_dir(crdt_b.path(), &log_b).expect("merge b");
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

        let again = load_crdt_dir(crdt_a.path(), &log_a).expect("merge again");
        assert_eq!(again.appended_revocations + again.appended_signoffs, 0);
        assert_eq!(again.skipped_duplicates, 4);
        assert_eq!(again.skipped_revoked, 1);
        assert_eq!(log_a.len().expect("len"), 4);
    }
}
