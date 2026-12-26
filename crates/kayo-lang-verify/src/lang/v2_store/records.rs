//! [`ObligationKey`], [`ToolchainDigest`], [`EdgeCert`], [`JudgeKey`], sign-off / revocation
//! records, and [`LogEvent`]s of the append-only transparency log.

use kayo_cas_core::v2::{ImportPin, V2_FMT_VER, V2Error, b3, v2_context};
use kayo_cas_core::{ArtifactKind, ContentDigest, update_len_prefixed};
use serde::{Deserialize, Serialize};

const LOG_ENTRY_CONTEXT: &str = "kayo/v2/LogEntry/2";
const VERDICT_CONTEXT: &str = "kayo/v2/Verdict/3";

fn kind_hasher(kind: ArtifactKind) -> blake3::Hasher {
    blake3::Hasher::new_derive_key(&v2_context(kind, V2_FMT_VER))
}

fn finish(hasher: &blake3::Hasher) -> ContentDigest {
    ContentDigest::from_bytes(*hasher.finalize().as_bytes())
}

fn feed_str(hasher: &mut blake3::Hasher, text: &str) {
    update_len_prefixed(hasher, text.as_bytes());
}

fn feed_len(hasher: &mut blake3::Hasher, len: usize) {
    hasher.update(&u64::try_from(len).unwrap_or(u64::MAX).to_le_bytes());
}

fn feed_opt_digest(hasher: &mut blake3::Hasher, digest: Option<&ContentDigest>) {
    match digest {
        Some(digest) => {
            hasher.update(&[1]);
            hasher.update(digest.as_bytes());
        }
        None => {
            hasher.update(&[0]);
        }
    }
}

fn feed_sorted_strings(hasher: &mut blake3::Hasher, items: &[String]) {
    let mut sorted: Vec<&str> = items.iter().map(String::as_str).collect();
    sorted.sort_unstable();
    sorted.dedup();
    feed_len(hasher, sorted.len());
    for item in sorted {
        feed_str(hasher, item);
    }
}

fn canonical_pins(pins: &[ImportPin]) -> Vec<ImportPin> {
    let mut sorted: Vec<ImportPin> = pins.iter().map(ImportPin::canonicalized).collect();
    sorted.sort_unstable();
    sorted.dedup();
    sorted
}

fn feed_pins(hasher: &mut blake3::Hasher, pins: &[ImportPin]) {
    let sorted = canonical_pins(pins);
    feed_len(hasher, sorted.len());
    for pin in sorted {
        hasher.update(pin.digest().as_bytes());
    }
}

fn require_nonempty(label: &str, text: &str) -> Result<(), V2Error> {
    if text.is_empty() {
        return Err(V2Error::Invalid(format!("{label} must be non-empty")));
    }
    if text.chars().any(char::is_control) {
        return Err(V2Error::Invalid(format!(
            "{label} `{}` contains control characters",
            text.escape_debug()
        )));
    }
    Ok(())
}

fn validate_pins(pins: &[ImportPin]) -> Result<(), V2Error> {
    let sorted = canonical_pins(pins);
    for pin in &sorted {
        pin.validate()?;
    }
    for pair in sorted.windows(2) {
        if pair[0].pkg_id == pair[1].pkg_id && pair[0].decl_path == pair[1].decl_path {
            return Err(V2Error::Invalid(format!(
                "conflicting import pins for `{}::{}`",
                pair[0].pkg_id, pair[0].decl_path
            )));
        }
    }
    Ok(())
}

/// Identity of the obligation a certificate discharges.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ObligationKey {
    /// The generic (uninstantiated) obligation.
    Generic,
    /// One monomorphized instance, keyed by its instance digest.
    PerInstance(#[serde(with = "b3")] ContentDigest),
}

impl ObligationKey {
    fn feed(self, hasher: &mut blake3::Hasher) {
        match self {
            Self::Generic => {
                hasher.update(&[0]);
            }
            Self::PerInstance(inst) => {
                hasher.update(&[1]);
                hasher.update(inst.as_bytes());
            }
        }
    }
}

/// Identity digest of the Lean toolchain and checker binaries that judged a certificate.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(transparent)]
pub struct ToolchainDigest(#[serde(with = "b3")] ContentDigest);

impl ToolchainDigest {
    /// Tags a digest computed over the `lean-toolchain` pin and every checker binary.
    #[must_use]
    pub const fn from_lean_toolchain(digest: ContentDigest) -> Self {
        Self(digest)
    }

    /// Returns the untagged digest.
    #[must_use]
    pub const fn content_digest(self) -> ContentDigest {
        self.0
    }

    /// Returns the raw 32-byte digest.
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        self.0.as_bytes()
    }
}

/// Dependency-edge certificate recording the frozen 6-tuple plus per-declaration pins,
/// obligation, kernels, and premises.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EdgeCert {
    /// Frozen statement digest.
    #[serde(with = "b3")]
    pub stmt_digest: ContentDigest,
    /// `subject_bound(Impl)` digest.
    #[serde(with = "b3")]
    pub subject_bound_impl: ContentDigest,
    /// `subject_bound(Spec)` digest.
    #[serde(with = "b3")]
    pub subject_bound_spec: ContentDigest,
    /// Package-root-normalized claim digest.
    #[serde(with = "b3")]
    pub claim_digest: ContentDigest,
    /// Lean toolchain identity.
    pub toolchain_id: ToolchainDigest,
    /// Comparator configuration digest.
    #[serde(with = "b3")]
    pub comparator_cfg_digest: ContentDigest,
    /// Dependency manifest digest (recorded in the 6-tuple, never part of the [`JudgeKey`]).
    #[serde(with = "b3")]
    pub dep_manifest_digest: ContentDigest,
    /// Obligation discharged by this certificate.
    pub obligation: ObligationKey,
    /// Per-declaration import pins the verdict depends on.
    pub import_pins: Vec<ImportPin>,
    /// Kernel identifiers that accepted the proof.
    pub kernels_passed: Vec<String>,
    /// Premise names the verdict is conditional on.
    pub premises: Vec<String>,
}

impl EdgeCert {
    /// Returns a copy with pins, kernels, and premises sorted and exact duplicates removed.
    #[must_use]
    pub fn canonicalized(&self) -> Self {
        let mut out = self.clone();
        out.import_pins = canonical_pins(&self.import_pins);
        out.kernels_passed.sort_unstable();
        out.kernels_passed.dedup();
        out.premises.sort_unstable();
        out.premises.dedup();
        out
    }

    /// Checks structural well-formedness of pins, kernels, and premises.
    ///
    /// # Errors
    /// Returns [`V2Error::Invalid`] on an invalid or conflicting pin, or an invalid kernel or
    /// premise name.
    pub fn validate(&self) -> Result<(), V2Error> {
        validate_pins(&self.import_pins)?;
        for kernel in &self.kernels_passed {
            require_nonempty("kernel id", kernel)?;
        }
        for premise in &self.premises {
            require_nonempty("premise name", premise)?;
        }
        Ok(())
    }

    /// Computes the order-insensitive `kayo/v2/EdgeCert/<fmt_ver>` certificate identity digest.
    #[must_use]
    pub fn digest(&self) -> ContentDigest {
        let mut hasher = kind_hasher(ArtifactKind::EdgeCert);
        for digest in [
            &self.stmt_digest,
            &self.subject_bound_impl,
            &self.subject_bound_spec,
            &self.claim_digest,
            &self.toolchain_id.0,
            &self.comparator_cfg_digest,
            &self.dep_manifest_digest,
        ] {
            hasher.update(digest.as_bytes());
        }
        self.obligation.feed(&mut hasher);
        feed_pins(&mut hasher, &self.import_pins);
        feed_sorted_strings(&mut hasher, &self.kernels_passed);
        feed_sorted_strings(&mut hasher, &self.premises);
        finish(&hasher)
    }

    /// Computes the verdict identity of this certificate ([`JudgeKey::verdict_digest`]).
    #[must_use]
    pub fn verdict_digest(&self) -> ContentDigest {
        self.judge_key().verdict_digest()
    }

    /// Derives the [`JudgeKey`] under which this certificate is keyed.
    #[must_use]
    pub fn judge_key(&self) -> JudgeKey {
        JudgeKey {
            stmt_digest: self.stmt_digest,
            subject_bound_impl: self.subject_bound_impl,
            subject_bound_spec: self.subject_bound_spec,
            claim_digest: self.claim_digest,
            obligation: self.obligation,
            toolchain_id: self.toolchain_id,
            comparator_cfg_digest: self.comparator_cfg_digest,
            import_pins: self.canonicalized().import_pins,
        }
    }
}

/// Judge memoization key (excludes `dep_manifest_digest` and `kayo.lock`).
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct JudgeKey {
    /// Frozen statement digest.
    #[serde(with = "b3")]
    pub stmt_digest: ContentDigest,
    /// `subject_bound(Impl)` digest.
    #[serde(with = "b3")]
    pub subject_bound_impl: ContentDigest,
    /// `subject_bound(Spec)` digest.
    #[serde(with = "b3")]
    pub subject_bound_spec: ContentDigest,
    /// Package-root-normalized claim digest.
    #[serde(with = "b3")]
    pub claim_digest: ContentDigest,
    /// Obligation being judged.
    pub obligation: ObligationKey,
    /// Lean toolchain identity.
    pub toolchain_id: ToolchainDigest,
    /// Comparator configuration digest.
    #[serde(with = "b3")]
    pub comparator_cfg_digest: ContentDigest,
    /// Per-declaration import pins.
    pub import_pins: Vec<ImportPin>,
}

impl JudgeKey {
    /// Computes the order-insensitive identity of the judged semantic claim.
    #[must_use]
    pub fn verdict_digest(&self) -> ContentDigest {
        let mut hasher = blake3::Hasher::new_derive_key(VERDICT_CONTEXT);
        hasher.update(self.claim_digest.as_bytes());
        self.obligation.feed(&mut hasher);
        feed_pins(&mut hasher, &self.import_pins);
        finish(&hasher)
    }

    /// Computes the order-insensitive `kayo/v2/JudgeKey/<fmt_ver>` digest.
    #[must_use]
    pub fn digest(&self) -> ContentDigest {
        let mut hasher = kind_hasher(ArtifactKind::JudgeKey);
        hasher.update(self.stmt_digest.as_bytes());
        hasher.update(self.subject_bound_impl.as_bytes());
        hasher.update(self.subject_bound_spec.as_bytes());
        hasher.update(self.claim_digest.as_bytes());
        self.obligation.feed(&mut hasher);
        hasher.update(self.toolchain_id.as_bytes());
        hasher.update(self.comparator_cfg_digest.as_bytes());
        feed_pins(&mut hasher, &self.import_pins);
        finish(&hasher)
    }

    /// Checks structural well-formedness of the pins.
    ///
    /// # Errors
    /// Returns [`V2Error::Invalid`] on an invalid or conflicting pin.
    pub fn validate(&self) -> Result<(), V2Error> {
        validate_pins(&self.import_pins)
    }
}

/// Human or CI sign-off on an [`EdgeCert`].
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SignOffRecord {
    /// Signed-off certificate identity ([`EdgeCert::digest`]).
    #[serde(with = "b3")]
    pub cert_digest: ContentDigest,
    /// Verdict identity of the certificate ([`EdgeCert::verdict_digest`]).
    #[serde(with = "b3")]
    pub verdict_digest: ContentDigest,
    /// Signer identity.
    pub signer: String,
    /// Free-form sign-off note.
    pub comment: String,
}

impl SignOffRecord {
    /// Creates a sign-off on `cert`.
    #[must_use]
    pub fn new(cert: &EdgeCert, signer: impl Into<String>, comment: impl Into<String>) -> Self {
        Self {
            cert_digest: cert.digest(),
            verdict_digest: cert.verdict_digest(),
            signer: signer.into(),
            comment: comment.into(),
        }
    }

    /// Checks structural well-formedness.
    ///
    /// # Errors
    /// Returns [`V2Error::Invalid`] if `signer` is empty or contains control characters.
    pub fn validate(&self) -> Result<(), V2Error> {
        require_nonempty("sign-off signer", &self.signer)
    }

    /// Computes the `kayo/v2/SignOffRecord/<fmt_ver>` digest.
    #[must_use]
    pub fn digest(&self) -> ContentDigest {
        let mut hasher = kind_hasher(ArtifactKind::SignOffRecord);
        hasher.update(self.cert_digest.as_bytes());
        hasher.update(self.verdict_digest.as_bytes());
        feed_str(&mut hasher, &self.signer);
        feed_str(&mut hasher, &self.comment);
        finish(&hasher)
    }
}

/// Set of certificates covered by a [`RevocationRecord`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RevocationScope {
    /// The one certificate with this identity ([`EdgeCert::digest`]).
    Cert(#[serde(with = "b3")] ContentDigest),
    /// Every certificate of this verdict ([`EdgeCert::verdict_digest`]).
    Verdict(#[serde(with = "b3")] ContentDigest),
}

impl RevocationScope {
    /// Returns the revoked certificate or verdict digest.
    #[must_use]
    pub const fn digest(&self) -> &ContentDigest {
        match self {
            Self::Cert(digest) | Self::Verdict(digest) => digest,
        }
    }

    /// Returns `true` when `cert` is in this scope.
    #[must_use]
    pub fn covers(&self, cert: &EdgeCert) -> bool {
        match self {
            Self::Cert(digest) => cert.digest() == *digest,
            Self::Verdict(digest) => cert.verdict_digest() == *digest,
        }
    }

    fn feed(self, hasher: &mut blake3::Hasher) {
        let tag = match self {
            Self::Cert(_) => 0,
            Self::Verdict(_) => 1,
        };
        hasher.update(&[tag]);
        hasher.update(self.digest().as_bytes());
    }
}

/// Permanent revocation of a certificate or of a whole verdict.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RevocationRecord {
    /// Revoked certificate or verdict.
    pub scope: RevocationScope,
    /// Revoker identity.
    pub revoker: String,
    /// Revocation reason.
    pub reason: String,
    /// Optional replacement certificate identity.
    #[serde(default, with = "b3::opt")]
    pub superseded_by: Option<ContentDigest>,
}

impl RevocationRecord {
    /// Creates the default revocation of `cert`: one record for its identity and one for its
    /// verdict.
    #[must_use]
    pub fn for_cert(
        cert: &EdgeCert,
        revoker: &str,
        reason: &str,
        superseded_by: Option<ContentDigest>,
    ) -> [Self; 2] {
        [
            RevocationScope::Cert(cert.digest()),
            RevocationScope::Verdict(cert.verdict_digest()),
        ]
        .map(|scope| Self {
            scope,
            revoker: revoker.to_owned(),
            reason: reason.to_owned(),
            superseded_by,
        })
    }

    /// Returns `true` when this record revokes `cert`.
    #[must_use]
    pub fn revokes(&self, cert: &EdgeCert) -> bool {
        self.scope.covers(cert)
    }

    /// Checks structural well-formedness.
    ///
    /// # Errors
    /// Returns [`V2Error::Invalid`] if `revoker` is empty or the record supersedes itself.
    pub fn validate(&self) -> Result<(), V2Error> {
        require_nonempty("revocation revoker", &self.revoker)?;
        if self.superseded_by.as_ref() == Some(self.scope.digest()) {
            return Err(V2Error::Invalid(format!(
                "revocation of {} cannot supersede itself",
                self.scope.digest()
            )));
        }
        Ok(())
    }

    /// Computes the `kayo/v2/RevocationRecord/<fmt_ver>` digest.
    #[must_use]
    pub fn digest(&self) -> ContentDigest {
        let mut hasher = kind_hasher(ArtifactKind::RevocationRecord);
        self.scope.feed(&mut hasher);
        feed_str(&mut hasher, &self.revoker);
        feed_str(&mut hasher, &self.reason);
        feed_opt_digest(&mut hasher, self.superseded_by.as_ref());
        finish(&hasher)
    }
}

/// Event recorded in the append-only transparency log.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "snake_case", deny_unknown_fields)]
pub enum LogEvent {
    /// A certificate was included in the log.
    Inclusion {
        /// Included certificate identity.
        #[serde(with = "b3")]
        cert_digest: ContentDigest,
        /// Verdict identity of the certificate ([`EdgeCert::verdict_digest`]).
        #[serde(with = "b3")]
        verdict_digest: ContentDigest,
    },
    /// A certificate was signed off.
    SignOff(SignOffRecord),
    /// A certificate or verdict was permanently revoked.
    Revocation(RevocationRecord),
    /// A certificate was superseded by a newer one without being revoked.
    Supersede {
        /// Superseded certificate identity.
        #[serde(with = "b3")]
        old: ContentDigest,
        /// Replacement certificate identity.
        #[serde(with = "b3")]
        new: ContentDigest,
    },
}

impl LogEvent {
    /// Creates the inclusion event of `cert`.
    #[must_use]
    pub fn inclusion(cert: &EdgeCert) -> Self {
        Self::Inclusion {
            cert_digest: cert.digest(),
            verdict_digest: cert.verdict_digest(),
        }
    }

    /// Checks structural well-formedness independent of log state.
    ///
    /// # Errors
    /// Returns [`V2Error::Invalid`] on an invalid record or a self-supersede.
    pub fn validate(&self) -> Result<(), V2Error> {
        match self {
            Self::Inclusion { .. } => Ok(()),
            Self::SignOff(record) => record.validate(),
            Self::Revocation(record) => record.validate(),
            Self::Supersede { old, new } => {
                if old == new {
                    Err(V2Error::Invalid(format!(
                        "certificate {old} cannot supersede itself"
                    )))
                } else {
                    Ok(())
                }
            }
        }
    }

    /// Returns the digest of the sign-off or revocation record carried by this event.
    #[must_use]
    pub fn record_digest(&self) -> Option<ContentDigest> {
        match self {
            Self::SignOff(record) => Some(record.digest()),
            Self::Revocation(record) => Some(record.digest()),
            Self::Inclusion { .. } | Self::Supersede { .. } => None,
        }
    }

    fn feed(&self, hasher: &mut blake3::Hasher) {
        match self {
            Self::Inclusion {
                cert_digest,
                verdict_digest,
            } => {
                hasher.update(&[1]);
                hasher.update(cert_digest.as_bytes());
                hasher.update(verdict_digest.as_bytes());
            }
            Self::SignOff(record) => {
                hasher.update(&[2]);
                hasher.update(record.digest().as_bytes());
            }
            Self::Revocation(record) => {
                hasher.update(&[3]);
                hasher.update(record.digest().as_bytes());
            }
            Self::Supersede { old, new } => {
                hasher.update(&[4]);
                hasher.update(old.as_bytes());
                hasher.update(new.as_bytes());
            }
        }
    }
}

/// Computes the `BLAKE3` hash-chain digest of log entry `seq` whose predecessor digest is
/// `prev_blake3` (all-zero for `seq == 0`).
#[must_use]
pub fn log_entry_digest(seq: u64, prev_blake3: &ContentDigest, event: &LogEvent) -> ContentDigest {
    let mut hasher = blake3::Hasher::new_derive_key(LOG_ENTRY_CONTEXT);
    hasher.update(&seq.to_le_bytes());
    hasher.update(prev_blake3.as_bytes());
    event.feed(&mut hasher);
    finish(&hasher)
}

#[cfg(test)]
pub(crate) mod tests {
    use kayo_cas_core::v2::EdgeSet;

    use super::*;

    pub(crate) fn d(byte: u8) -> ContentDigest {
        ContentDigest::from_bytes([byte; 32])
    }

    pub(crate) fn pin(decl: &str, edges: EdgeSet, sem: Option<u8>) -> ImportPin {
        ImportPin {
            pkg_id: "std".to_owned(),
            decl_path: decl.to_owned(),
            def_interface: d(decl.len().to_le_bytes()[0]),
            def_semantic: sem.map(d),
            edges,
        }
    }

    pub(crate) fn sample_cert(stmt: u8) -> EdgeCert {
        EdgeCert {
            stmt_digest: d(stmt),
            subject_bound_impl: d(2),
            subject_bound_spec: d(3),
            claim_digest: d(stmt ^ 0x80),
            toolchain_id: ToolchainDigest::from_lean_toolchain(d(4)),
            comparator_cfg_digest: d(5),
            dep_manifest_digest: d(6),
            obligation: ObligationKey::Generic,
            import_pins: vec![
                pin("std::list::map", EdgeSet::IFACE | EdgeSet::SEM, Some(9)),
                pin("std::abi::Gb", EdgeSet::IFACE, None),
            ],
            kernels_passed: vec!["lean4".to_owned(), "nanoda".to_owned()],
            premises: vec![],
        }
    }

    #[test]
    fn edge_cert_digest_is_order_insensitive_and_field_sensitive() {
        let cert = sample_cert(1);
        cert.validate().expect("valid");
        let mut shuffled = cert.clone();
        shuffled.import_pins.reverse();
        shuffled.kernels_passed.reverse();
        assert_eq!(cert.digest(), shuffled.digest());
        assert_eq!(cert.judge_key().digest(), shuffled.judge_key().digest());
        assert_eq!(cert.verdict_digest(), shuffled.verdict_digest());

        let mut other_manifest = cert.clone();
        other_manifest.dep_manifest_digest = d(99);
        assert_ne!(other_manifest.digest(), cert.digest());
        assert_eq!(other_manifest.judge_key().digest(), cert.judge_key().digest());
        assert_eq!(other_manifest.verdict_digest(), cert.verdict_digest());

        let mut other_tc = cert.clone();
        other_tc.toolchain_id = ToolchainDigest::from_lean_toolchain(d(88));
        assert_ne!(other_tc.judge_key().digest(), cert.judge_key().digest());
        assert_eq!(other_tc.verdict_digest(), cert.verdict_digest());
    }

    #[test]
    fn json_roundtrip_records() {
        let cert = sample_cert(1);
        let json = serde_json::to_string(&cert).expect("json");
        assert_eq!(serde_json::from_str::<EdgeCert>(&json).expect("decode"), cert);
        let event = LogEvent::SignOff(SignOffRecord::new(&cert, "alice", "ok"));
        let json = serde_json::to_string(&event).expect("json");
        assert_eq!(serde_json::from_str::<LogEvent>(&json).expect("decode"), event);
        let revocation = LogEvent::Revocation(RevocationRecord::for_cert(&cert, "sec", "bug", None)[0].clone());
        let json = serde_json::to_string(&revocation).expect("json");
        assert_eq!(serde_json::from_str::<LogEvent>(&json).expect("decode"), revocation);
    }
}
