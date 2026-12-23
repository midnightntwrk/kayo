//! Per-declaration [`ImportPin`], [`ObligationKey`], [`EdgeCert`], [`JudgeKey`], and the
//! sign-off / revocation records and [`LogEvent`]s of the append-only transparency log.
//!
//! Every digest is a `BLAKE3` derive-key digest under `kayo/v2/<kind>/<fmt_ver>` over a
//! hand-framed canonical byte stream that is independent of any serde format.

use serde::{Deserialize, Serialize};

use crate::{ArtifactKind, ContentDigest, update_len_prefixed};

use super::V2Error;
use super::edges::EdgeSet;
use super::hash::{V2_FMT_VER, b3, v2_context};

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

/// Per-declaration import pin: the exact interface (and, for semantic edges, body) digest of
/// one imported declaration together with the typed edges the importer uses.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ImportPin {
    /// Resolved package identity.
    pub pkg_id: String,
    /// Fully qualified declaration path inside the package.
    pub decl_path: String,
    /// Interface digest of the declaration.
    #[serde(with = "b3")]
    pub def_interface: ContentDigest,
    /// Semantic (body) digest, required when [`EdgeSet::SEM`] is present.
    #[serde(default, with = "b3::opt")]
    pub def_semantic: Option<ContentDigest>,
    /// Typed edges from the importer to this declaration.
    pub edges: EdgeSet,
}

impl ImportPin {
    /// Returns `true` when an edge depends on the body of the declaration: every edge except
    /// [`EdgeSet::IFACE`] and [`EdgeSet::HOOK_IFACE`].
    #[must_use]
    pub const fn binds_semantic(&self) -> bool {
        !EdgeSet::IFACE
            .union(EdgeSet::HOOK_IFACE)
            .contains(self.edges)
    }

    /// Returns a copy without `def_semantic` unless [`Self::binds_semantic`].
    #[must_use]
    pub fn canonicalized(&self) -> Self {
        let mut out = self.clone();
        if !out.binds_semantic() {
            out.def_semantic = None;
        }
        out
    }

    /// Checks structural well-formedness.
    ///
    /// # Errors
    /// Returns [`V2Error::Invalid`] for empty identifiers, an empty edge set, or a
    /// [`EdgeSet::SEM`] edge without a semantic digest.
    pub fn validate(&self) -> Result<(), V2Error> {
        require_nonempty("import pin pkg_id", &self.pkg_id)?;
        require_nonempty("import pin decl_path", &self.decl_path)?;
        if self.edges.is_empty() {
            return Err(V2Error::Invalid(format!(
                "import pin `{}::{}` has an empty edge set",
                self.pkg_id, self.decl_path
            )));
        }
        if self.edges.contains(EdgeSet::SEM) && self.def_semantic.is_none() {
            return Err(V2Error::Invalid(format!(
                "import pin `{}::{}` has a SEM edge but no def_semantic digest",
                self.pkg_id, self.decl_path
            )));
        }
        Ok(())
    }

    /// Computes the `kayo/v2/ImportPin/<fmt_ver>` digest.
    ///
    /// `def_semantic` is an input only when [`Self::binds_semantic`], so a body edit of a
    /// declaration used through its interface alone keeps the digest.
    #[must_use]
    pub fn digest(&self) -> ContentDigest {
        let mut hasher = kind_hasher(ArtifactKind::ImportPin);
        feed_str(&mut hasher, &self.pkg_id);
        feed_str(&mut hasher, &self.decl_path);
        hasher.update(self.def_interface.as_bytes());
        let semantic = self
            .def_semantic
            .as_ref()
            .filter(|_| self.binds_semantic());
        feed_opt_digest(&mut hasher, semantic);
        hasher.update(&self.edges.bits().to_le_bytes());
        finish(&hasher)
    }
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
///
/// It is distinct from [`crate::ToolchainId::digest`], which identifies the running Kayo
/// executable.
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

/// Dependency-edge certificate recording the frozen 6-tuple
/// `(stmt_digest, subject_bound(Impl), subject_bound(Spec), ToolchainId, comparator_cfg,
/// dep_manifest)` plus the per-declaration pins, obligation, kernels, and premises.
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
    /// Claim digest: the statement and both Subject-bound digests with the Lean package root
    /// normalized to a fixed placeholder, so it does not depend on the package name the claim
    /// was emitted under. It is the claim part of [`EdgeCert::verdict_digest`].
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
    /// Returns [`V2Error::Invalid`] on an invalid pin, two different pins for one declaration,
    /// or an empty / control-character kernel or premise name.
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

    /// Computes the verdict identity of this certificate ([`JudgeKey::verdict_digest`]): the
    /// semantic claim only, independent of the Lean package name, `toolchain_id`,
    /// `comparator_cfg_digest`, `dep_manifest_digest`, `kernels_passed`, and `premises`.
    #[must_use]
    pub fn verdict_digest(&self) -> ContentDigest {
        self.judge_key().verdict_digest()
    }

    /// Derives the [`JudgeKey`] under which this certificate is memoized.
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

/// Judge memoization key.
///
/// Keyed by the statement, both Subject-bound digests, obligation, per-declaration import pins,
/// toolchain, and comparator configuration. The statement digest ignores hidden Subject bodies,
/// so the Subject-bound digests are what invalidates a verdict when a body changes.
/// `kayo.lock` and [`EdgeCert::dep_manifest_digest`] are never inputs, so an
/// unrelated dependency bump that leaves every pinned declaration unchanged is a cache hit.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct JudgeKey {
    /// Frozen statement digest (prevents two statements over identical pins from colliding).
    #[serde(with = "b3")]
    pub stmt_digest: ContentDigest,
    /// `subject_bound(Impl)` digest.
    #[serde(with = "b3")]
    pub subject_bound_impl: ContentDigest,
    /// `subject_bound(Spec)` digest.
    #[serde(with = "b3")]
    pub subject_bound_spec: ContentDigest,
    /// Package-root-normalized claim digest ([`EdgeCert::claim_digest`]).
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
    /// Computes the order-insensitive identity of the judged claim: the package-root-normalized
    /// claim digest (statement and both Subject-bound digests), obligation, and import pins.
    ///
    /// The verdict digest is a function of the semantic claim only.
    /// It excludes every input that describes how the claim was checked rather than what it
    /// states:
    ///
    /// - the exact `stmt_digest` and Subject-bound digests name every constant by its fully
    ///   qualified Lean name, whose root is the package name the prover or caller picks freely
    ///   (`--lean-name`, or the `.kayo` file name), so a renamed package would otherwise mint a
    ///   fresh verdict and bypass a verdict-scoped revocation;
    /// - `toolchain_id` hashes the host checker binaries (Lean, the kernels, `bwrap`), so a
    ///   distro update or a one-byte copy of `bwrap` would otherwise mint a fresh verdict and
    ///   bypass a verdict-scoped revocation;
    /// - `comparator_cfg_digest` folds in the sandbox and `--paranoid` policy.
    ///
    /// Both remain inputs of [`JudgeKey::digest`] and [`EdgeCert::digest`], so a changed binary
    /// still misses the memo cache and mints a distinct certificate.
    /// A verdict-scoped revocation therefore covers every certificate of the claim whatever its
    /// toolchain binaries, comparator policy, dependency manifest, kernels, or premises.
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
    ///
    /// The verdict record blocks re-certifying the same claim under another dependency manifest
    /// or comparator policy; the certificate record blocks lookups that hold only the identity.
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

/// Signing-key lifecycle action recorded by [`LogEvent::KeyEvent`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum KeyAction {
    /// A key was registered.
    Register,
    /// A key was retired in good standing.
    Retire,
    /// A key was reported compromised.
    Compromise,
}

impl KeyAction {
    const fn tag(self) -> u8 {
        match self {
            Self::Register => 1,
            Self::Retire => 2,
            Self::Compromise => 3,
        }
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
    /// A signing-key lifecycle event.
    KeyEvent {
        /// Key identifier.
        key_id: String,
        /// Lifecycle action.
        action: KeyAction,
        /// Digest of the public key material.
        #[serde(with = "b3")]
        material_digest: ContentDigest,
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
            Self::KeyEvent { key_id, .. } => require_nonempty("key id", key_id),
        }
    }

    /// Returns the digest of the sign-off or revocation record carried by this event.
    #[must_use]
    pub fn record_digest(&self) -> Option<ContentDigest> {
        match self {
            Self::SignOff(record) => Some(record.digest()),
            Self::Revocation(record) => Some(record.digest()),
            Self::Inclusion { .. } | Self::Supersede { .. } | Self::KeyEvent { .. } => None,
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
            Self::KeyEvent {
                key_id,
                action,
                material_digest,
            } => {
                hasher.update(&[5]);
                feed_str(hasher, key_id);
                hasher.update(&[action.tag()]);
                hasher.update(material_digest.as_bytes());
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
    fn import_pin_validation_and_digest() {
        let good = pin("a::b", EdgeSet::IFACE | EdgeSet::SEM, Some(1));
        good.validate().expect("valid");
        assert!(pin("a::b", EdgeSet::SEM, None).validate().is_err());
        assert!(pin("a::b", EdgeSet::empty(), None).validate().is_err());
        assert!(pin("", EdgeSet::IFACE, None).validate().is_err());
        let mut changed = good.clone();
        changed.edges.insert(EdgeSet::TEST);
        assert_ne!(changed.digest(), good.digest());
        let mut body = good.clone();
        body.def_semantic = Some(d(2));
        assert_ne!(body.digest(), good.digest());
    }

    #[test]
    fn edge_cert_digest_is_order_insensitive_and_field_sensitive() {
        let cert = sample_cert(1);
        cert.validate().expect("valid");
        let mut shuffled = cert.clone();
        shuffled.import_pins.reverse();
        shuffled.kernels_passed.reverse();
        shuffled.kernels_passed.push("lean4".to_owned());
        assert_eq!(shuffled.digest(), cert.digest());
        assert_eq!(shuffled.canonicalized(), cert.canonicalized());
        let mut other = cert.clone();
        other.premises.push("p".to_owned());
        assert_ne!(other.digest(), cert.digest());
        let mut inst = cert.clone();
        inst.obligation = ObligationKey::PerInstance(d(7));
        assert_ne!(inst.digest(), cert.digest());
        assert_ne!(inst.judge_key().digest(), cert.judge_key().digest());
    }

    #[test]
    fn conflicting_pins_are_rejected() {
        let mut cert = sample_cert(1);
        let mut dup = cert.import_pins[0].clone();
        dup.def_interface = d(0xee);
        cert.import_pins.push(dup);
        assert!(matches!(cert.validate(), Err(V2Error::Invalid(_))));
    }

    #[test]
    fn judge_key_never_depends_on_dep_manifest() {
        let cert = sample_cert(1);
        let mut bumped = cert.clone();
        bumped.dep_manifest_digest = d(0x77);
        bumped.kernels_passed.push("lean4-alt".to_owned());
        assert_ne!(bumped.digest(), cert.digest());
        assert_eq!(bumped.judge_key(), cert.judge_key());
        assert_eq!(bumped.judge_key().digest(), cert.judge_key().digest());

        let mut pin_change = cert.clone();
        pin_change.import_pins[0].def_semantic = Some(d(0x55));
        assert_ne!(pin_change.judge_key().digest(), cert.judge_key().digest());
        let mut stmt_change = cert.clone();
        stmt_change.stmt_digest = d(0x56);
        assert_ne!(stmt_change.judge_key().digest(), cert.judge_key().digest());
        let mut tc = cert.clone();
        tc.toolchain_id = ToolchainDigest::from_lean_toolchain(d(0x57));
        assert_ne!(tc.judge_key().digest(), cert.judge_key().digest());
        let mut cfg = cert.clone();
        cfg.comparator_cfg_digest = d(0x58);
        assert_ne!(cfg.judge_key().digest(), cert.judge_key().digest());
        let mut impl_change = cert.clone();
        impl_change.subject_bound_impl = d(0x59);
        assert_ne!(impl_change.judge_key().digest(), cert.judge_key().digest());
        let mut spec_change = cert.clone();
        spec_change.subject_bound_spec = d(0x5a);
        assert_ne!(spec_change.judge_key().digest(), cert.judge_key().digest());
        let mut claim_change = cert.clone();
        claim_change.claim_digest = d(0x5b);
        assert_ne!(claim_change.judge_key().digest(), cert.judge_key().digest());
    }

    #[test]
    fn verdict_digest_ignores_policy_and_binds_the_claim() {
        let cert = sample_cert(1);
        let mut policy = cert.clone();
        policy.dep_manifest_digest = d(0x71);
        policy.comparator_cfg_digest = d(0x72);
        policy.kernels_passed.pop();
        policy.premises.push("p".to_owned());
        policy.toolchain_id = ToolchainDigest::from_lean_toolchain(d(0x74));
        assert_ne!(policy.digest(), cert.digest());
        assert_eq!(policy.verdict_digest(), cert.verdict_digest());
        let edits: [fn(&mut EdgeCert); 3] = [
            |c| c.claim_digest = d(0x73),
            |c| c.obligation = ObligationKey::PerInstance(d(0x73)),
            |c| c.import_pins[0].def_semantic = Some(d(0x73)),
        ];
        for (index, edit) in edits.iter().enumerate() {
            let mut claim = cert.clone();
            edit(&mut claim);
            assert_ne!(claim.verdict_digest(), cert.verdict_digest(), "edit {index}");
        }
        let mut renamed = cert.clone();
        renamed.stmt_digest = d(0x75);
        renamed.subject_bound_impl = d(0x76);
        renamed.subject_bound_spec = d(0x77);
        assert_ne!(renamed.digest(), cert.digest());
        assert_ne!(renamed.judge_key().digest(), cert.judge_key().digest());
        assert_eq!(
            renamed.verdict_digest(),
            cert.verdict_digest(),
            "the same claim under another Lean package name keeps its verdict"
        );
        assert!(RevocationRecord::for_cert(&cert, "sec", "bad", None)[1].revokes(&renamed));
        let [by_cert, by_verdict] = RevocationRecord::for_cert(&cert, "sec", "bad", None);
        assert!(by_cert.revokes(&cert) && by_verdict.revokes(&cert));
        assert!(!by_cert.revokes(&policy) && by_verdict.revokes(&policy));
        assert_ne!(
            RevocationRecord {
                scope: RevocationScope::Cert(d(1)),
                ..by_cert.clone()
            }
            .digest(),
            RevocationRecord {
                scope: RevocationScope::Verdict(d(1)),
                ..by_cert
            }
            .digest()
        );
    }

    /// R2 P0-1: a host checker binary swap (a `bwrap` copy carrying one extra byte) must mint a
    /// fresh certificate and miss the judge cache, yet keep the verdict, so a verdict-scoped
    /// revocation still blocks it.
    #[test]
    fn toolchain_binary_swap_keeps_verdict_so_verdict_revocation_still_blocks() {
        fn toolchain(bwrap: &[u8]) -> ToolchainDigest {
            let mut hasher = blake3::Hasher::new_derive_key("kayo/test/toolchain");
            feed_str(&mut hasher, "leanprover/lean4:v4.0.0");
            update_len_prefixed(&mut hasher, bwrap);
            ToolchainDigest::from_lean_toolchain(finish(&hasher))
        }
        let bwrap = b"\x7fELF bwrap".to_vec();
        let mut padded = bwrap.clone();
        padded.push(0);

        let mut cert = sample_cert(1);
        cert.toolchain_id = toolchain(&bwrap);
        let mut swapped = cert.clone();
        swapped.toolchain_id = toolchain(&padded);
        assert_ne!(swapped.toolchain_id, cert.toolchain_id);

        assert_ne!(swapped.digest(), cert.digest());
        assert_ne!(swapped.judge_key().digest(), cert.judge_key().digest());
        assert_eq!(swapped.verdict_digest(), cert.verdict_digest());
        assert_eq!(
            swapped.judge_key().verdict_digest(),
            cert.judge_key().verdict_digest()
        );

        let [by_cert, by_verdict] = RevocationRecord::for_cert(&cert, "sec", "bad", None);
        assert!(!by_cert.revokes(&swapped));
        assert!(by_verdict.revokes(&swapped));
    }

    #[test]
    fn def_semantic_is_hashed_only_for_body_dependent_edges() {
        let iface = pin("a::b", EdgeSet::IFACE | EdgeSet::HOOK_IFACE, None);
        let mut noisy = iface.clone();
        noisy.def_semantic = Some(d(1));
        assert_eq!(noisy.digest(), iface.digest());
        let mut cert = sample_cert(1);
        cert.import_pins = vec![iface.clone(), noisy];
        cert.validate().expect("equivalent pins do not conflict");
        assert_eq!(cert.canonicalized().import_pins, vec![iface]);
        for edges in [
            EdgeSet::SEM,
            EdgeSet::REF_IMPL,
            EdgeSet::LAW_USE,
            EdgeSet::HOOK_EXEC | EdgeSet::HOOK_IFACE,
        ] {
            assert_ne!(
                pin("a::b", edges, Some(1)).digest(),
                pin("a::b", edges, Some(2)).digest(),
                "{edges:?}"
            );
        }
    }

    #[test]
    fn record_digests_are_kind_separated() {
        let signoff = SignOffRecord {
            cert_digest: d(1),
            verdict_digest: d(2),
            signer: "ci".to_owned(),
            comment: String::new(),
        };
        let revocation = RevocationRecord {
            scope: RevocationScope::Cert(d(1)),
            revoker: "ci".to_owned(),
            reason: String::new(),
            superseded_by: None,
        };
        assert_ne!(signoff.digest(), revocation.digest());
        assert!(
            RevocationRecord {
                superseded_by: Some(d(1)),
                ..revocation.clone()
            }
            .validate()
            .is_err()
        );
        let event = LogEvent::Revocation(revocation.clone());
        assert_eq!(event.record_digest(), Some(revocation.digest()));
        let e0 = log_entry_digest(0, &ContentDigest::default(), &event);
        let e1 = log_entry_digest(1, &ContentDigest::default(), &event);
        assert_ne!(e0, e1);
    }

    #[cfg(feature = "store")]
    #[test]
    fn serde_formats_roundtrip() {
        let cert = sample_cert(1);
        let json = serde_json::to_string(&cert).expect("json");
        assert!(json.contains("\"stmt_digest\":\"blake3:0101"));
        assert_eq!(
            serde_json::from_str::<EdgeCert>(&json).expect("decode"),
            cert
        );
        let bytes = postcard::to_allocvec(&cert).expect("postcard");
        assert_eq!(
            postcard::from_bytes::<EdgeCert>(&bytes).expect("decode"),
            cert
        );
        let event = LogEvent::Supersede {
            old: d(1),
            new: d(2),
        };
        let json = serde_json::to_string(&event).expect("json");
        assert!(json.starts_with("{\"type\":\"supersede\""));
        assert_eq!(
            serde_json::from_str::<LogEvent>(&json).expect("decode"),
            event
        );
        let revocation = LogEvent::Revocation(RevocationRecord {
            scope: RevocationScope::Verdict(d(1)),
            revoker: "ci".to_owned(),
            reason: "bad".to_owned(),
            superseded_by: Some(d(2)),
        });
        let json = serde_json::to_string(&revocation).expect("json");
        assert_eq!(
            serde_json::from_str::<LogEvent>(&json).expect("decode"),
            revocation
        );
    }
}
