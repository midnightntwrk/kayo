//! `kayo revoke`: permanently revoke a v2 certificate or verdict.
//!
//! The revocation is written to `<crdt-dir>/revocations/<blake3>.toml` and appended to the
//! transparency log (after merging the CRDT directory's revocations into it; unsigned
//! `signoffs/*.toml` files are never merged) under the same exclusive lock as `kayo sign-off`.
//! The log is opened anchored to `<crdt-dir>/checkpoint.toml` when it exists, and the checkpoint
//! is then advanced to the new log head, so a later sign-off of the certificate, or of any
//! certificate of a revoked verdict, fails closed even if the CRDT file is deleted or `--log`
//! names a fresh log.

use std::fmt::Write as _;
use std::path::PathBuf;

use clap::{Args, ValueEnum};
use kayo_cas_core::ContentDigest;
use kayo_cas_core::v2::{
    LogEvent, RevocationRecord, RevocationScope, TransparencyLog, V2Error, parse_blake3_digest,
    read_crdt_dir, write_revocation_crdt_toml,
};
use serde::Serialize;

use crate::CliError;
use crate::tlog_cmd::{WriteLock, advance_checkpoint, log_err, log_path, log_pins, open_log};

/// What a digest names.
#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub enum ScopeArg {
    /// A known certificate revokes the certificate and its verdict; a known verdict revokes the
    /// verdict.
    Auto,
    /// The one certificate with this `EdgeCert` digest.
    Cert,
    /// Every certificate of this verdict digest.
    Verdict,
}

/// Command-line arguments for `kayo revoke`.
#[derive(Debug, Args)]
pub struct RevokeArgs {
    /// `EdgeCert` or verdict digest (`blake3:<hex>` or `<hex>`).
    pub digest: String,
    /// Git/jj CRDT directory receiving `revocations/<blake3>.toml`.
    #[arg(long)]
    pub crdt_dir: PathBuf,
    /// Transparency log (default `<crdt-dir>/transparency-log.ndjson`).
    #[arg(long)]
    pub log: Option<PathBuf>,
    /// Revocation reason.
    #[arg(long)]
    pub reason: String,
    /// Scope of the revocation.
    #[arg(long, value_enum, default_value_t = ScopeArg::Auto)]
    pub scope: ScopeArg,
    /// Revoker identity.
    #[arg(long, default_value = "kayo-revoke")]
    pub revoker: String,
    /// Replacement certificate digest.
    #[arg(long)]
    pub superseded_by: Option<String>,
}

/// One written revocation.
#[derive(Clone, Debug, Serialize)]
pub struct RevokedView {
    /// `cert` or `verdict`.
    pub scope: &'static str,
    /// Revoked digest.
    pub digest: String,
    /// Revocation record digest.
    pub record: String,
    /// CRDT file.
    pub path: PathBuf,
}

/// `kayo revoke` report.
#[derive(Clone, Debug, Serialize)]
pub struct RevokeReport {
    /// Schema identifier.
    pub schema: &'static str,
    /// Written revocations.
    pub revoked: Vec<RevokedView>,
    /// Transparency-log checkpoint after the revocation (`<tree_size>:<sha256 root hex>`).
    pub checkpoint: String,
}

fn parse_digest(text: &str) -> Result<ContentDigest, CliError> {
    parse_blake3_digest(text.trim())
        .map_err(|e| CliError::InvalidArgument(format!("digest `{text}`: {e}")))
}

/// Verdicts of certificate `digest` and whether `digest` is a known verdict, from the log.
fn lookup(log: &TransparencyLog, digest: &ContentDigest) -> Result<(Vec<ContentDigest>, bool), CliError> {
    let mut verdicts = Vec::new();
    let mut is_verdict = false;
    for entry in log.entries().map_err(|e| log_err(&e))? {
        let (cert, verdict) = match &entry.event {
            LogEvent::Inclusion {
                cert_digest,
                verdict_digest,
            } => (*cert_digest, *verdict_digest),
            LogEvent::SignOff(r) => (r.cert_digest, r.verdict_digest),
            _ => continue,
        };
        if cert == *digest && !verdicts.contains(&verdict) {
            verdicts.push(verdict);
        }
        is_verdict |= verdict == *digest;
    }
    Ok((verdicts, is_verdict))
}

fn scopes(
    log: &TransparencyLog,
    digest: ContentDigest,
    scope: ScopeArg,
) -> Result<Vec<RevocationScope>, CliError> {
    match scope {
        ScopeArg::Cert => Ok(vec![RevocationScope::Cert(digest)]),
        ScopeArg::Verdict => Ok(vec![RevocationScope::Verdict(digest)]),
        ScopeArg::Auto => {
            let (verdicts, is_verdict) = lookup(log, &digest)?;
            if !verdicts.is_empty() {
                let mut out = vec![RevocationScope::Cert(digest)];
                out.extend(verdicts.into_iter().map(RevocationScope::Verdict));
                Ok(out)
            } else if is_verdict {
                Ok(vec![RevocationScope::Verdict(digest)])
            } else {
                Err(CliError::InvalidArgument(format!(
                    "{digest} is neither a logged certificate nor a logged verdict; pass --scope cert or --scope verdict"
                )))
            }
        }
    }
}

/// Writes and logs the revocations.
///
/// # Errors
/// Returns [`CliError`] for a malformed digest, an unknown digest with `--scope auto`, or a
/// CRDT or transparency-log failure.
pub fn build(args: &RevokeArgs) -> Result<RevokeReport, CliError> {
    let digest = parse_digest(&args.digest)?;
    let superseded_by = args.superseded_by.as_deref().map(parse_digest).transpose()?;
    let path = log_path(&args.crdt_dir, args.log.as_deref());
    let _lock = WriteLock::acquire(&path)?;
    let log = open_log(&path, &log_pins(&args.crdt_dir, None)?)?;
    let snapshot = read_crdt_dir(&args.crdt_dir)
        .map_err(|e| CliError::PolicyViolation(format!("CRDT directory: {e}")))?;
    log.merge_revocations_crdt(&snapshot)
        .map_err(|e| log_err(&e))?;
    let mut revoked = Vec::new();
    for scope in scopes(&log, digest, args.scope)? {
        let record = RevocationRecord {
            scope,
            revoker: args.revoker.clone(),
            reason: args.reason.clone(),
            superseded_by,
        };
        let file = write_revocation_crdt_toml(&args.crdt_dir, &record)
            .map_err(|e| CliError::PolicyViolation(format!("CRDT revocation: {e}")))?;
        match log.append(LogEvent::Revocation(record.clone())) {
            Ok(_) | Err(V2Error::Duplicate(_)) => {}
            Err(e) => return Err(log_err(&e)),
        }
        revoked.push(RevokedView {
            scope: match scope {
                RevocationScope::Cert(_) => "cert",
                RevocationScope::Verdict(_) => "verdict",
            },
            digest: format!("blake3:{}", scope.digest()),
            record: format!("blake3:{}", record.digest()),
            path: file,
        });
    }
    Ok(RevokeReport {
        schema: "kayo-v2-revoke",
        revoked,
        checkpoint: advance_checkpoint(&args.crdt_dir, &log)?,
    })
}

/// Runs `kayo revoke` and returns `(clean_exit, rendered_output)`.
///
/// # Errors
/// Returns the errors of [`build`] and JSON failures.
pub fn run(args: &RevokeArgs, json_output: bool) -> Result<(bool, String), CliError> {
    let report = build(args)?;
    if json_output {
        let mut out = serde_json::to_string_pretty(&report)?;
        out.push('\n');
        return Ok((true, out));
    }
    let mut out = String::new();
    for r in &report.revoked {
        let _ = writeln!(out, "revoked {} {} (record {})", r.scope, r.digest, r.record);
    }
    let _ = writeln!(out, "log checkpoint {}", report.checkpoint);
    Ok((true, out))
}
