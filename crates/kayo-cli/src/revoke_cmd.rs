//! `kayo revoke`: permanently revoke a v2 certificate or verdict in the transparency log.
//!
//! Appends the revocation to `--log` under the same exclusive lock as `kayo sign-off` and
//! advances the sibling `checkpoint.toml` monotonically.

use std::fmt::Write as _;
use std::path::PathBuf;

use clap::{Args, ValueEnum};
use kayo_cas_core::ContentDigest;
use kayo_lang_verify::lang::v2_store::{
    LogEvent, RevocationRecord, RevocationScope, TransparencyLog, V2Error, parse_blake3_digest,
};
use serde::Serialize;

use crate::CliError;
use crate::tlog_cmd::{
    WriteLock, advance_checkpoint, log_err, log_pins, open_log, resolve_log_file,
};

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
    /// Transparency log file (or directory containing `transparency-log.ndjson`).
    #[arg(long)]
    pub log: PathBuf,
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
    /// Transparency-log sequence number.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub log_seq: Option<u64>,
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
fn lookup(
    log: &TransparencyLog,
    digest: &ContentDigest,
) -> Result<(Vec<ContentDigest>, bool), CliError> {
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

/// Logs the revocations and advances the checkpoint anchor.
///
/// # Errors
/// Returns [`CliError`] for a malformed digest, an unknown digest with `--scope auto`, or a
/// transparency-log failure.
pub fn build(args: &RevokeArgs) -> Result<RevokeReport, CliError> {
    let digest = parse_digest(&args.digest)?;
    let superseded_by = args.superseded_by.as_deref().map(parse_digest).transpose()?;
    let log_file = resolve_log_file(&args.log);
    let _lock = WriteLock::acquire(&log_file)?;
    let log = open_log(&log_file, &log_pins(&log_file, None)?)?;
    let mut revoked = Vec::new();
    for scope in scopes(&log, digest, args.scope)? {
        let record = RevocationRecord {
            scope,
            revoker: args.revoker.clone(),
            reason: args.reason.clone(),
            superseded_by,
        };
        let record_digest = record.digest();
        let log_seq = match log.append(LogEvent::Revocation(record)) {
            Ok(entry) => Some(entry.seq),
            Err(V2Error::Duplicate(_)) => log
                .entries()
                .map_err(|e| log_err(&e))?
                .into_iter()
                .find(|e| e.event.record_digest() == Some(record_digest))
                .map(|e| e.seq),
            Err(e) => return Err(log_err(&e)),
        };
        revoked.push(RevokedView {
            scope: match scope {
                RevocationScope::Cert(_) => "cert",
                RevocationScope::Verdict(_) => "verdict",
            },
            digest: format!("blake3:{}", scope.digest()),
            record: format!("blake3:{record_digest}"),
            log_seq,
        });
    }
    Ok(RevokeReport {
        schema: "kayo-v2-revoke",
        revoked,
        checkpoint: advance_checkpoint(&log_file, &log)?,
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
