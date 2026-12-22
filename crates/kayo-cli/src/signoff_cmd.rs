//! `kayo sign-off`: the four deterministic, strictly mechanical sign-off artifacts.
//!
//! 1. `trust-ledger.toml` (Proved / Assumed / Anchored);
//! 2. `contract-diff.kayo` (with `--base`): Reviewed contract items only;
//! 3. `chain.html`: self-contained report, byte-identical across runs over the same inputs;
//! 4. with `--crdt-dir`, an immutable `signoffs/<blake3>.toml` [`SignOffRecord`] for the
//!    [`kayo_cas_core::v2::EdgeCert`] of the comparator run, refused when that certificate is
//!    revoked in `revocations/`.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use clap::Args;
use kayo_cas_core::v2::{
    EdgeCert, ObligationKey, SignOffRecord, read_crdt_dir, write_signoff_crdt_toml,
};
use serde::Serialize;

use crate::CliError;
use crate::chain_html::{ChainReport, render};
use crate::contract_diff::{ContractDiff, contract_diff};
use crate::refine_cmd::{Subject, SubjectArgs, evaluate};
use crate::trust_ledger::{LedgerInputs, LedgerSummary, TrustLedger, build_ledger, load_anchors};
use crate::v2_pkg::{b3_bytes, load_package};

/// Command-line arguments for `kayo sign-off`.
#[derive(Debug, Args)]
pub struct SignOffArgs {
    /// Subject.
    #[command(flatten)]
    pub subject: SubjectArgs,
    /// Output directory for `trust-ledger.toml`, `contract-diff.kayo`, and `chain.html`.
    #[arg(long)]
    pub out_dir: PathBuf,
    /// Base version of the package for the mechanical contract diff.
    #[arg(long)]
    pub base: Option<PathBuf>,
    /// `anchor.toml` file(s) with `[[anchor]]` records.
    #[arg(long)]
    pub anchor: Vec<PathBuf>,
    /// Git/jj CRDT directory receiving `signoffs/<blake3>.toml`.
    #[arg(long)]
    pub crdt_dir: Option<PathBuf>,
    /// Signer identity recorded in the CRDT sign-off.
    #[arg(long, default_value = "kayo-sign-off")]
    pub signer: String,
    /// Allow a CRDT sign-off while some `[[anchor]]` is stale.
    #[arg(long)]
    pub allow_stale_anchors: bool,
}

/// One written artifact.
#[derive(Clone, Debug, Serialize)]
pub struct Artifact {
    /// File name inside the output directory.
    pub file: String,
    /// `blake3:` content digest.
    pub digest: String,
}

/// `kayo sign-off` report.
#[derive(Clone, Debug, Serialize)]
pub struct SignOffReport {
    /// Schema identifier.
    pub schema: &'static str,
    /// Subject.
    pub subject: String,
    /// Ledger verdict.
    pub verdict: String,
    /// Ledger counts.
    pub summary: LedgerSummary,
    /// Artifacts written, in name order.
    pub artifacts: Vec<Artifact>,
    /// `EdgeCert` digest of the comparator run.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cert_digest: Option<String>,
    /// CRDT sign-off record path.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub signoff: Option<PathBuf>,
    /// Contract diff summary.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub contract_diff: Option<ContractDiff>,
}

fn write(dir: &Path, name: &str, text: &str, out: &mut Vec<Artifact>) -> Result<(), CliError> {
    kayo_cas_core::atomic_replace(&dir.join(name), text.as_bytes())?;
    out.push(Artifact {
        file: name.to_owned(),
        digest: b3_bytes(text.as_bytes()),
    });
    Ok(())
}

fn edge_cert(subject: &Subject, ledger: &TrustLedger) -> Option<EdgeCert> {
    let run = subject.comparator.as_ref().filter(|r| r.accepted)?;
    let six = run.six?;
    let premises: Vec<String> = ledger
        .assumed
        .iter()
        .filter(|a| a.kind == "premise")
        .map(|a| a.name.clone())
        .collect();
    Some(six.to_edge_cert(
        ObligationKey::Generic,
        subject.pins.clone(),
        run.kernels_passed.clone(),
        premises,
    ))
}

/// Fails closed before anything is written when a CRDT sign-off is not allowed.
fn check_crdt(
    args: &SignOffArgs,
    crdt: &Path,
    cert: Option<&EdgeCert>,
    ledger: &TrustLedger,
) -> Result<(), CliError> {
    let Some(cert) = cert else {
        return Err(CliError::PolicyViolation(
            "CRDT sign-off requires an accepted live comparator run with a frozen 6-tuple"
                .to_owned(),
        ));
    };
    let digest = cert.digest();
    let snapshot = read_crdt_dir(crdt)
        .map_err(|e| CliError::PolicyViolation(format!("CRDT directory: {e}")))?;
    if snapshot.revocations.iter().any(|r| r.cert_digest == digest) {
        return Err(CliError::PolicyViolation(format!(
            "certificate {digest} is permanently revoked; refusing to sign off"
        )));
    }
    if ledger.summary.anchored_stale > 0 && !args.allow_stale_anchors {
        return Err(CliError::PolicyViolation(format!(
            "{} stale [[anchor]] record(s); refresh them or pass --allow-stale-anchors",
            ledger.summary.anchored_stale
        )));
    }
    Ok(())
}

/// Writes the immutable `signoffs/<blake3>.toml` record binding `cert` to the artifacts.
fn write_signoff(
    crdt: &Path,
    signer: &str,
    cert: &EdgeCert,
    artifacts: &[Artifact],
) -> Result<PathBuf, CliError> {
    let mut comment = String::new();
    for a in artifacts {
        if !comment.is_empty() {
            comment.push(' ');
        }
        let _ = write!(comment, "{}={}", a.file, a.digest);
    }
    let record = SignOffRecord {
        cert_digest: cert.digest(),
        signer: signer.to_owned(),
        comment,
    };
    write_signoff_crdt_toml(crdt, &record)
        .map_err(|e| CliError::InvalidArgument(format!("CRDT sign-off: {e}")))
}

/// Builds and writes the sign-off artifacts.
///
/// # Errors
/// Returns [`CliError::PolicyViolation`] when a CRDT sign-off is requested for a revoked
/// certificate, without an accepted comparator run, or over stale anchors; other
/// [`CliError`]s on elaboration, gate, or I/O failure.
pub fn build(args: &SignOffArgs) -> Result<SignOffReport, CliError> {
    let subject = evaluate(&args.subject)?;
    let anchors = args
        .anchor
        .iter()
        .map(|p| load_anchors(p))
        .collect::<Result<Vec<_>, _>>()?;
    let ledger = build_ledger(&LedgerInputs {
        package: subject.package.as_deref(),
        roots: &subject.roots,
        comparator: subject.comparator.as_ref(),
        discharges: &subject.discharges,
        anchors: &anchors,
    })?;
    let diff = match (&args.base, subject.package.as_deref()) {
        (Some(base), Some(head)) => Some(contract_diff(&*load_package(base)?, head)),
        (Some(_), None) => {
            return Err(CliError::InvalidArgument(
                "--base needs a .kayo package subject".to_owned(),
            ));
        }
        _ => None,
    };
    let cert = edge_cert(&subject, &ledger);
    let cert_digest = cert.as_ref().map(|c| c.digest().to_string());
    if let Some(crdt) = &args.crdt_dir {
        check_crdt(args, crdt, cert.as_ref(), &ledger)?;
    }

    let mut artifacts = Vec::new();
    let ledger_text = ledger.to_toml()?;
    write(&args.out_dir, "trust-ledger.toml", &ledger_text, &mut artifacts)?;
    if let Some(d) = &diff {
        write(&args.out_dir, "contract-diff.kayo", &d.render(), &mut artifacts)?;
    }
    let ledger_digest = b3_bytes(ledger_text.as_bytes());
    let title = subject.title();
    let html = render(&ChainReport {
        title: &title,
        graph: &subject.graph(),
        ledger: &ledger,
        ledger_digest: &ledger_digest,
        diff: diff.as_ref(),
        comparator: subject.comparator.as_ref(),
        pins: &subject.pin_views(),
        cert_digest: cert_digest.as_deref(),
    });
    write(&args.out_dir, "chain.html", &html, &mut artifacts)?;
    artifacts.sort_by(|a, b| a.file.cmp(&b.file));

    let signoff = match (&args.crdt_dir, &cert) {
        (Some(crdt), Some(cert)) => Some(write_signoff(crdt, &args.signer, cert, &artifacts)?),
        _ => None,
    };
    Ok(SignOffReport {
        schema: "kayo-v2-signoff",
        subject: title,
        verdict: ledger.verdict.clone(),
        summary: ledger.summary.clone(),
        artifacts,
        cert_digest,
        signoff,
        contract_diff: diff,
    })
}

/// Runs `kayo sign-off` and returns `(clean_exit, rendered_output)`.
///
/// # Errors
/// Returns the errors of [`build`] and JSON failures.
pub fn run(args: &SignOffArgs, json_output: bool) -> Result<(bool, String), CliError> {
    let report = build(args)?;
    let ok = report.verdict != "rejected";
    if json_output {
        let mut out = serde_json::to_string_pretty(&report)?;
        out.push('\n');
        return Ok((ok, out));
    }
    let mut out = String::new();
    let _ = writeln!(
        out,
        "sign-off {}: {} (proved={} assumed={} anchored={} stale={})",
        report.subject,
        report.verdict.to_uppercase(),
        report.summary.proved,
        report.summary.assumed,
        report.summary.anchored,
        report.summary.anchored_stale
    );
    for a in &report.artifacts {
        let _ = writeln!(out, "  {} {}", a.digest, args.out_dir.join(&a.file).display());
    }
    if let Some(c) = &report.cert_digest {
        let _ = writeln!(out, "  EdgeCert b3:{c}");
    }
    if let Some(p) = &report.signoff {
        let _ = writeln!(out, "  CRDT sign-off {}", p.display());
    }
    Ok((ok, out))
}
