//! `kayo sign-off`: the four deterministic, strictly mechanical sign-off artifacts.
//!
//! 1. `trust-ledger.toml` (Proved / Assumed / Anchored);
//! 2. `contract-diff.kayo` (with `--base`): Reviewed contract items only;
//! 3. `chain.html`: self-contained report, byte-identical across runs over the same inputs;
//! 4. with `--crdt-dir`, an immutable `signoffs/<blake3>.toml` [`SignOffRecord`] for the
//!    [`kayo_cas_core::v2::EdgeCert`] of the comparator run, appended to the persisted (and,
//!    under a `kayo.lock` `min_checkpoint`, anchored) transparency log. The CRDT directory is
//!    first merged into the log under an exclusive lock, and the sign-off is refused when the
//!    certificate or its verdict is revoked in the log, when the run is not an accepted,
//!    sandboxed, 6-kernel live run, or when a root refinement fails a `Q0`–`Q7` gate.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use clap::Args;
use kayo_cas_core::v2::{
    EdgeCert, LogEvent, SignOffRecord, TransparencyLog, V2Error, read_crdt_dir,
    write_signoff_crdt_toml,
};
use serde::Serialize;

use crate::CliError;
use crate::chain_html::{ChainReport, render};
use crate::comparator_gate::sandbox_problem;
use crate::contract_diff::{ContractDiff, contract_diff};
use crate::refine_cmd::{Subject, SubjectArgs, evaluate};
use crate::tlog_cmd::{WriteLock, checkpoint_pin, log_err, log_path, min_checkpoint, open_log};
use crate::trust_ledger::{
    LedgerInputs, LedgerSummary, TrustLedger, build_ledger, load_anchors, qualified_premise,
};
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
    /// Transparency log (default `<crdt-dir>/transparency-log.ndjson`).
    #[arg(long, requires = "crdt_dir")]
    pub log: Option<PathBuf>,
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
    /// Verdict digest of the certificate (the `kayo revoke --scope verdict` target).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub verdict_digest: Option<String>,
    /// Transparency-log checkpoint after the sign-off (`<tree_size>:<sha256 root hex>`).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub checkpoint: Option<String>,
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

/// Conditions of the certificate: qualified premises (`pkg::group::premise`), executed hooks
/// (`hook:pkg::Effect`), and unproved laws and refinements.
fn cert_premises(ledger: &TrustLedger) -> Vec<String> {
    let mut out = Vec::new();
    for a in &ledger.assumed {
        match a.kind.as_str() {
            "premise" if a.package == "chain" => out.push(a.name.clone()),
            "premise" => out.push(format!(
                "{}::{}",
                a.package,
                qualified_premise(a.law_group.as_deref(), &a.name)
            )),
            "hook" if a.edges.iter().any(|e| e == "HOOK_EXEC") => {
                out.push(format!("hook:{}::{}", a.package, a.name));
            }
            _ => {}
        }
    }
    for u in &ledger.unproved {
        out.push(format!(
            "unproved:{}:{}::{}",
            u.kind,
            u.package,
            qualified_premise(u.law_group.as_deref(), &u.name)
        ));
    }
    out
}

fn edge_cert(subject: &Subject, ledger: &TrustLedger) -> Option<EdgeCert> {
    let run = subject.comparator.as_deref().filter(|r| r.accepted)?;
    let six = run.six?;
    Some(six.to_edge_cert(
        subject.obligation,
        subject.pins.clone(),
        run.kernels_passed.clone(),
        cert_premises(ledger),
    ))
}

/// Fails closed before anything is written when a CRDT sign-off is not allowed.
fn check_crdt(
    args: &SignOffArgs,
    subject: &Subject,
    log: &TransparencyLog,
    crdt: &Path,
    cert: Option<&EdgeCert>,
    ledger: &TrustLedger,
) -> Result<(), CliError> {
    let refuse = |why: String| Err(CliError::PolicyViolation(why));
    let Some(cert) = cert else {
        return refuse(
            "CRDT sign-off requires an accepted live comparator run with a frozen 6-tuple"
                .to_owned(),
        );
    };
    let snapshot = read_crdt_dir(crdt)
        .map_err(|e| CliError::PolicyViolation(format!("CRDT directory: {e}")))?;
    log.merge_crdt(&snapshot).map_err(|e| log_err(&e))?;
    log.refresh().map_err(|e| log_err(&e))?;
    if log.is_cert_revoked(cert) || snapshot.revocations.iter().any(|r| r.revokes(cert)) {
        return refuse(format!(
            "certificate {} (verdict {}) is permanently revoked; refusing to sign off",
            cert.digest(),
            cert.verdict_digest()
        ));
    }
    let Some(run) = subject.comparator.as_deref() else {
        return refuse("CRDT sign-off requires a comparator run".to_owned());
    };
    if let Some(p) = sandbox_problem(run.sandboxed) {
        return refuse(format!("CRDT sign-off requires a sandboxed run: {p}"));
    }
    if !run.signable() {
        return refuse(format!(
            "CRDT sign-off requires an accepted, sandboxed, paranoid 6-kernel live run (mode={}, paranoid={}, kernels {})",
            run.mode, run.paranoid, run.kernel_score
        ));
    }
    if let Some(a) = subject.adequacy.iter().find(|a| !a.complete) {
        let open: Vec<String> = a
            .gates
            .iter()
            .filter(|g| g.status == "failed" || g.status == "missing")
            .map(|g| format!("{} {}", g.gate, g.status))
            .collect();
        return refuse(format!(
            "CRDT sign-off requires every Q0-Q7 adequacy gate of refinement `{}`: {}",
            a.refinement,
            open.join(", ")
        ));
    }
    if ledger.summary.anchored_stale > 0 && !args.allow_stale_anchors {
        return refuse(format!(
            "{} stale [[anchor]] record(s); refresh them or pass --allow-stale-anchors",
            ledger.summary.anchored_stale
        ));
    }
    Ok(())
}

/// Writes the immutable `signoffs/<blake3>.toml` record binding `cert` to the artifacts and
/// appends it to the transparency log.
fn write_signoff(
    crdt: &Path,
    log: &TransparencyLog,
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
    let record = SignOffRecord::new(cert, signer, comment);
    let path = write_signoff_crdt_toml(crdt, &record)
        .map_err(|e| CliError::InvalidArgument(format!("CRDT sign-off: {e}")))?;
    match log.append(LogEvent::SignOff(record)) {
        Ok(_) | Err(V2Error::Duplicate(_)) => Ok(path),
        Err(e) => Err(log_err(&e)),
    }
}

/// Builds and writes the sign-off artifacts.
///
/// # Errors
/// Returns [`CliError::PolicyViolation`] when a CRDT sign-off is requested for a revoked
/// certificate, without an accepted comparator run, or over stale anchors; other
/// [`CliError`]s on elaboration, gate, or I/O failure.
pub fn build(args: &SignOffArgs) -> Result<SignOffReport, CliError> {
    let subject = evaluate(&args.subject, true)?;
    let anchors = args
        .anchor
        .iter()
        .map(|p| load_anchors(p))
        .collect::<Result<Vec<_>, _>>()?;
    let ledger = build_ledger(&LedgerInputs {
        package: subject.package.as_deref(),
        roots: &subject.roots,
        comparator: subject.comparator.as_deref(),
        discharges: &subject.discharges,
        tie: subject.tie.as_ref(),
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
    let verdict_digest = cert.as_ref().map(|c| c.verdict_digest().to_string());
    let crdt = match &args.crdt_dir {
        Some(dir) => {
            let path = log_path(dir, args.log.as_deref());
            let lock = WriteLock::acquire(&path)?;
            let log = open_log(&path, min_checkpoint(&args.subject.path)?)?;
            check_crdt(args, &subject, &log, dir, cert.as_ref(), &ledger)?;
            Some((dir, log, lock))
        }
        None => None,
    };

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
        comparator: subject.comparator.as_deref(),
        pins: &subject.pin_views(),
        cert_digest: cert_digest.as_deref(),
    });
    write(&args.out_dir, "chain.html", &html, &mut artifacts)?;
    artifacts.sort_by(|a, b| a.file.cmp(&b.file));

    let (signoff, checkpoint) = match (&crdt, &cert) {
        (Some((dir, log, _lock)), Some(cert)) => (
            Some(write_signoff(dir, log, &args.signer, cert, &artifacts)?),
            Some(checkpoint_pin(log)?),
        ),
        _ => (None, None),
    };
    drop(crdt);
    Ok(SignOffReport {
        schema: "kayo-v2-signoff",
        subject: title,
        verdict: ledger.verdict.clone(),
        summary: ledger.summary.clone(),
        artifacts,
        cert_digest,
        verdict_digest,
        checkpoint,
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
    let ok = report.verdict == "accepted" || report.verdict == "unverified";
    if json_output {
        let mut out = serde_json::to_string_pretty(&report)?;
        out.push('\n');
        return Ok((ok, out));
    }
    let mut out = String::new();
    let _ = writeln!(
        out,
        "sign-off {}: {} (proved={} assumed={} unproved={} anchored={} stale={})",
        report.subject,
        report.verdict.to_uppercase(),
        report.summary.proved,
        report.summary.assumed,
        report.summary.unproved,
        report.summary.anchored,
        report.summary.anchored_stale
    );
    for a in &report.artifacts {
        let _ = writeln!(out, "  {} {}", a.digest, a.file);
    }
    if let Some(c) = &report.cert_digest {
        let _ = writeln!(out, "  EdgeCert b3:{c}");
    }
    if let Some(v) = &report.verdict_digest {
        let _ = writeln!(out, "  verdict b3:{v}");
    }
    if let Some(c) = &report.checkpoint {
        let _ = writeln!(out, "  log checkpoint {c}");
    }
    if let Some(p) = &report.signoff {
        let _ = writeln!(out, "  CRDT sign-off {}", p.display());
    }
    Ok((ok, out))
}
