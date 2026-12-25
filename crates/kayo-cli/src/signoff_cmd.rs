//! `kayo sign-off`: the four deterministic, strictly mechanical sign-off artifacts.
//!
//! 1. `trust-ledger.toml` (Proved / Assumed / Anchored);
//! 2. `contract-diff.kayo` (with `--base`): Reviewed contract items only;
//! 3. `chain.html`: self-contained report, byte-identical across runs over the same inputs;
//! 4. with `--crdt-dir`, an immutable `signoffs/<blake3>.toml` [`SignOffRecord`] for the
//!    [`kayo_cas_core::v2::EdgeCert`] of the comparator run, appended to the persisted
//!    transparency log, which is anchored to `<crdt-dir>/checkpoint.toml` and any `kayo.lock`
//!    `min_checkpoint`; the checkpoint is advanced after the append. A log with no anchor (a
//!    fresh CRDT directory) is refused unless `--allow-unanchored-log` is given, and the anchor is
//!    checked before any Lean runs. The CRDT directory's revocations (never its unauthenticated
//!    `signoffs/*.toml`) are first merged into the log under an exclusive lock, and the sign-off
//!    is refused when the certificate or its verdict is revoked in the log, when the run is not
//!    an accepted, sandboxed, 6-kernel live run, when a root refinement of a `.kayo` subject lacks
//!    or fails a `Q0`–`Q7` gate, when a certified law of a `.kayo` subject fails the Z3 law `Q1`
//!    (refuted, vacuous, or a guarded law without non-vacuity evidence), when a `.kayo` slice
//!    without a refinement lacks `--law-only`, or when the subject is a comparator JSON (which
//!    has no `.kayo` source to compute `Q0`–`Q6` from) without `--raw-lean-gate`.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use clap::Args;
use kayo_cas_core::v2::{
    EdgeCert, LogEvent, SignOffRecord, TransparencyLog, V2Error, read_crdt_dir,
    write_signoff_crdt_toml,
};
use kayo_dsl::lang::core_ir::DeclNamespace;
use kayo_dsl::lang::lockfile::CheckpointPin;
use serde::Serialize;

use crate::CliError;
use crate::adequacy_cmd::{AdequacyView, LawQ1View};
use crate::chain_html::{ChainReport, render};
use crate::comparator_gate::sandbox_problem;
use crate::contract_diff::{ContractDiff, contract_diff};
use crate::refine_cmd::{EvaluateOptions, Subject, SubjectArgs, evaluate_with, is_gate};
use crate::tlog_cmd::{
    CHECKPOINT_FILE, WriteLock, advance_checkpoint, log_err, log_path, log_pins, open_log,
};
use crate::trust_ledger::{
    LedgerInputs, LedgerSummary, TrustLedger, build_ledger, load_anchors, qualified_premise,
};
use crate::v2_pkg::{b3_bytes, load_package};

/// Command-line arguments for `kayo sign-off`.
#[derive(Debug, Args)]
#[expect(clippy::struct_excessive_bools, reason = "independent CLI opt-in flags")]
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
    /// Allow a CRDT sign-off on a transparency log that no `checkpoint.toml` or `kayo.lock`
    /// `min_checkpoint` anchors (the first sign-off of a fresh CRDT directory). An existing
    /// anchor is always enforced.
    #[arg(long, requires = "crdt_dir")]
    pub allow_unanchored_log: bool,
    /// Allow a CRDT sign-off of a comparator JSON subject, which has no `.kayo` source and so no
    /// `Q0`–`Q7` adequacy evidence; the sign-off record says so.
    #[arg(long, requires = "crdt_dir")]
    pub raw_lean_gate: bool,
    /// Allow a CRDT sign-off of a `.kayo` package whose certified slice has no refinement, so
    /// no `Q0`–`Q7` refinement adequacy applies; its laws still need the Z3 law `Q1` (no law
    /// refuted or vacuous, every guarded law with non-vacuity evidence).
    #[arg(long, requires = "crdt_dir")]
    pub law_only: bool,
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
    /// Live `Q0`–`Q7` adequacy of every root refinement.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub adequacy: Vec<AdequacyView>,
    /// Z3 law `Q1` of the certified slice.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub law_q1: Option<LawQ1View>,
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
    check_adequacy(args, subject)?;
    let Some(cert) = cert else {
        return refuse(
            "CRDT sign-off requires an accepted live comparator run with a frozen 6-tuple"
                .to_owned(),
        );
    };
    let snapshot = read_crdt_dir(crdt)
        .map_err(|e| CliError::PolicyViolation(format!("CRDT directory: {e}")))?;
    log.merge_revocations_crdt(&snapshot)
        .map_err(|e| log_err(&e))?;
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
    if ledger.summary.anchored_stale > 0 && !args.allow_stale_anchors {
        return refuse(format!(
            "{} stale [[anchor]] record(s); refresh them or pass --allow-stale-anchors",
            ledger.summary.anchored_stale
        ));
    }
    Ok(())
}

/// Refuses a CRDT sign-off whose refinements or laws lack complete adequacy evidence: a
/// comparator JSON subject has no `.kayo` source (unless `--raw-lean-gate`); every certified law
/// of a `.kayo` subject must pass the Z3 law `Q1`; a slice without a refinement needs
/// `--law-only`; and every root refinement must have a complete `Q0`–`Q7` result.
fn check_adequacy(args: &SignOffArgs, subject: &Subject) -> Result<(), CliError> {
    let refuse = |why: String| Err(CliError::PolicyViolation(why));
    let Some(_) = subject.package.as_deref() else {
        if args.raw_lean_gate {
            return Ok(());
        }
        return refuse(
            "CRDT sign-off of a comparator JSON subject has no .kayo source, so its Q0-Q7 adequacy cannot be computed; sign off the .kayo package with --comparator <gate>/comparator.json, or pass --raw-lean-gate to sign the raw Lean gate without adequacy evidence"
                .to_owned(),
        );
    };
    let refinements = subject
        .roots
        .iter()
        .filter(|k| k.0 == DeclNamespace::Refinement)
        .count();
    if refinements == 0 && !args.law_only {
        return refuse(
            "CRDT sign-off of a .kayo package whose certified slice has no refinement has no Q0-Q7 refinement adequacy; pass --law-only to sign off its laws on the Z3 law Q1 alone"
                .to_owned(),
        );
    }
    if refinements > 0 && args.law_only {
        return Err(CliError::InvalidArgument(
            "--law-only applies only to a certified slice without a refinement; this one has Q0-Q7 refinement adequacy".to_owned(),
        ));
    }
    match &subject.law_q1 {
        Some(q1) if q1.complete => {}
        Some(q1) => {
            return refuse(format!(
                "CRDT sign-off requires the Z3 law Q1 of every certified law: {}",
                q1.failures.join("; ")
            ));
        }
        None => {
            return refuse(
                "CRDT sign-off requires the Z3 law Q1 of the certified slice, and none was computed"
                    .to_owned(),
            );
        }
    }
    for (_, name) in subject
        .roots
        .iter()
        .filter(|k| k.0 == DeclNamespace::Refinement)
    {
        let Some(a) = subject.adequacy.iter().find(|a| &a.refinement == name) else {
            return refuse(format!(
                "CRDT sign-off requires Q0-Q7 adequacy evidence for refinement `{name}`, and none was computed"
            ));
        };
        if !a.complete {
            let open: Vec<String> = a
                .gates
                .iter()
                .filter(|g| g.status == "failed" || g.status == "missing")
                .map(|g| format!("{} {}: {}", g.gate, g.status, g.detail))
                .collect();
            return refuse(format!(
                "CRDT sign-off requires every Q0-Q7 adequacy gate of refinement `{}`: {}",
                a.refinement,
                open.join("; ")
            ));
        }
    }
    Ok(())
}

/// Adequacy summary recorded in the sign-off comment.
fn adequacy_note(subject: &Subject) -> String {
    if subject.package.is_none() {
        return "adequacy=raw-lean-gate(no .kayo source; Q0-Q7 not computed)".to_owned();
    }
    let names: Vec<&str> = subject
        .adequacy
        .iter()
        .map(|a| a.refinement.as_str())
        .collect();
    let laws = subject.law_q1.as_ref().map_or(0, |q| q.laws);
    if names.is_empty() {
        let law_roots: Vec<String> = subject
            .roots
            .iter()
            .filter(|k| {
                matches!(
                    k.0,
                    kayo_dsl::lang::core_ir::DeclNamespace::Law
                        | kayo_dsl::lang::core_ir::DeclNamespace::LawGroup
                )
            })
            .map(crate::v2_pkg::stage_key)
            .collect();
        if law_roots.is_empty() {
            format!("adequacy=law-only(Z3 law Q1:{laws} laws)")
        } else {
            format!(
                "adequacy=law-only({}; Z3 law Q1:{laws} laws)",
                law_roots.join(",")
            )
        }
    } else {
        format!("adequacy=Q0-Q7:{} law-Q1:{laws}", names.join(","))
    }
}

/// Anchor pins of the CRDT log, refusing an unanchored log without `--allow-unanchored-log`.
fn anchor_pins(args: &SignOffArgs, crdt: &Path) -> Result<Vec<CheckpointPin>, CliError> {
    let pins = log_pins(crdt, Some(&args.subject.path))?;
    if pins.is_empty() && !args.allow_unanchored_log {
        return Err(CliError::PolicyViolation(format!(
            "the transparency log is unanchored: neither <crdt-dir>/{CHECKPOINT_FILE} nor kayo.lock min_checkpoint pins it, so a fresh or substituted log would forget every revocation; restore {CHECKPOINT_FILE} or pass --allow-unanchored-log for the first sign-off of a new CRDT directory"
        )));
    }
    Ok(pins)
}

/// Refuses an unanchored or non-extending log before any Lean runs; the check is repeated
/// under the write lock.
fn precheck_anchor(args: &SignOffArgs) -> Result<(), CliError> {
    if args.law_only && is_gate(&args.subject.path) {
        return Err(CliError::InvalidArgument(
            "--law-only applies to a .kayo package subject; a comparator JSON subject is signed with --raw-lean-gate".to_owned(),
        ));
    }
    if args.raw_lean_gate && !is_gate(&args.subject.path) {
        return Err(CliError::InvalidArgument(
            "--raw-lean-gate only applies to a comparator JSON subject; a .kayo package is signed with its Q0-Q7 adequacy".to_owned(),
        ));
    }
    if let Some(dir) = &args.crdt_dir {
        let pins = anchor_pins(args, dir)?;
        if !pins.is_empty() {
            drop(open_log(&log_path(dir, args.log.as_deref()), &pins)?);
        }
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
    note: &str,
) -> Result<PathBuf, CliError> {
    let mut comment = note.to_owned();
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
    precheck_anchor(args)?;
    let subject = evaluate_with(
        &args.subject,
        EvaluateOptions {
            default_paranoid: true,
            harness_q7: args.crdt_dir.is_some(),
        },
    )?;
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
            let log = open_log(&path, &anchor_pins(args, dir)?)?;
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
        adequacy: &subject.adequacy,
        law_q1: subject.law_q1.as_ref(),
    });
    write(&args.out_dir, "chain.html", &html, &mut artifacts)?;
    artifacts.sort_by(|a, b| a.file.cmp(&b.file));

    let (signoff, checkpoint) = match (&crdt, &cert) {
        (Some((dir, log, _lock)), Some(cert)) => (
            Some(write_signoff(
                dir,
                log,
                &args.signer,
                cert,
                &artifacts,
                &adequacy_note(&subject),
            )?),
            Some(advance_checkpoint(dir, log)?),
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
        adequacy: subject.adequacy,
        law_q1: subject.law_q1,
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
    for a in &report.adequacy {
        for g in &a.gates {
            let _ = writeln!(
                out,
                "  adequacy {} {}: {} {}",
                a.refinement, g.gate, g.status, g.detail
            );
        }
    }
    if let Some(q1) = &report.law_q1 {
        let _ = writeln!(
            out,
            "  law Q1: {} ({} laws){}",
            if q1.complete { "passed" } else { "failed" },
            q1.laws,
            if q1.failures.is_empty() {
                String::new()
            } else {
                format!(": {}", q1.failures.join("; "))
            }
        );
    }
    Ok((ok, out))
}

#[cfg(test)]
mod tests {
    use super::adequacy_note;
    use crate::refine_cmd::{EvaluateOptions, SubjectArgs, evaluate_with};

    #[test]
    fn adequacy_note_records_law_root_for_law_only_slice() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let path = tmp.path().join("pkg.kayo");
        std::fs::write(
            &path,
            "pub transparent fn inc(x: U64) -> U64 { U64::wrapping_add(x, 1) }\nlaw inc_eq: forall x: U64. inc(x) == U64::wrapping_add(x, 1);\n",
        )
        .expect("write");
        let args = SubjectArgs {
            path,
            refinement: None,
            law: Some("inc_eq".to_owned()),
            comparator: None,
            paranoid: Some(false),
            discharge: Vec::new(),
            secret: Vec::new(),
            disclosure: None,
            max_stutter: crate::refine_cmd::DEFAULT_MAX_STUTTER,
        };
        let subject = evaluate_with(
            &args,
            EvaluateOptions {
                default_paranoid: false,
                harness_q7: false,
            },
        )
        .expect("evaluate");
        let note = adequacy_note(&subject);
        assert!(
            note.starts_with("adequacy=law-only(law:inc_eq; "),
            "expected law root in adequacy note, got: {note}"
        );
    }
}
