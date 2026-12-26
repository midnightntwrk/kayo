//! Generate a trace bridge verified against emitted `definition.kore` / `trace.kore`
//! via `kore-lean --verify` and check its proofs with the pinned Lake project.

use crate::CliError;
use kayo_dsl::lang::backend::lean::audit::{self, AuditPolicy, Mode};
use kayo_dsl::lang::backend::lean::{
    certify,
    certify::{CertificateEvidence, EvidenceGrade},
};
use kayo_dsl::lang::elaborate_project_or_path;
use kayo_process::{ProcessSpec, run as run_process};
use serde::Serialize;
use std::{
    path::PathBuf,
    time::{Duration, Instant},
};

#[derive(Debug, Serialize)]
struct CertifyReport {
    schema: &'static str,
    machine: String,
    out: PathBuf,
    grade: String,
    stationary: bool,
    evidence: String,
    scope: &'static str,
    steps: usize,
    constructors: usize,
    changed_files: usize,
    built: bool,
    audited: bool,
    paranoid: bool,
    ok: bool,
    wall_ms: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    summary: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    error: Option<String>,
}

const fn attained_grade(
    initial: EvidenceGrade,
    stationary: bool,
    built: bool,
    audited: bool,
) -> EvidenceGrade {
    if audited {
        if stationary {
            EvidenceGrade::ClosedKernelP2
        } else {
            EvidenceGrade::AuditedTrace
        }
    } else if built {
        EvidenceGrade::CompiledTrace
    } else {
        initial
    }
}

const fn grade_summary(grade: EvidenceGrade) -> &'static str {
    match grade {
        EvidenceGrade::ExecutableAgreement => {
            "executable agreement only (Lean proofs not yet built or audited)"
        }
        EvidenceGrade::CompiledTrace => {
            "generated trace and encoding theorems compiled (not yet audited)"
        }
        EvidenceGrade::AuditedTrace => {
            "bridge isolation, emission, and trace dependencies passed audit"
        }
        EvidenceGrade::ClosedKernelP2 => {
            "source-bound P2 theorem passed kernel and dependency audit"
        }
    }
}

/// Options for certifying the first test run of a machine.
#[derive(Debug, clap::Args)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "each field is an independent command-line flag"
)]
pub struct CertifyArgs {
    /// Source file or kayo.toml project.
    file: PathBuf,
    /// Machine to certify.
    #[arg(long)]
    machine: String,
    /// Lake project directory.
    #[arg(long)]
    out: PathBuf,
    /// Build the generated proofs.
    #[arg(long)]
    build: bool,
    /// Build, then check declarations, dependencies and source tokens.
    #[arg(long)]
    audit: bool,
    /// Replay the audit through all six pinned kernel checkers.
    #[arg(long, requires = "audit")]
    paranoid: bool,
    /// Require compositional effect-handler simulation evidence.
    #[arg(long)]
    require_effect_composition: bool,
}

pub(super) fn run(args: &CertifyArgs, json: bool) -> Result<bool, CliError> {
    let start = Instant::now();
    let core = elaborate_project_or_path(&args.file)?;
    let bundle = certify(&core, &args.machine, None)?;
    let scope = match bundle.evidence {
        CertificateEvidence::KoreLeanVerified => {
            "emitted definition.kore / trace.kore verified via kore-lean --verify and CLI.evaluate_sound"
        }
        CertificateEvidence::EffectComposition => {
            "kore-lean --verify trace plus conditional component effect-handler simulations"
        }
    };
    let evidence_label = format!("{:?}", bundle.evidence);
    let finish = |ok: bool,
                  changed_files: usize,
                  built: bool,
                  audited: bool,
                  summary: Option<String>,
                  error: Option<String>|
     -> Result<bool, CliError> {
        let elapsed = start.elapsed();
        let grade = attained_grade(bundle.grade, bundle.stationary, built, audited);
        let grade_label = format!("{grade:?}");
        if json {
            let report = CertifyReport {
                schema: "kayo-lean-certify/1",
                machine: args.machine.clone(),
                out: args.out.clone(),
                grade: grade_label,
                stationary: bundle.stationary,
                evidence: evidence_label.clone(),
                scope,
                steps: bundle.steps,
                constructors: bundle.constructors,
                changed_files,
                built,
                audited,
                paranoid: args.paranoid,
                ok,
                wall_ms: u64::try_from(elapsed.as_millis()).unwrap_or(u64::MAX),
                summary,
                error,
            };
            println!("{}", serde_json::to_string_pretty(&report)?);
        } else {
            println!(
                "Grade {grade_label} ({}; scope: {evidence_label} — {scope})",
                grade_summary(grade)
            );
        }
        Ok(ok)
    };
    if args.require_effect_composition && bundle.evidence != CertificateEvidence::EffectComposition
    {
        let msg = format!(
            "Compositional effect-handler certificate required (got scope {evidence_label})"
        );
        if !json {
            eprintln!("{msg}");
        }
        return finish(false, 0, false, false, None, Some(msg));
    }
    let changed = bundle.write(&args.out)?;
    if !json {
        println!(
            "{} — steps = {}, checked constructor profiles = {}, changed files = {changed} in {}",
            args.machine,
            bundle.steps,
            bundle.constructors,
            args.out.display()
        );
    }
    let mut built = false;
    if args.build || args.audit {
        let build = Instant::now();
        let spec = args.out.join("Spec");
        if !spec.join("lake-manifest.json").exists() {
            let up = run_process(
                &ProcessSpec::new("lake")
                    .current_dir(&spec)
                    .arg("update")
                    .timeout(Duration::from_secs(300)),
            )
            .map_err(|e| CliError::InvalidArgument(format!("lake update: {e}")))?;
            if !up.success() {
                let err = up.stderr_lossy();
                if !json {
                    eprint!("{err}");
                }
                return finish(false, changed, false, false, None, Some(err));
            }
        }
        let build_out = run_process(
            &ProcessSpec::new("lake")
                .current_dir(&args.out)
                .arg("build")
                .timeout(Duration::from_secs(600)),
        )
        .map_err(|e| CliError::InvalidArgument(format!("lake build: {e}")))?;
        if !json {
            println!("Lake build took {:.3}s", build.elapsed().as_secs_f64());
        }
        if !build_out.success() {
            let err = build_out.stderr_lossy();
            if !json {
                eprint!("{err}");
            }
            return finish(false, changed, false, false, None, Some(err));
        }
        built = true;
    }
    let mut audit_summary = None;
    if args.audit {
        let bridge = run_process(
            &ProcessSpec::new("lake")
                .current_dir(&args.out)
                .args(["env", "lean", "--run", "tools/AuditBridge.lean"])
                .timeout(Duration::from_secs(300)),
        )
        .map_err(|e| CliError::InvalidArgument(format!("lake audit bridge: {e}")))?;
        if !bridge.success() {
            let err = bridge.stderr_lossy();
            if !json {
                eprint!("{err}");
            }
            return finish(false, changed, built, false, None, Some(err));
        }
        if !json {
            print!("{}", bridge.stdout_lossy());
        }
        match audit::run_with_policy(
            &args.out,
            Mode::Audit {
                paranoid: args.paranoid,
            },
            &AuditPolicy {
                allow_kore_lean: true,
                ..AuditPolicy::default()
            },
        ) {
            Ok(summary) => {
                if !json {
                    println!("{}", summary.summary_line);
                }
                audit_summary = Some(summary.summary_line);
            }
            Err(err) => {
                let msg = err.to_string();
                if !json {
                    eprintln!("{msg}");
                }
                return finish(false, changed, built, false, None, Some(msg));
            }
        }
    }
    if !json {
        println!("Wall time {:.3}s", start.elapsed().as_secs_f64());
    }
    finish(true, changed, built, args.audit, audit_summary, None)
}

#[cfg(test)]
mod tests {
    use super::CertifyArgs;
    use clap::Parser;

    #[derive(Debug, Parser)]
    struct Harness {
        #[command(flatten)]
        certify: CertifyArgs,
    }

    fn parse(extra: &[&str]) -> Result<CertifyArgs, clap::Error> {
        let base = ["certify", "spec.kayo", "--machine", "Bank", "--out", "out"];
        Harness::try_parse_from(base.iter().chain(extra).copied()).map(|harness| harness.certify)
    }

    #[test]
    fn paranoid_is_opt_in_and_requires_an_audit() {
        let fast = parse(&["--audit"]).expect("audit without paranoid");
        assert!(fast.audit && !fast.paranoid);
        let paranoid = parse(&["--audit", "--paranoid"]).expect("paranoid audit");
        assert!(paranoid.audit && paranoid.paranoid);
        assert!(!parse(&[]).expect("generate only").paranoid);
        assert!(parse(&["--paranoid"]).is_err());
        assert!(parse(&["--build", "--paranoid"]).is_err());
    }

    #[test]
    fn attained_grade_reflects_build_audit_and_stationary_status() {
        use super::{EvidenceGrade, attained_grade};
        assert_eq!(
            attained_grade(EvidenceGrade::ExecutableAgreement, false, false, false),
            EvidenceGrade::ExecutableAgreement
        );
        assert_eq!(
            attained_grade(EvidenceGrade::ExecutableAgreement, true, false, false),
            EvidenceGrade::ExecutableAgreement
        );
        assert_eq!(
            attained_grade(EvidenceGrade::ExecutableAgreement, false, true, false),
            EvidenceGrade::CompiledTrace
        );
        assert_eq!(
            attained_grade(EvidenceGrade::ExecutableAgreement, false, true, true),
            EvidenceGrade::AuditedTrace
        );
        assert_eq!(
            attained_grade(EvidenceGrade::ExecutableAgreement, true, true, true),
            EvidenceGrade::ClosedKernelP2
        );
    }
}
