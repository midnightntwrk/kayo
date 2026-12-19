//! Generate a trace bridge and check its proofs with the pinned Lake project.

use crate::CliError;
use kayo_dsl::lang::backend::lean::audit::{self, AuditPolicy, Mode};
use kayo_dsl::lang::backend::lean::{certify, certify::CertificateEvidence};
use kayo_dsl::lang::elaborate_project_or_path;
use std::{path::PathBuf, process::Command, time::Instant};

/// Options for certifying the first test run of a machine.
#[derive(Debug, clap::Args)]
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
    /// Require general autonomous equation evidence.
    #[arg(long)]
    require_equations: bool,
}

pub(super) fn run(args: &CertifyArgs) -> Result<bool, CliError> {
    let start = Instant::now();
    let core = elaborate_project_or_path(&args.file)?;
    let bundle = certify(&core, &args.machine, None)?;
    let scope = match bundle.evidence {
        CertificateEvidence::TraceOnly => "concrete replay only",
        CertificateEvidence::GeneralEquations => {
            "autonomous equations, input edges assume the Lean handler"
        }
        CertificateEvidence::EffectComposition => {
            "conditional component simulations, handler equations unchecked"
        }
    };
    println!("Evidence {:?} ({scope})", bundle.evidence);
    if args.require_equations && bundle.evidence != CertificateEvidence::GeneralEquations {
        eprintln!("General autonomous equation certificate required");
        return Ok(false);
    }
    let changed = bundle.write(&args.out)?;
    println!(
        "{} — steps = {}, checked constructor profiles = {}, changed files = {changed} in {}",
        args.machine,
        bundle.steps,
        bundle.constructors,
        args.out.display()
    );
    if args.build || args.audit {
        let build = Instant::now();
        let spec = args.out.join("Spec");
        if !spec.join("lake-manifest.json").exists()
            && !Command::new("lake")
                .current_dir(&spec)
                .arg("update")
                .status()?
                .success()
        {
            return Ok(false);
        }
        let status = Command::new("lake")
            .current_dir(&args.out)
            .arg("build")
            .status()?;
        println!("Lake build took {:.3}s", build.elapsed().as_secs_f64());
        if !status.success() {
            return Ok(false);
        }
    }
    if args.audit {
        if !Command::new("lake")
            .current_dir(&args.out)
            .args(["env", "lean", "--run", "tools/AuditBridge.lean"])
            .status()?
            .success()
        {
            return Ok(false);
        }
        match audit::run_with_policy(
            &args.out,
            Mode::Audit { paranoid: false },
            AuditPolicy {
                allow_kore_lean: true,
            },
        ) {
            Ok(summary) => println!("{}", summary.summary_line),
            Err(err) => {
                eprintln!("{err}");
                return Ok(false);
            }
        }
    }
    println!("Wall time {:.3}s", start.elapsed().as_secs_f64());
    Ok(true)
}
