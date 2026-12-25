//! Generate a trace bridge verified against emitted `definition.kore` / `trace.kore`
//! via `kore-lean --verify` and check its proofs with the pinned Lake project.

use crate::CliError;
use kayo_dsl::lang::backend::lean::audit::{self, AuditPolicy, Mode};
use kayo_dsl::lang::backend::lean::{certify, certify::CertificateEvidence};
use kayo_dsl::lang::elaborate_project_or_path;
use kayo_process::{ProcessSpec, run as run_process};
use std::{
    path::PathBuf,
    time::{Duration, Instant},
};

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

pub(super) fn run(args: &CertifyArgs) -> Result<bool, CliError> {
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
    println!("Evidence {:?} ({scope})", bundle.evidence);
    if args.require_effect_composition && bundle.evidence != CertificateEvidence::EffectComposition
    {
        eprintln!("Compositional effect-handler certificate required");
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
        if !spec.join("lake-manifest.json").exists() {
            let up = run_process(
                &ProcessSpec::new("lake")
                    .current_dir(&spec)
                    .arg("update")
                    .timeout(Duration::from_secs(300)),
            )
            .map_err(|e| CliError::InvalidArgument(format!("lake update: {e}")))?;
            if !up.success() {
                eprint!("{}", up.stderr_lossy());
                return Ok(false);
            }
        }
        let build_out = run_process(
            &ProcessSpec::new("lake")
                .current_dir(&args.out)
                .arg("build")
                .timeout(Duration::from_secs(600)),
        )
        .map_err(|e| CliError::InvalidArgument(format!("lake build: {e}")))?;
        println!("Lake build took {:.3}s", build.elapsed().as_secs_f64());
        if !build_out.success() {
            eprint!("{}", build_out.stderr_lossy());
            return Ok(false);
        }
    }
    if args.audit {
        let bridge = run_process(
            &ProcessSpec::new("lake")
                .current_dir(&args.out)
                .args(["env", "lean", "--run", "tools/AuditBridge.lean"])
                .timeout(Duration::from_secs(300)),
        )
        .map_err(|e| CliError::InvalidArgument(format!("lake audit bridge: {e}")))?;
        if !bridge.success() {
            eprint!("{}", bridge.stderr_lossy());
            return Ok(false);
        }
        print!("{}", bridge.stdout_lossy());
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
}
