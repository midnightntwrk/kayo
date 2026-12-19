//! Pinned Lean builds and proof auditing.

use crate::{CliError, cache_adapter::CasArtifactCache};
use kayo_dsl::lang::backend::lean::audit::{self, Mode};
use kayo_dsl::lang::backend::lean::{
    LeanBackend, MetaConfig, MetaKind, emit_meta, is_counterexample_module,
};
use kayo_dsl::lang::cache::ArtifactCache;
use kayo_dsl::lang::elaborate_project_or_path;
use std::{
    path::{Path, PathBuf},
    time::Instant,
};

/// Machine property and proof package options.
#[derive(Debug, clap::Args)]
pub struct MetaArgs {
    /// Source file or kayo.toml project.
    file: PathBuf,
    /// Sealed machine or compose name.
    #[arg(long)]
    machine: String,
    /// One of determinism, invariant, confluence, noninterference.
    #[arg(long, value_parser = parse_kind)]
    kind: MetaKind,
    /// Pinned Lake package directory.
    #[arg(long)]
    out: PathBuf,
    /// Comma-separated public tapes.
    #[arg(long, value_delimiter = ',')]
    public: Vec<String>,
    /// Optional complement of the public tapes.
    #[arg(long, value_delimiter = ',')]
    secret: Vec<String>,
    /// Public Bool tape authorizing disclosure.
    #[arg(long)]
    disclosure: Option<String>,
    /// Kayo predicate over tape names. Defaults to a conserved sum from a step law.
    #[arg(long)]
    invariant: Option<String>,
    /// Kayo predicate for final states.
    #[arg(long = "final")]
    final_predicate: Option<String>,
    /// Check the generated module with Lean.
    #[arg(long)]
    build: bool,
    /// Build and check transitive axioms.
    #[arg(long)]
    audit: bool,
}

fn parse_kind(s: &str) -> Result<MetaKind, String> {
    match s {
        "determinism" => Ok(MetaKind::Determinism),
        "invariant" => Ok(MetaKind::InvariantProgress),
        "confluence" => Ok(MetaKind::Confluence),
        "noninterference" => Ok(MetaKind::NonInterference),
        _ => Err("expected determinism, invariant, confluence or noninterference".to_owned()),
    }
}

fn meta(args: &MetaArgs) -> Result<bool, CliError> {
    let core = elaborate_project_or_path(&args.file)?;
    let cfg = MetaConfig {
        public_tapes: args.public.clone(),
        secret_tapes: args.secret.clone(),
        disclosure: args.disclosure.clone(),
        invariant: args.invariant.clone(),
        final_predicate: args.final_predicate.clone(),
    };
    let proof = emit_meta(&core, &args.machine, args.kind, &cfg)?;
    let is_counterexample = is_counterexample_module(&proof);
    let prelude = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean/kayo-prelude");
    LeanBackend::write_modular_project(&core, &args.out, &prelude)?;
    let suffix = if is_counterexample {
        "Counterexample"
    } else {
        ""
    };
    let path = args
        .out
        .join(format!("{}Meta{:?}{suffix}.lean", args.machine, args.kind));
    std::fs::write(&path, proof)?;
    println!("Wrote {}", path.display());
    let build_ok = if args.audit {
        run(&LeanCommand::Audit {
            dir: args.out.clone(),
        })?
    } else if args.build {
        run(&LeanCommand::Build {
            dir: args.out.clone(),
            heartbeats: false,
        })?
    } else {
        true
    };
    Ok(build_ok && !is_counterexample)
}

/// Operations on a generated Lake package.
#[derive(Debug, clap::Subcommand)]
pub enum LeanCommand {
    /// Generate and optionally audit a machine certification project.
    Certify(crate::certify_cmd::CertifyArgs),
    /// Generate a determinism, invariant, confluence or noninterference proof or counterexample.
    Meta(Box<MetaArgs>),
    /// Emit typed statements and executable `KayoPlausible` checks for unresolved laws.
    Obligations {
        /// Source file or kayo.toml project.
        file: PathBuf,
        /// Directory to create or update.
        #[arg(long)]
        out: PathBuf,
    },
    /// Generate a Lake package, preserving unchanged files.
    Emit {
        /// Source file or kayo.toml project.
        file: PathBuf,
        /// Directory to create or update.
        #[arg(long)]
        out: PathBuf,
    },
    /// Build the project with its pinned toolchain.
    Build {
        /// Lake project directory.
        dir: PathBuf,
        /// Report Lean heartbeats for generated modules.
        #[arg(long)]
        heartbeats: bool,
    },
    /// Check every project declaration and scan sources for forbidden tokens.
    #[command(long_flag = "audit-axioms")]
    Audit {
        /// Lake project directory.
        dir: PathBuf,
    },
    /// Record theorem statements and their definition dependencies.
    #[command(long_flag = "freeze-record")]
    FreezeRecord {
        /// Lake project directory.
        dir: PathBuf,
        /// Fingerprint file to write.
        #[arg(long)]
        out: PathBuf,
    },
    /// Verify theorem statements and their definition dependencies.
    #[command(long_flag = "freeze-check")]
    FreezeCheck {
        /// Lake project directory.
        dir: PathBuf,
        /// Previously recorded fingerprint file.
        #[arg(long)]
        freeze: PathBuf,
    },
}

pub(super) fn run(cmd: &LeanCommand) -> Result<bool, CliError> {
    let dir = match cmd {
        LeanCommand::Certify(args) => return crate::certify_cmd::run(args),
        LeanCommand::Meta(args) => return meta(args),
        LeanCommand::Obligations { file, out } => {
            let core = kayo_dsl::lang::elaborate_project_or_path(file)?;
            let report = kayo_dsl::lang::prove::prove_core_laws_with_z3(&core)?;
            kayo_dsl::lang::backend::lean::obligations::write(&core, &report, out)?;
            println!(
                "Wrote {} pending law(s) in {}",
                report.unknown,
                out.display()
            );
            return Ok(true);
        }
        LeanCommand::Emit { file, out } => {
            let prelude = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean/kayo-prelude");
            let core = elaborate_project_or_path(file)?;
            let count = LeanBackend::write_modular_project(&core, out, &prelude)?;
            println!("Wrote {count} changed files in {}", out.display());
            return Ok(true);
        }
        LeanCommand::Build { dir, .. }
        | LeanCommand::Audit { dir }
        | LeanCommand::FreezeRecord { dir, .. }
        | LeanCommand::FreezeCheck { dir, .. } => dir,
    };
    let mode = match cmd {
        LeanCommand::Build { heartbeats, .. } => Mode::Build(*heartbeats),
        LeanCommand::FreezeRecord { out, .. } => Mode::Record(out),
        LeanCommand::FreezeCheck { freeze, .. } => Mode::Check(freeze),
        _ => Mode::Audit,
    };
    let cache = matches!(mode, Mode::Check(_))
        .then(|| CasArtifactCache::open(dir.join(".lake/kayo-cas")).ok())
        .flatten();
    let start = Instant::now();
    let result = audit::run(dir, mode, cache.as_ref().map(|c| c as &dyn ArtifactCache));
    println!("Lake build took {:.3}s", start.elapsed().as_secs_f64());
    match result {
        Ok(log) => {
            println!("{log}");
            Ok(true)
        }
        Err(e) => {
            eprintln!("{e}");
            Ok(false)
        }
    }
}
