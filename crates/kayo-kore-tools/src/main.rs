#![forbid(unsafe_code)]
//! Dedicated CLI for KORE-in-K corpus maintenance (`transform`, `census`, `corpus-boundary`,
//! `coherence`, `rulings`, `expect`), ejected from the core `kayo` binary.

mod corpus_tools;

use std::path::PathBuf;
use std::process::ExitCode;

use clap::{Parser, Subcommand};
use kayo_kore_corpus::CorpusCommandError;
use thiserror::Error;

use crate::corpus_tools::{
    BoundaryArgs, CoherenceArgs, ExpectArgs, RulingsArgs, run_boundary, run_coherence, run_expect,
    run_kore_census, run_kore_transform, run_rulings,
};

/// Errors returned by `kayo-kore-tools`.
#[derive(Debug, Error)]
pub enum ToolsError {
    /// KORE-in-K corpus command error.
    #[error("{0}")]
    Corpus(#[from] CorpusCommandError),
}

/// Dedicated KORE-in-K corpus maintenance CLI.
#[derive(Debug, Parser)]
#[command(name = "kayo-kore-tools", version, about = "KORE-in-K corpus maintenance tools")]
pub struct Cli {
    /// Emit machine-readable JSON output.
    #[arg(long, global = true)]
    pub json: bool,
    /// Corpus maintenance command to run.
    #[command(subcommand)]
    pub command: ToolsCommand,
}

/// Top-level `kayo-kore-tools` subcommands.
#[derive(Debug, Subcommand)]
pub enum ToolsCommand {
    /// Apply one or all semantics-preserving equivalence transforms to a textual `.kore` definition.
    Transform {
        /// Path to the textual `.kore` definition file.
        file: PathBuf,
        /// Transform to apply (`reprint`, `alpha-rename`, `reorder-sentences`, ..., or `all`).
        #[arg(long, default_value = "all")]
        transform: String,
        /// Deterministic seed controlling transform choices.
        #[arg(long, default_value_t = 0)]
        seed: u64,
    },
    /// Extract a structural feature census from a `.kore` definition file or corpus directory.
    Census {
        /// Path to a textual `.kore` definition file or corpus directory.
        file: PathBuf,
        /// Optional path to a start `.kore` pattern file (single-file mode only).
        #[arg(long)]
        start: Option<PathBuf>,
        /// Optional main module name override for boundary repair extraction.
        #[arg(long)]
        main_module: Option<String>,
    },
    /// Derive KORE-in-K corpus boundary verdicts, owed/ruled indices, and snapshot diffs.
    CorpusBoundary(Box<BoundaryArgs>),
    /// Check KORE-in-K expected-end coherence across control and malformed documents.
    Coherence(Box<CoherenceArgs>),
    /// Validate KORE-in-K ruling catalogues, citations, mutation premises, stamps, and digests.
    Rulings(Box<RulingsArgs>),
    /// Regenerate or check KORE-in-K control `kore-k*.toml` documents.
    Expect(Box<ExpectArgs>),
}

fn dispatch(cmd: &ToolsCommand, json_output: bool) -> Result<(bool, String), ToolsError> {
    match cmd {
        ToolsCommand::Transform {
            file,
            transform,
            seed,
        } => Ok((true, run_kore_transform(file, transform, *seed, json_output)?)),
        ToolsCommand::Census {
            file,
            start,
            main_module,
        } => Ok((
            true,
            run_kore_census(file, start.as_deref(), main_module.as_deref(), json_output)?,
        )),
        ToolsCommand::CorpusBoundary(a) => run_boundary(a, json_output),
        ToolsCommand::Coherence(a) => run_coherence(a, json_output),
        ToolsCommand::Rulings(a) => run_rulings(a, json_output),
        ToolsCommand::Expect(a) => run_expect(a, json_output),
    }
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    match dispatch(&cli.command, cli.json) {
        Ok((clean, output)) => {
            if !output.is_empty() {
                print!("{output}");
                if !output.ends_with('\n') {
                    println!();
                }
            }
            if clean {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }
        Err(err) => {
            eprintln!("error: {err}");
            ExitCode::FAILURE
        }
    }
}
