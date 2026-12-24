//! Stateful `kayo fuzz` and `kayo hillclimb promote` CLI entrypoints.

use clap::Args;

use crate::CliError;

/// Arguments for `kayo fuzz`.
#[derive(Debug, Args)]
pub struct FuzzArgs {
    /// Path to a `.kayo` spec or `hillclimb.toml` manifest.
    pub target: std::path::PathBuf,
}

/// Executes `kayo fuzz`.
///
/// # Errors
/// Returns [`CliError`] on invalid target or runtime error.
pub fn run(_args: &FuzzArgs, _json: bool) -> Result<(bool, String), CliError> {
    Err(CliError::InvalidArgument(
        "kayo fuzz implementation lands in T10b".to_owned(),
    ))
}
