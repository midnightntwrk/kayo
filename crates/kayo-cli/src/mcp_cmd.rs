#![forbid(unsafe_code)]
//! Slim synchronous JSON-RPC `kayo mcp --stdio` shim over `kayo inspect`.

use clap::Args;
use std::path::PathBuf;

use crate::CliError;

/// Command-line arguments for `kayo mcp`.
#[derive(Debug, Args)]
pub struct McpArgs {
    /// Run MCP over standard input/output (default transport).
    #[arg(long, default_value_t = true)]
    pub stdio: bool,
    /// Optional `.kayo` specification or `kayo.toml` for generic DSL inspection.
    #[arg(long)]
    pub spec: Option<PathBuf>,
    /// Grammar name to select when `--spec` defines multiple `grammar` declarations.
    #[arg(long)]
    pub grammar: Option<String>,
}

/// Runs `kayo mcp --stdio` until stdin closes.
///
/// # Errors
/// Returns [`CliError`] when MCP server execution fails.
pub fn run_mcp(_args: &McpArgs) -> Result<(), CliError> {
    Err(CliError::InvalidArgument(
        "`kayo mcp` is not yet wired (planned for T2.4)".to_owned(),
    ))
}
