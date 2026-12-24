#![forbid(unsafe_code)]
//! `kayo inspect`: 1-shot structured semantic, diagnostic, symbol, hover, blast-radius, and Z3
//! proof inspection for humans and AI agents.

use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;

use clap::Args;
use kayo_dsl::lang::ide::{
    IdeBlastRadius, IdeDiagnostic, IdeHover, IdeLocation, IdeSymbol, WorkspaceEngine,
};
use serde::Serialize;

use crate::CliError;
use crate::lsp_cmd::load_generic_engine;

/// Command-line arguments for `kayo inspect` (dual human/agent query CLI).
#[derive(Debug, Args)]
pub struct InspectArgs {
    /// Target `.kayo` (or user-DSL with `--spec`) source file.
    pub file: PathBuf,
    /// Optional 1-based cursor position `LINE:COL` for hover and go-to-definition queries.
    #[arg(long)]
    pub at: Option<String>,
    /// Include CST outline symbols.
    #[arg(long)]
    pub symbols: bool,
    /// Include live diagnostics (`KY####` + `smashed-line` lints).
    #[arg(long)]
    pub diagnostics: bool,
    /// Compute `DefDigest { I, S, T }` + `reverse_cone` blast radius for a named declaration.
    #[arg(long)]
    pub blast_radius: Option<String>,
    /// Run cached Z3 law proofs and include proof status overlays.
    #[arg(long)]
    pub prove: bool,
    /// Optional `.kayo` specification or `kayo.toml` defining a `grammar` to inspect a user DSL file.
    #[arg(long)]
    pub spec: Option<PathBuf>,
    /// Grammar name to select when `--spec` defines multiple `grammar` declarations.
    #[arg(long)]
    pub grammar: Option<String>,
}

#[derive(Debug, Serialize)]
struct InspectReport {
    file: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    diagnostics: Option<Vec<IdeDiagnostic>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    symbols: Option<Vec<IdeSymbol>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    hover: Option<IdeHover>,
    #[serde(skip_serializing_if = "Option::is_none")]
    definition: Option<IdeLocation>,
    #[serde(skip_serializing_if = "Option::is_none")]
    blast_radius: Option<IdeBlastRadius>,
    #[serde(skip_serializing_if = "Option::is_none")]
    laws: Option<Vec<kayo_dsl::lang::prove::LawProofEntry>>,
}

/// Runs 1-shot `kayo inspect` over a single file and returns `(clean, rendered_output)`.
///
/// # Errors
/// Returns [`CliError`] on invalid arguments, I/O errors, or JSON serialization failure.
pub fn run_inspect(args: &InspectArgs, json_output: bool) -> Result<(bool, String), CliError> {
    let src = fs::read_to_string(&args.file)?;
    let uri = format!("file://{}", args.file.display());
    let show_all = !args.symbols
        && !args.diagnostics
        && args.at.is_none()
        && args.blast_radius.is_none()
        && !args.prove;

    if let Some(mut generic) = load_generic_engine(args.spec.as_deref(), args.grammar.as_deref())? {
        let diags = generic.update_document(&uri, src);
        let syms = generic.document_symbols(&uri);
        let clean = diags.is_empty();
        let report = InspectReport {
            file: args.file.display().to_string(),
            diagnostics: (args.diagnostics || show_all).then_some(diags),
            symbols: (args.symbols || show_all).then_some(syms),
            hover: None,
            definition: None,
            blast_radius: None,
            laws: None,
        };
        return render_inspect_report(&report, clean, json_output);
    }

    let mut engine = WorkspaceEngine::new();
    let snap = engine.update_document(&uri, src);
    let diags = snap.diagnostics.clone();
    let syms = snap.symbols.clone();
    let clean = !diags
        .iter()
        .any(|d| d.severity == kayo_dsl::lang::ide::IdeSeverity::Error);

    let (hover, definition) = if let Some(at) = &args.at {
        let (line, col) = parse_line_col(at)?;
        (
            engine.hover(&uri, line, col, args.prove, None),
            engine.goto_definition(&uri, line, col),
        )
    } else {
        (None, None)
    };
    let blast_radius = args
        .blast_radius
        .as_deref()
        .and_then(|decl| engine.blast_radius_of(&uri, decl));
    let laws = args.prove.then(|| engine.prove_laws(&uri, None));

    let report = InspectReport {
        file: args.file.display().to_string(),
        diagnostics: (args.diagnostics || show_all).then_some(diags),
        symbols: (args.symbols || show_all).then_some(syms),
        hover,
        definition,
        blast_radius,
        laws,
    };
    render_inspect_report(&report, clean, json_output)
}

fn parse_line_col(spec: &str) -> Result<(u32, u32), CliError> {
    let Some((l, c)) = spec.split_once(':') else {
        return Err(CliError::InvalidArgument(format!(
            "`--at` must be `LINE:COL`, got `{spec}`"
        )));
    };
    let line = l
        .parse::<u32>()
        .map_err(|_| CliError::InvalidArgument(format!("invalid line `{l}` in `--at`")))?;
    let col = c
        .parse::<u32>()
        .map_err(|_| CliError::InvalidArgument(format!("invalid col `{c}` in `--at`")))?;
    Ok((line, col))
}

fn render_inspect_report(
    report: &InspectReport,
    clean: bool,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    if json_output {
        let mut out = serde_json::to_string_pretty(report)
            .map_err(|e| CliError::InvalidArgument(format!("inspect JSON: {e}")))?;
        out.push('\n');
        return Ok((clean, out));
    }
    let mut out = String::new();
    let _ = writeln!(out, "inspect: {}", report.file);
    if let Some(diags) = &report.diagnostics {
        let _ = writeln!(out, "diagnostics ({}):", diags.len());
        for d in diags {
            let code = d.code.as_deref().unwrap_or("diag");
            let _ = writeln!(
                out,
                "  {}:{}: [{code}] {}",
                d.range.start_line, d.range.start_col, d.message
            );
        }
    }
    if let Some(syms) = &report.symbols {
        let _ = writeln!(out, "symbols ({}):", syms.len());
        for s in syms {
            let _ = writeln!(
                out,
                "  {} {} ({}:{})",
                s.kind, s.name, s.range.start_line, s.range.start_col
            );
        }
    }
    if let Some(hov) = &report.hover {
        let _ = writeln!(out, "hover:\n{}", hov.markdown);
    }
    if let Some(def) = &report.definition {
        let _ = writeln!(
            out,
            "definition: {} {} at {}:{}:{}",
            def.kind, def.name, def.uri, def.range.start_line, def.range.start_col
        );
    }
    if let Some(br) = &report.blast_radius {
        let _ = writeln!(
            out,
            "blast_radius({}): I={} S={} T={} reverse_cone=[{}]",
            br.decl,
            &br.interface_digest[..12.min(br.interface_digest.len())],
            &br.semantic_digest[..12.min(br.semantic_digest.len())],
            &br.transitive_digest[..12.min(br.transitive_digest.len())],
            br.reverse_cone.join(", ")
        );
    }
    if let Some(laws) = &report.laws {
        let _ = writeln!(out, "laws ({}):", laws.len());
        for l in laws {
            let _ = writeln!(out, "  {}: {:?}", l.name, l.status);
        }
    }
    Ok((clean, out))
}
