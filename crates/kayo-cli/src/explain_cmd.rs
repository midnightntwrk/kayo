#![forbid(unsafe_code)]
//! `kayo explain` subcommand backed by the compiler-owned diagnostic registry
//! (with optional verified corpus example lookup from a `hillclimb.toml` manifest).

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use clap::{Args, ValueEnum};
use kayo_dsl::lang::audit::load_flow_audit_metadata;
use kayo_dsl::lang::compare::parse_refusal;
use kayo_dsl::lang::diagnostics::{
    DiagnosticCategory, DiagnosticDoc, DiagnosticPhase, all_diagnostics, lookup_diagnostic,
    suggest_similar_codes,
};
use kayo_dsl::lang::flow::{KayoFlowManifest, resolve_hillclimb_manifest};
use serde::Serialize;

use crate::CliError;

/// Optional phase filter for `kayo explain --list`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum ExplainPhaseFilter {
    /// Static compile-time / elaboration refusals.
    Static,
    /// Dynamic runtime refusals.
    Runtime,
}

impl ExplainPhaseFilter {
    const fn matches(self, phase: DiagnosticPhase) -> bool {
        matches!(
            (self, phase),
            (Self::Static, DiagnosticPhase::Static) | (Self::Runtime, DiagnosticPhase::Runtime)
        )
    }
}

/// Command-line arguments for `kayo explain`.
#[derive(Debug, Args)]
pub struct ExplainArgs {
    /// Canonical diagnostic refusal code (e.g. `readonly-tape-mutation`). Omit or pass `--list` to list all codes.
    pub code: Option<String>,
    /// List all compiler-registered diagnostic codes grouped by phase and category.
    #[arg(long)]
    pub list: bool,
    /// Filter `--list` output to `static` or `runtime` diagnostics.
    #[arg(long, value_enum)]
    pub phase: Option<ExplainPhaseFilter>,
    /// Optional `hillclimb.toml` manifest or project directory from which to attach verified corpus examples.
    #[arg(long)]
    pub manifest: Option<PathBuf>,
}

#[derive(Debug, Clone, Serialize)]
struct CorpusExample {
    case_id: String,
    file: String,
    expect: String,
    source: String,
}

#[derive(Debug, Serialize)]
struct ExplainPayload {
    code: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    phase: Option<DiagnosticPhase>,
    #[serde(skip_serializing_if = "Option::is_none")]
    category: Option<DiagnosticCategory>,
    #[serde(skip_serializing_if = "Option::is_none")]
    summary: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    explanation: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    how_to_fix: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    manifest: Option<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    examples: Vec<CorpusExample>,
}

#[derive(Debug, Serialize)]
struct ListPayload {
    count: usize,
    diagnostics: Vec<&'static DiagnosticDoc>,
}

/// Execute `kayo explain`.
///
/// # Errors
///
/// Returns [`CliError`] if the requested code is unknown or a provided `--manifest` cannot be read.
pub fn run(args: &ExplainArgs, json_output: bool) -> Result<(bool, String), CliError> {
    if args.list || args.code.is_none() {
        return render_list(args.phase, json_output);
    }

    let raw_code = args.code.as_deref().unwrap_or_default().trim();
    let code = parse_refusal(raw_code).map_or(raw_code, |(code, _)| code);
    let doc = lookup_diagnostic(code);

    let (manifest_display, examples, obligation_desc) = match &args.manifest {
        Some(target) => {
            let resolved = resolve_hillclimb_manifest(target);
            let (examples, desc) = load_manifest_examples(&resolved, code)?;
            (Some(resolved.display().to_string()), examples, desc)
        }
        None => (None, Vec::new(), None),
    };

    if doc.is_none() && examples.is_empty() && obligation_desc.is_none() {
        let suggestions = suggest_similar_codes(code);
        let hint = if suggestions.is_empty() {
            "run `kayo explain --list` to see all registered diagnostic codes".to_owned()
        } else {
            format!(
                "did you mean {}? (run `kayo explain --list` to see all codes)",
                suggestions
                    .iter()
                    .map(|s| format!("`{s}`"))
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        };
        return Err(CliError::InvalidArgument(format!(
            "unknown diagnostic code `{code}`; {hint}"
        )));
    }

    let payload = ExplainPayload {
        code: code.to_owned(),
        phase: doc.map(|d| d.phase),
        category: doc.map(|d| d.category),
        summary: doc.map(|d| d.summary.to_owned()).or(obligation_desc),
        explanation: doc.map(|d| d.explanation.to_owned()),
        how_to_fix: doc.map(|d| d.how_to_fix.to_owned()),
        manifest: manifest_display,
        examples,
    };

    if json_output {
        let mut out = serde_json::to_string_pretty(&payload)?;
        out.push('\n');
        return Ok((true, out));
    }

    Ok((true, format_explain_text(&payload)))
}

fn render_list(
    phase_filter: Option<ExplainPhaseFilter>,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let entries: Vec<&'static DiagnosticDoc> = all_diagnostics()
        .iter()
        .filter(|doc| phase_filter.is_none_or(|f| f.matches(doc.phase)))
        .collect();

    if json_output {
        let payload = ListPayload {
            count: entries.len(),
            diagnostics: entries,
        };
        let mut out = serde_json::to_string_pretty(&payload)?;
        out.push('\n');
        return Ok((true, out));
    }

    let mut grouped: BTreeMap<(DiagnosticPhase, DiagnosticCategory), Vec<&'static DiagnosticDoc>> =
        BTreeMap::new();
    for doc in &entries {
        grouped
            .entry((doc.phase, doc.category))
            .or_default()
            .push(*doc);
    }

    let mut out = String::new();
    let _ = writeln!(out, "Kayo diagnostic codes ({} total):", entries.len());
    for ((phase, category), docs) in grouped {
        let _ = writeln!(out, "\n[{}] {}", phase.as_str(), category.label());
        for doc in docs {
            let _ = writeln!(out, "  {:<38} {}", doc.code, doc.summary);
        }
    }
    let _ = writeln!(
        out,
        "\nRun `kayo explain <code>` for details (or `--manifest <hillclimb.toml>` to include corpus examples)."
    );
    Ok((true, out))
}

fn load_manifest_examples(
    manifest_path: &Path,
    code: &str,
) -> Result<(Vec<CorpusExample>, Option<String>), CliError> {
    let manifest = KayoFlowManifest::load(manifest_path)?;
    let meta = load_flow_audit_metadata(manifest_path)?;
    let base_dir = manifest_path.parent().unwrap_or_else(|| Path::new("."));
    let expected_tag = format!("refused:{code}");

    let obligation_desc = meta
        .obligation
        .iter()
        .find(|ob| ob.refusals.iter().any(|r| r == code) && !ob.description.trim().is_empty())
        .map(|ob| ob.description.clone());

    let mut examples = Vec::new();
    for prog in &manifest.program {
        let abs = base_dir.join(&prog.file);
        let matches = if let Some(exp) = prog.expect.as_deref() {
            parse_refusal(exp).is_some_and(|(c, _)| c == code)
        } else if abs
            .extension()
            .is_some_and(|e| e.eq_ignore_ascii_case("kayo"))
            && prog.id.contains("refuse")
        {
            kayo_dsl::lang::load_and_elaborate_with_overrides(&abs, &BTreeMap::new())
                .err()
                .and_then(|e| e.refusal_code())
                == Some(code)
        } else {
            false
        };
        if !matches {
            continue;
        }
        let source = fs::read_to_string(&abs).unwrap_or_default();
        examples.push(CorpusExample {
            case_id: prog.id.clone(),
            file: prog.file.display().to_string(),
            expect: prog
                .expect
                .clone()
                .unwrap_or_else(|| expected_tag.clone()),
            source,
        });
    }

    Ok((examples, obligation_desc))
}

fn format_explain_text(p: &ExplainPayload) -> String {
    let mut out = String::new();
    let _ = write!(out, "{}", p.code);
    if let (Some(phase), Some(cat)) = (p.phase, p.category) {
        let _ = write!(out, "  [{}, {}]", phase.as_str(), cat.label());
    }
    out.push('\n');
    if let Some(summary) = &p.summary {
        let _ = writeln!(out, "  {summary}");
    }
    if let Some(explanation) = &p.explanation {
        let _ = writeln!(out, "\nExplanation:\n  {explanation}");
    }
    if let Some(how_to_fix) = &p.how_to_fix {
        let _ = writeln!(out, "\nHow to fix:\n  {how_to_fix}");
    }
    if !p.examples.is_empty() {
        let header = p
            .manifest
            .as_deref()
            .map_or("Corpus examples:", |m| m);
        let _ = writeln!(out, "\nVerified corpus examples ({header}):");
        for ex in p.examples.iter().take(3) {
            let _ = writeln!(out, "  -- {} ({}, expect `{}`)", ex.case_id, ex.file, ex.expect);
            for line in ex.source.lines() {
                let _ = writeln!(out, "     | {line}");
            }
        }
        if p.examples.len() > 3 {
            let _ = writeln!(
                out,
                "  ... and {} more matching corpus case(s)",
                p.examples.len() - 3
            );
        }
    }
    out
}
