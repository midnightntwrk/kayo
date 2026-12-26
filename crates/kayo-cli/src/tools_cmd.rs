#![forbid(unsafe_code)]
//! `kayo tools`: discover and invoke `[tools]` effect handler machines across `CoreEval`,
//! Native, and Wasmtime WebAssembly Component backends.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use clap::{Args, Subcommand, ValueEnum};
use kayo_dsl::lang::core_eval::NormativeLimits;
use kayo_lang_verify::lang::tool_judges::{
    ToolJudgeConfig, ToolJudgeReport, format_judge_failure_summary, judge_discovered_handler,
};
use kayo_lang_verify::lang::tool_provider::{
    ToolBackendSupport, ToolHandlerDescriptorJson, ToolSandbox, call_tool_rule,
    describe_tool_handlers,
};
use kayo_lang_verify::lang::tool_registry::{
    DiscoveredToolHandler, discover_project_tools, select_handler_for_effect,
};
use kayo_lang_verify::lang::tool_verify::{
    DEFAULT_VERIFY_CASES, ToolEvidenceBadge, ToolVerifyBackend, ToolVerifyConfig, ToolVerifyReport,
    verify_project_tools,
};
use serde::Serialize;
use serde_json::Value as JsonValue;

use crate::CliError;
use crate::inspect_cmd::read_bounded_utf8;

/// Execution sandbox backend selector for `kayo tools call`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, ValueEnum)]
pub enum ToolSandboxArg {
    /// Prefer compiled Native execution for eligible stateless rules, else `CoreEval`.
    #[default]
    Auto,
    /// Direct `CoreEval` execution (supports both stateless and stateful handlers).
    Core,
    /// Strict compiled Native execution (refuses stateful or `span_of` rules).
    Native,
    /// Strict Wasmtime WebAssembly Component execution (refuses stateful or `span_of` rules).
    Wasm,
}

impl From<ToolSandboxArg> for ToolSandbox {
    fn from(value: ToolSandboxArg) -> Self {
        match value {
            ToolSandboxArg::Auto => Self::Auto,
            ToolSandboxArg::Core => Self::Core,
            ToolSandboxArg::Native => Self::Native,
            ToolSandboxArg::Wasm => Self::Wasm,
        }
    }
}

/// Verification backend selector for `kayo tools verify`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum ToolVerifyBackendArg {
    /// Core-IR verification (`Z3` proof + `CoreEval` property fuzzing).
    Core,
    /// Compiled Native property fuzzing.
    Native,
    /// Sandboxed Wasmtime WebAssembly Component property fuzzing.
    Wasm,
}

impl From<ToolVerifyBackendArg> for ToolVerifyBackend {
    fn from(value: ToolVerifyBackendArg) -> Self {
        match value {
            ToolVerifyBackendArg::Core => Self::Core,
            ToolVerifyBackendArg::Native => Self::Native,
            ToolVerifyBackendArg::Wasm => Self::Wasm,
        }
    }
}

/// Command-line arguments for `kayo tools`.
#[derive(Debug, Clone, Args)]
pub struct ToolsArgs {
    /// Tool provider operation to perform (`list`, `call`, or `verify`).
    #[command(subcommand)]
    pub action: ToolsAction,
}

/// Subverbs for `kayo tools`.
#[derive(Debug, Clone, Subcommand)]
pub enum ToolsAction {
    /// Discover and list `pub machine : Eff` tool handlers across `[tools]` entries.
    List {
        /// Path to a `kayo.toml` manifest or project directory.
        #[arg(long)]
        spec: PathBuf,
        /// Optional `[tools]` entry key to inspect exclusively.
        #[arg(long)]
        tool: Option<String>,
    },
    /// Invoke a rule on a discovered `[tools]` handler machine.
    Call {
        /// Path to a `kayo.toml` manifest or project directory.
        #[arg(long)]
        spec: PathBuf,
        /// Optional `[tools]` entry key to restrict discovery to.
        #[arg(long)]
        tool: Option<String>,
        /// Explicit handler name (`<Handler>` or `<tool>::<Handler>`).
        #[arg(long)]
        handler: Option<String>,
        /// Target effect name (`<Eff>` or `<package>::<Eff>`).
        #[arg(long)]
        effect: Option<String>,
        /// Rule name to invoke on the selected handler.
        #[arg(long)]
        rule: String,
        /// Positional JSON arguments (`@file.json` to read from file, or inline JSON array/value).
        #[arg(long)]
        args: Option<String>,
        /// Optional initial tape values for stateful handlers (`@file.json` or inline JSON object).
        #[arg(long)]
        tapes: Option<String>,
        /// Execution sandbox backend (`auto`, `core`, `native`, or `wasm`).
        #[arg(long, value_enum, default_value_t = ToolSandboxArg::Auto)]
        sandbox: ToolSandboxArg,
    },
    /// Verify effect contract laws and automatic vacuity mutants for discovered `[tools]` handlers.
    Verify {
        /// Path to a `kayo.toml` manifest or project directory.
        #[arg(long)]
        spec: PathBuf,
        /// Optional `[tools]` entry key to restrict verification to.
        #[arg(long)]
        tool: Option<String>,
        /// Optional explicit handler name (`<Handler>` or `<tool>::<Handler>`).
        #[arg(long)]
        handler: Option<String>,
        /// Comma-separated backends to verify (`core,native,wasm`).
        #[arg(long, value_delimiter = ',', value_enum)]
        backends: Option<Vec<ToolVerifyBackendArg>>,
        /// Number of generated property-fuzzing cases per quantified law.
        #[arg(long, default_value_t = DEFAULT_VERIFY_CASES)]
        cases: usize,
    },
}

#[derive(Debug, Serialize)]
struct ToolsListReport {
    schema: &'static str,
    spec: String,
    handlers: Vec<ToolHandlerDescriptorJson>,
}

#[derive(Debug, Serialize)]
struct ToolsCallReport {
    schema: &'static str,
    tool: String,
    handler: String,
    rule: String,
    backend: String,
    result: JsonValue,
    #[serde(skip_serializing_if = "Option::is_none")]
    next_tapes: Option<JsonValue>,
}

#[derive(Debug, Serialize)]
struct ToolsVerifyCliReport {
    schema: &'static str,
    spec: String,
    passed: bool,
    laws_passed: bool,
    judges_passed: bool,
    total_laws: usize,
    passed_laws: usize,
    refuted_laws: usize,
    vacuity_mutants_killed: usize,
    vacuity_mutants_total: usize,
    handlers: Vec<kayo_lang_verify::lang::tool_verify::ToolHandlerVerifyReport>,
    judges: Vec<ToolJudgeReport>,
}

fn render_json<T: Serialize>(value: &T) -> Result<String, CliError> {
    let mut text = serde_json::to_string_pretty(value)?;
    text.push('\n');
    Ok(text)
}

fn parse_json_arg(raw: &str, flag_name: &str) -> Result<JsonValue, CliError> {
    if let Some(path_str) = raw.strip_prefix('@') {
        if path_str.is_empty() {
            return Err(CliError::InvalidArgument(format!(
                "`{flag_name}` file reference `@` is missing a path"
            )));
        }
        let content = read_bounded_utf8(Path::new(path_str))?;
        serde_json::from_str(&content).map_err(|err| {
            CliError::InvalidArgument(format!(
                "invalid JSON in `{flag_name}` file `{path_str}`: {err}"
            ))
        })
    } else {
        serde_json::from_str(raw).map_err(|err| {
            CliError::InvalidArgument(format!("invalid JSON for `{flag_name}`: {err}"))
        })
    }
}

fn resolve_handler_for_call<'a>(
    handlers: &'a [DiscoveredToolHandler],
    handler_name: Option<&str>,
    effect_name: Option<&str>,
) -> Result<&'a DiscoveredToolHandler, CliError> {
    if let Some(effect) = effect_name {
        return select_handler_for_effect(handlers, effect, handler_name)
            .map_err(|err| CliError::InvalidArgument(err.to_string()));
    }
    let Some(explicit) = handler_name else {
        return Err(CliError::InvalidArgument(
            "`kayo tools call` requires `--handler <Name>` or `--effect <EffName>`".to_owned(),
        ));
    };
    let matches: Vec<&'a DiscoveredToolHandler> = handlers
        .iter()
        .filter(|h| {
            let source_name = h.core.decl_modules.source_name(&h.info.handler);
            h.info.handler == explicit
                || source_name == explicit
                || h.qualified_name() == explicit
                || format!("{}::{source_name}", h.info.tool) == explicit
        })
        .collect();
    match matches.as_slice() {
        [] => {
            let available: Vec<String> = handlers.iter().map(DiscoveredToolHandler::qualified_name).collect();
            let suffix = if available.is_empty() {
                " (no tool handlers discovered)".to_owned()
            } else {
                format!("; available handlers: {}", available.join(", "))
            };
            Err(CliError::InvalidArgument(format!(
                "no tool handler `{explicit}` was found{suffix}"
            )))
        }
        [only] => Ok(only),
        many => {
            let candidates: Vec<String> = many.iter().map(|h| h.qualified_name()).collect();
            Err(CliError::InvalidArgument(format!(
                "multiple tool handlers match `{explicit}` ({}); specify `--tool <name>` or `<tool>::<Handler>`",
                candidates.join(", ")
            )))
        }
    }
}

fn format_backends_short(backends: ToolBackendSupport) -> String {
    let mut labels = Vec::with_capacity(3);
    if backends.core {
        labels.push("core");
    }
    if backends.native {
        labels.push("native");
    }
    if backends.wasm {
        labels.push("wasm");
    }
    labels.join(",")
}

fn render_list_table(spec: &Path, handlers: &[ToolHandlerDescriptorJson]) -> String {
    if handlers.is_empty() {
        return format!("no tool handlers discovered in `{}`\n", spec.display());
    }
    let mut out = String::new();
    let _ = writeln!(
        out,
        "{:<16} {:<24} {:<10} {:<28} RULES",
        "TOOL", "HANDLER", "KIND", "EFFECTS"
    );
    for h in handlers {
        let kind = if h.stateless { "stateless" } else { "stateful" };
        let effects: String = h
            .effects
            .iter()
            .map(|e| format!("{}::{}", e.package, e.effect))
            .collect::<Vec<_>>()
            .join(", ");
        let rules: String = h
            .rules
            .iter()
            .map(|r| format!("{} [{}]", r.name, format_backends_short(r.backends)))
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(
            out,
            "{:<16} {:<24} {:<10} {:<28} {rules}",
            h.tool, h.handler, kind, effects
        );
    }
    out
}

fn run_list(spec: &Path, tool: Option<&str>, json_output: bool) -> Result<(bool, String), CliError> {
    let handlers = describe_tool_handlers(spec, tool)?;
    if json_output {
        let report = ToolsListReport {
            schema: "kayo-tools-list/1",
            spec: spec.display().to_string(),
            handlers,
        };
        return Ok((true, render_json(&report)?));
    }
    Ok((true, render_list_table(spec, &handlers)))
}

#[expect(
    clippy::too_many_arguments,
    reason = "maps `kayo tools call` CLI arguments directly to handler discovery and dispatch"
)]
fn run_call(
    spec: &Path,
    tool: Option<&str>,
    handler_name: Option<&str>,
    effect_name: Option<&str>,
    rule_name: &str,
    raw_args: Option<&str>,
    raw_tapes: Option<&str>,
    sandbox: ToolSandboxArg,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    if handler_name.is_none() && effect_name.is_none() {
        return Err(CliError::InvalidArgument(
            "`kayo tools call` requires `--handler <Name>` or `--effect <EffName>`".to_owned(),
        ));
    }
    let args_json = match raw_args {
        Some(raw) => parse_json_arg(raw, "--args")?,
        None => JsonValue::Array(Vec::new()),
    };
    let tapes_json = match raw_tapes {
        Some(raw) => Some(parse_json_arg(raw, "--tapes")?),
        None => None,
    };
    let handlers = discover_project_tools(spec, tool)?;
    let selected = resolve_handler_for_call(&handlers, handler_name, effect_name)?;
    let outcome = call_tool_rule(
        selected,
        rule_name,
        &args_json,
        tapes_json.as_ref(),
        sandbox.into(),
        NormativeLimits::DEFAULT,
    )?;

    if json_output {
        let report = ToolsCallReport {
            schema: "kayo-tools-call/1",
            tool: selected.info.tool.clone(),
            handler: selected.info.handler.clone(),
            rule: rule_name.to_owned(),
            backend: outcome.backend,
            result: outcome.result,
            next_tapes: outcome.next_tapes,
        };
        return Ok((true, render_json(&report)?));
    }

    let mut out = String::new();
    let _ = writeln!(
        out,
        "{}::{} ({})",
        selected.info.handler, rule_name, outcome.backend
    );
    let _ = writeln!(out, "result: {}", outcome.result);
    if let Some(next_tapes) = &outcome.next_tapes {
        let _ = writeln!(out, "next_tapes: {next_tapes}");
    }
    Ok((true, out))
}

fn render_verify_table(
    report: &ToolVerifyReport,
    judges: &[ToolJudgeReport],
    backends: &[ToolVerifyBackend],
) -> String {
    if report.handlers.is_empty() && judges.is_empty() {
        return format!("no tool handlers discovered in `{}`\n", report.spec);
    }
    let mut out = String::new();
    let backend_cols: Vec<&str> = backends.iter().map(|b| b.as_str()).collect();
    let mut header = format!(
        "{:<6} {:<20} {:<18} {:<20}",
        "STATUS", "HANDLER", "EFFECT", "LAW"
    );
    for b in &backend_cols {
        let _ = write!(header, " {:<12}", b.to_ascii_uppercase());
    }
    out.push_str(&header);
    out.push('\n');

    for h in &report.handlers {
        for row in &h.laws {
            let status = if row.passed { "[PASS]" } else { "[FAIL]" };
            let _ = write!(
                out,
                "{:<6} {:<20} {:<18} {:<20}",
                status, row.handler, row.effect, row.law
            );
            for b in &backend_cols {
                let cell = row
                    .backends
                    .get(*b)
                    .map_or_else(|| "-".to_owned(), ToolEvidenceBadge::short_label);
                let _ = write!(out, " {cell:<12}");
            }
            out.push('\n');
            if let Some(cex) = &row.counterexample {
                let _ = writeln!(out, "       counterexample: {cex}");
            }
        }
        let _ = writeln!(
            out,
            "vacuity_mutants_killed ({}): {}/{}",
            h.handler, h.vacuity_mutants_killed, h.vacuity_mutants_total
        );
        if !h.surviving_mutants.is_empty() {
            let _ = writeln!(
                out,
                "  surviving_mutants: {}",
                h.surviving_mutants.join(", ")
            );
        }
    }
    for j in judges {
        let tag = if j.passed { "[PASS]" } else { "[FAIL]" };
        let passed_checks = j.checks.iter().filter(|c| c.passed).count();
        let _ = writeln!(
            out,
            "{tag} judge {} ({}): {}/{} checks passed",
            j.handler,
            j.judge,
            passed_checks,
            j.checks.len()
        );
        if !j.passed {
            let _ = writeln!(out, "       {}", format_judge_failure_summary(j));
        }
    }
    let judges_passed = judges.iter().all(|j| j.passed);
    let overall_passed = report.passed && judges_passed;
    let summary_tag = if overall_passed { "[PASS]" } else { "[FAIL]" };
    let _ = writeln!(
        out,
        "{summary_tag} laws: {}/{} passed ({} refuted) | vacuity_mutants_killed: {}/{} | judges: {}/{} passed",
        report.passed_laws,
        report.total_laws,
        report.refuted_laws,
        report.vacuity_mutants_killed,
        report.vacuity_mutants_total,
        judges.iter().filter(|j| j.passed).count(),
        judges.len()
    );
    out
}

fn handler_matches_filter(h: &DiscoveredToolHandler, filter: &str) -> bool {
    let source_name = h.core.decl_modules.source_name(&h.info.handler);
    h.info.handler == filter
        || source_name == filter
        || h.qualified_name() == filter
        || format!("{}::{source_name}", h.info.tool) == filter
}

fn run_verify(
    spec: &Path,
    tool: Option<&str>,
    handler: Option<&str>,
    backends: Option<&[ToolVerifyBackendArg]>,
    cases: usize,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let selected_backends: Vec<ToolVerifyBackend> = match backends {
        Some(list) if !list.is_empty() => {
            let mut dedup = Vec::with_capacity(list.len());
            for item in list {
                let b: ToolVerifyBackend = (*item).into();
                if !dedup.contains(&b) {
                    dedup.push(b);
                }
            }
            dedup
        }
        _ => ToolVerifyBackend::ALL.to_vec(),
    };
    let config = ToolVerifyConfig {
        backends: selected_backends.clone(),
        cases: cases.max(1),
        limits: NormativeLimits::DEFAULT,
        run_vacuity_mutants: true,
    };
    let report = verify_project_tools(spec, tool, handler, &config)?;
    let judge_cfg = ToolJudgeConfig {
        backends: selected_backends.clone(),
        ..ToolJudgeConfig::default()
    }
    .with_project_trusted_grammars(spec);
    let discovered = discover_project_tools(spec, tool)?;
    let mut judges = Vec::new();
    for h in &discovered {
        if handler.is_some_and(|filter| !handler_matches_filter(h, filter)) {
            continue;
        }
        judges.extend(judge_discovered_handler(h, &judge_cfg)?);
    }
    let judges_passed = judges.iter().all(|j| j.passed);
    let overall_passed = report.passed && judges_passed;
    if json_output {
        let cli_report = ToolsVerifyCliReport {
            schema: "kayo-tools-verify/1",
            spec: report.spec,
            passed: overall_passed,
            laws_passed: report.passed,
            judges_passed,
            total_laws: report.total_laws,
            passed_laws: report.passed_laws,
            refuted_laws: report.refuted_laws,
            vacuity_mutants_killed: report.vacuity_mutants_killed,
            vacuity_mutants_total: report.vacuity_mutants_total,
            handlers: report.handlers,
            judges,
        };
        return Ok((overall_passed, render_json(&cli_report)?));
    }
    Ok((
        overall_passed,
        render_verify_table(&report, &judges, &selected_backends),
    ))
}

/// Runs `kayo tools` (`list`, `call`, or `verify`) and returns `(clean_exit, rendered_output)`.
///
/// # Errors
///
/// Returns [`CliError`] on invalid CLI flags, JSON parsing failures, ambiguous/missing handlers,
/// strict sandbox refusals, or tool evaluation failures.
pub fn run(args: &ToolsArgs, json_output: bool) -> Result<(bool, String), CliError> {
    match &args.action {
        ToolsAction::List { spec, tool } => run_list(spec, tool.as_deref(), json_output),
        ToolsAction::Call {
            spec,
            tool,
            handler,
            effect,
            rule,
            args: raw_args,
            tapes,
            sandbox,
        } => run_call(
            spec,
            tool.as_deref(),
            handler.as_deref(),
            effect.as_deref(),
            rule,
            raw_args.as_deref(),
            tapes.as_deref(),
            *sandbox,
            json_output,
        ),
        ToolsAction::Verify {
            spec,
            tool,
            handler,
            backends,
            cases,
        } => run_verify(
            spec,
            tool.as_deref(),
            handler.as_deref(),
            backends.as_deref(),
            *cases,
            json_output,
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Cli, Command};
    use clap::Parser as _;
    use serde_json::json;

    const AUDIT_TOOL_SRC: &str = r#"
pub effect Audit {
    fn audit(label: Str, count: U64) -> Str;
    fn check_span(src: Str) -> U64;
    law det: forall l: Str, c: U64. audit(l, c) == audit(l, c);
}

fn do_audit(label: Str, count: U64) -> Str {
    if count == 0 {
        Str::concat(label, ":empty")
    } else {
        Str::concat(label, ":ok")
    }
}

fn do_span(src: Str) -> U64 {
    let sp = span_of(src);
    sp.start
}

pub machine ToyAudit : Audit {
    rule audit = do_audit;
    rule check_span = do_span;
}

machine SecretAudit : Audit {
    rule audit = do_audit;
    rule check_span = do_span;
}
"#;

    const COUNTER_TOOL_SRC: &str = r"
pub effect Counter {
    fn bump(delta: U64) -> U64;
}

pub machine StatefulCounter : Counter {
    tapes { count: U64 }
    rule bump(delta: U64) -> U64 { count: c => c + delta } where { c + delta }
}
";

    const WORLD1_MAIN_SRC: &str = r"
pub effect World1Eff {
    fn ping(x: U64) -> U64;
}
fn id_u64(x: U64) -> U64 { x }
pub machine World1Machine : World1Eff {
    rule ping = id_u64;
}
";

    fn write_cli_fixture() -> tempfile::TempDir {
        let dir = tempfile::tempdir().expect("tempdir");
        std::fs::create_dir_all(dir.path().join("src")).expect("mkdir src");
        std::fs::create_dir_all(dir.path().join("tools")).expect("mkdir tools");
        std::fs::write(
            dir.path().join("kayo.toml"),
            "[package]\nname = \"tools-cli-demo\"\nversion = \"0.2.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\naudit = \"tools/audit.kayo\"\ncounter = \"tools/counter.kayo\"\n",
        )
        .expect("write kayo.toml");
        std::fs::write(dir.path().join("src/main.kayo"), WORLD1_MAIN_SRC)
            .expect("write src/main.kayo");
        std::fs::write(dir.path().join("tools/audit.kayo"), AUDIT_TOOL_SRC)
            .expect("write tools/audit.kayo");
        std::fs::write(dir.path().join("tools/counter.kayo"), COUNTER_TOOL_SRC)
            .expect("write tools/counter.kayo");
        dir
    }

    fn parse_and_run(argv: &[&str]) -> Result<(bool, String), CliError> {
        let mut full = Vec::with_capacity(argv.len() + 1);
        if let Some((first, rest)) = argv.split_first() {
            full.push(*first);
            if rest.first() == Some(&"tools") {
                full.push("inspect");
            }
            full.extend_from_slice(rest);
        }
        let cli = Cli::try_parse_from(&full).expect("parse cli argv");
        let Command::Inspect(inspect_args) = cli.command else {
            panic!("expected Command::Inspect");
        };
        let Some(crate::inspect_cmd::InspectSubcommand::Tools(tool_args)) =
            inspect_args.subcommand
        else {
            panic!("expected InspectSubcommand::Tools");
        };
        run(&tool_args, cli.json)
    }

    #[test]
    fn tools_list_json_and_table_hide_private_and_world1_and_report_digests_and_backends() {
        let dir = write_cli_fixture();
        let spec = dir.path().to_str().expect("utf8 path");

        let (ok, rendered) =
            parse_and_run(&["kayo", "tools", "list", "--spec", spec, "--json"]).expect("tools list");
        assert!(ok);
        let parsed: JsonValue = serde_json::from_str(&rendered).expect("valid JSON");
        let handlers = parsed["handlers"].as_array().expect("handlers array");
        let names: Vec<&str> = handlers
            .iter()
            .filter_map(|h| h["handler"].as_str())
            .collect();
        assert_eq!(names, vec!["ToyAudit", "StatefulCounter"]);

        let toy = &handlers[0];
        assert_eq!(toy["tool"], json!("audit"));
        assert_eq!(toy["stateless"], json!(true));
        let eff = &toy["effects"][0];
        assert_eq!(eff["package"], json!("tools-cli-demo"));
        assert_eq!(eff["version"], json!("0.2.0"));
        assert_eq!(eff["effect"], json!("Audit"));
        assert_eq!(
            eff["contract_digest"].as_str().map(str::len),
            Some(64),
            "64-hex BLAKE3 contract_digest"
        );
        assert_eq!(
            eff["law_digest"].as_str().map(str::len),
            Some(64),
            "64-hex BLAKE3 law_digest"
        );

        let rules = toy["rules"].as_array().expect("rules array");
        let audit_rule = rules
            .iter()
            .find(|r| r["name"] == "audit")
            .expect("audit rule");
        assert_eq!(audit_rule["backends"]["core"], json!(true));
        assert_eq!(audit_rule["backends"]["native"], json!(true));
        assert_eq!(
            audit_rule["backends"]["wasm"],
            json!(cfg!(feature = "wasm-hooks"))
        );

        let span_rule = rules
            .iter()
            .find(|r| r["name"] == "check_span")
            .expect("check_span rule");
        assert_eq!(span_rule["backends"]["core"], json!(true));
        assert_eq!(span_rule["backends"]["native"], json!(false));
        assert_eq!(span_rule["backends"]["wasm"], json!(false));

        let counter = &handlers[1];
        assert_eq!(counter["stateless"], json!(false));
        assert_eq!(counter["rules"][0]["backends"]["core"], json!(true));
        assert_eq!(counter["rules"][0]["backends"]["native"], json!(false));
        assert_eq!(counter["rules"][0]["backends"]["wasm"], json!(false));

        let (ok_tbl, table) =
            parse_and_run(&["kayo", "tools", "list", "--spec", spec]).expect("tools list table");
        assert!(ok_tbl);
        assert!(table.contains("ToyAudit"), "{table}");
        assert!(table.contains("StatefulCounter"), "{table}");
        assert!(!table.contains("SecretAudit"), "{table}");
        assert!(!table.contains("World1Machine"), "{table}");
    }

    #[test]
    fn tools_call_stateless_executes_across_core_native_and_wasm_plus_at_file_args() {
        let dir = write_cli_fixture();
        let spec = dir.path().to_str().expect("utf8 path");

        let args_file = dir.path().join("args.json");
        std::fs::write(&args_file, r#"["spec", 42]"#).expect("write args.json");
        let at_args = format!("@{}", args_file.display());

        let (ok_core, out_core) = parse_and_run(&[
            "kayo",
            "tools",
            "call",
            "--spec",
            spec,
            "--handler",
            "ToyAudit",
            "--rule",
            "audit",
            "--args",
            r#"["spec", 42]"#,
            "--sandbox",
            "core",
            "--json",
        ])
        .expect("tools call core");
        assert!(ok_core);
        let v_core: JsonValue = serde_json::from_str(&out_core).expect("json");
        assert_eq!(v_core["handler"], json!("ToyAudit"));
        assert_eq!(v_core["rule"], json!("audit"));
        assert_eq!(v_core["backend"], json!("core"));
        assert_eq!(v_core["result"], json!("spec:ok"));

        let (ok_native, out_native) = parse_and_run(&[
            "kayo",
            "tools",
            "call",
            "--spec",
            spec,
            "--handler",
            "ToyAudit",
            "--rule",
            "audit",
            "--args",
            &at_args,
            "--sandbox",
            "native",
            "--json",
        ])
        .expect("tools call native");
        assert!(ok_native);
        let v_native: JsonValue = serde_json::from_str(&out_native).expect("json");
        assert_eq!(v_native["backend"], json!("native"));
        assert_eq!(v_native["result"], json!("spec:ok"));

        let wasm_res = parse_and_run(&[
            "kayo",
            "tools",
            "call",
            "--spec",
            spec,
            "--handler",
            "ToyAudit",
            "--rule",
            "audit",
            "--args",
            r#"["spec", 42]"#,
            "--sandbox",
            "wasm",
            "--json",
        ]);
        #[cfg(feature = "wasm-hooks")]
        {
            let (ok_wasm, out_wasm) = wasm_res.expect("tools call wasm");
            assert!(ok_wasm);
            let v_wasm: JsonValue = serde_json::from_str(&out_wasm).expect("json");
            assert_eq!(v_wasm["backend"], json!("wasm"));
            assert_eq!(v_wasm["result"], json!("spec:ok"));
        }
        #[cfg(not(feature = "wasm-hooks"))]
        {
            let err = wasm_res.expect_err("wasm without wasm-hooks must refuse");
            assert!(
                err.to_string().contains("wasm-hooks"),
                "expected wasm-hooks refusal, got: {err}"
            );
        }

        let (ok_stateful, out_stateful) = parse_and_run(&[
            "kayo",
            "tools",
            "call",
            "--spec",
            spec,
            "--effect",
            "Counter",
            "--rule",
            "bump",
            "--args",
            "[9]",
            "--tapes",
            r#"{"count": 100}"#,
            "--sandbox",
            "core",
            "--json",
        ])
        .expect("stateful call with tapes");
        assert!(ok_stateful);
        let v_stateful: JsonValue = serde_json::from_str(&out_stateful).expect("json");
        assert_eq!(v_stateful["backend"], json!("core"));
        assert_eq!(v_stateful["result"], json!(109));
        assert_eq!(v_stateful["next_tapes"], json!({ "count": 109 }));
    }

    #[test]
    fn tools_call_ambiguous_effect_lists_all_candidates_and_explicit_handler_disambiguates() {
        let dir = tempfile::tempdir().expect("tempdir");
        std::fs::create_dir_all(dir.path().join("src")).expect("mkdir src");
        std::fs::create_dir_all(dir.path().join("tools")).expect("mkdir tools");
        std::fs::write(
            dir.path().join("kayo.toml"),
            "[package]\nname = \"ambig-demo\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\nfmt_a = \"tools/fmt_a.kayo\"\nfmt_b = \"tools/fmt_b.kayo\"\n",
        )
        .expect("kayo.toml");
        std::fs::write(dir.path().join("src/main.kayo"), "pub fn noop() -> U8 { 0 }\n")
            .expect("main.kayo");
        std::fs::write(
            dir.path().join("tools/fmt_a.kayo"),
            "import kayo_ide::ide::{IdeFormatProvider};\n\
             fn fmt_a(s: Str) -> Str { Str::concat(s, \":A\") }\n\
             pub machine FmtA : IdeFormatProvider { rule fmt = fmt_a; }\n",
        )
        .expect("fmt_a.kayo");
        std::fs::write(
            dir.path().join("tools/fmt_b.kayo"),
            "import kayo_ide::ide::{IdeFormatProvider};\n\
             fn fmt_b(s: Str) -> Str { Str::concat(s, \":B\") }\n\
             pub machine FmtB : IdeFormatProvider { rule fmt = fmt_b; }\n",
        )
        .expect("fmt_b.kayo");

        let spec = dir.path().to_str().expect("utf8 path");
        let err = parse_and_run(&[
            "kayo",
            "tools",
            "call",
            "--spec",
            spec,
            "--effect",
            "IdeFormatProvider",
            "--rule",
            "fmt",
            "--args",
            r#"["hi"]"#,
            "--json",
        ])
        .expect_err("ambiguous --effect must error");
        let msg = err.to_string();
        assert!(msg.contains("fmt_a::FmtA"), "missing FmtA in: {msg}");
        assert!(msg.contains("fmt_b::FmtB"), "missing FmtB in: {msg}");

        let (ok, rendered) = parse_and_run(&[
            "kayo",
            "tools",
            "call",
            "--spec",
            spec,
            "--effect",
            "IdeFormatProvider",
            "--handler",
            "FmtB",
            "--rule",
            "fmt",
            "--args",
            r#"["hi"]"#,
            "--sandbox",
            "core",
            "--json",
        ])
        .expect("explicit handler disambiguates");
        assert!(ok);
        let parsed: JsonValue = serde_json::from_str(&rendered).expect("json");
        assert_eq!(parsed["handler"], json!("FmtB"));
        assert_eq!(parsed["result"], json!("hi:B"));
    }

    #[test]
    fn tools_verify_json_and_table_report_badges_vacuity_and_nonzero_exit_on_refuted() {
        let dir = tempfile::tempdir().expect("tempdir");
        std::fs::create_dir_all(dir.path().join("src")).expect("mkdir src");
        std::fs::create_dir_all(dir.path().join("tools")).expect("mkdir tools");
        std::fs::write(
            dir.path().join("kayo.toml"),
            "[package]\nname = \"verify-cli-demo\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\naudit = \"tools/audit.kayo\"\nbroken = \"tools/broken.kayo\"\nspan = \"tools/span.kayo\"\n",
        )
        .expect("kayo.toml");
        std::fs::write(dir.path().join("src/main.kayo"), "pub fn noop() -> U8 { 0 }\n")
            .expect("main.kayo");
        std::fs::write(
            dir.path().join("tools/audit.kayo"),
            "pub effect SecurityAudit {\n\
                 fn score(x: U64) -> U64;\n\
                 fn ok(x: U64) -> Bool;\n\
                 law bounded: forall x: U64. (x < 100) ==> (score(x) >= x);\n\
                 law ok_iff: forall x: U64. ok(x) == (score(x) < 50);\n\
             }\n\
             fn good_score(x: U64) -> U64 { if x < 100 { x + 1 } else { x } }\n\
             fn good_ok(x: U64) -> Bool { good_score(x) < 50 }\n\
             pub machine GoodAudit : SecurityAudit {\n\
                 rule score = good_score;\n\
                 rule ok = good_ok;\n\
             }\n",
        )
        .expect("audit.kayo");
        std::fs::write(
            dir.path().join("tools/broken.kayo"),
            "pub effect BrokenEff {\n\
                 fn check(x: U64) -> U64;\n\
                 law gt_input: forall x: U64. check(x) > x;\n\
             }\n\
             fn bad_check(x: U64) -> U64 { x }\n\
             pub machine BadHandler : BrokenEff {\n\
                 rule check = bad_check;\n\
             }\n",
        )
        .expect("broken.kayo");
        std::fs::write(
            dir.path().join("tools/span.kayo"),
            "pub effect SpanEff {\n\
                 fn pos(s: Str) -> U64;\n\
                 law det: forall s: Str. pos(s) == pos(s);\n\
             }\n\
             fn do_pos(s: Str) -> U64 { let sp = span_of(s); sp.start }\n\
             pub machine SpanHandler : SpanEff {\n\
                 rule pos = do_pos;\n\
             }\n",
        )
        .expect("span.kayo");

        let spec = dir.path().to_str().expect("utf8 path");

        // 1. Passing handler: exits cleanly (`ok == true`), reports proved/fuzzed badges & vacuity kills.
        let (ok_good, json_good) = parse_and_run(&[
            "kayo",
            "tools",
            "verify",
            "--spec",
            spec,
            "--tool",
            "audit",
            "--handler",
            "GoodAudit",
            "--backends",
            "core,native",
            "--cases",
            "12",
            "--json",
        ])
        .expect("verify GoodAudit");
        assert!(ok_good, "{json_good}");
        let v_good: JsonValue = serde_json::from_str(&json_good).expect("valid json");
        assert_eq!(v_good["passed"], json!(true));
        assert_eq!(v_good["total_laws"], json!(2));
        assert_eq!(v_good["refuted_laws"], json!(0));
        assert_eq!(v_good["vacuity_mutants_killed"], json!(2));
        assert_eq!(v_good["vacuity_mutants_total"], json!(2));

        // 2. Broken handler: exits non-zero (`ok == false`) with counterexample in both JSON & table.
        let (ok_bad, table_bad) = parse_and_run(&[
            "kayo",
            "tools",
            "verify",
            "--spec",
            spec,
            "--tool",
            "broken",
            "--backends",
            "core,native",
            "--cases",
            "8",
        ])
        .expect("verify BadHandler");
        assert!(!ok_bad, "refuted law MUST exit non-zero:\n{table_bad}");
        assert!(table_bad.contains("[FAIL]"), "{table_bad}");
        assert!(table_bad.contains("BadHandler"), "{table_bad}");
        assert!(table_bad.contains("refuted"), "{table_bad}");
        assert!(table_bad.contains("counterexample:"), "{table_bad}");

        // 3. `span_of` handler: reports `not-run` for native and wasm (never fakes a pass).
        let (ok_span, json_span) = parse_and_run(&[
            "kayo",
            "tools",
            "verify",
            "--spec",
            spec,
            "--tool",
            "span",
            "--backends",
            "core,native,wasm",
            "--cases",
            "6",
            "--json",
        ])
        .expect("verify SpanHandler");
        assert!(ok_span, "{json_span}");
        let v_span: JsonValue = serde_json::from_str(&json_span).expect("valid json");
        let law = &v_span["handlers"][0]["laws"][0];
        assert_eq!(v_span["schema"], json!("kayo-tools-verify/1"));
        assert_eq!(law["backends"]["core"]["kind"], json!("fuzzed"));
        assert_eq!(law["backends"]["native"]["kind"], json!("not-run"));
        assert_eq!(law["backends"]["wasm"]["kind"], json!("not-run"));
    }

    #[test]
    fn tools_verify_runs_host_judges_for_ide_core_handlers() {
        let dir = tempfile::tempdir().expect("tempdir");
        std::fs::create_dir_all(dir.path().join("src")).expect("mkdir src");
        std::fs::create_dir_all(dir.path().join("tools")).expect("mkdir tools");
        std::fs::write(
            dir.path().join("kayo.toml"),
            "[package]\nname = \"judge-demo\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\nide = \"tools/ide.kayo\"\n",
        )
        .expect("write kayo.toml");
        std::fs::write(dir.path().join("src/main.kayo"), "pub fn id(x: Int) -> Int { x }\n")
            .expect("write main.kayo");
        std::fs::write(
            dir.path().join("tools/ide.kayo"),
            r#"
pub struct Sym { name: Str, def_off: U64 }
pub struct RefHit { use_off: U64, def_off: U64 }
pub effect IdeCore {
    fn symbols(files: List<(Str, Str)>) -> List<Sym>;
    fn refs(files: List<(Str, Str)>) -> List<RefHit>;
}
fn do_symbols(files: List<(Str, Str)>) -> List<Sym> {
    if List::len(files) == 0 { [] } else { [new Sym { name: "x", def_off: 0 }] }
}
fn do_refs(files: List<(Str, Str)>) -> List<RefHit> {
    if List::len(files) == 0 { [] } else { [new RefHit { use_off: 0, def_off: 999 }] }
}
pub machine BrokenIde : IdeCore {
    rule symbols = do_symbols;
    rule refs = do_refs;
}
"#,
        )
        .expect("write ide.kayo");

        let spec = dir.path().to_str().expect("utf8 path");
        let (ok, json_out) = parse_and_run(&[
            "kayo",
            "inspect",
            "tools",
            "verify",
            "--spec",
            spec,
            "--backends",
            "core",
            "--json",
        ])
        .expect("tools verify with host judge");
        let parsed: JsonValue = serde_json::from_str(&json_out).expect("valid JSON");
        assert_eq!(parsed["schema"], json!("kayo-tools-verify/1"));
        assert!(
            parsed["judges"]
                .as_array()
                .is_some_and(|j| !j.is_empty()),
            "expected IdeCore host judge to execute: {parsed}"
        );
        assert_eq!(parsed["judges_passed"], json!(ok));
    }
}
