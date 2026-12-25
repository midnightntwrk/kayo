#![forbid(unsafe_code)]
//! `kayo trace`: inspect and deterministically replay ADR-015 `.itf.json` traces.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use clap::Args;
use kayo_dsl::lang::core_ir::CoreProgram;
use kayo_dsl::lang::elaborate_project_or_path;
use kayo_dsl::lang::project::{WasmHooks, load_project};
use kayo_lang_verify::lang::itf_export::export_trace_to_itf_json;
use kayo_lang_verify::lang::itf_replay::{ReplayError, machine_exec_digest, replay_itf_trace};
use serde::Serialize;
use serde_json::{Value, json};

use crate::CliError;
use crate::inspect_cmd::read_bounded_utf8;

const RULE_VAR: &str = "kayo::rule";
const INPUTS_VAR: &str = "kayo::inputs";
const EVENTS_VAR: &str = "kayo::events";

/// Command-line arguments for `kayo trace`.
#[derive(Debug, Clone, Args)]
pub struct TraceArgs {
    /// Path to an ADR-015 `.itf.json` trace file.
    pub file: PathBuf,
    /// Inspect 0-based step index `N`.
    #[arg(long)]
    pub at: Option<usize>,
    /// Replay `#meta.kayo.replay` against `--spec` and verify digest and state equivalence.
    #[arg(long, requires = "spec")]
    pub replay: bool,
    /// Specification path (`.kayo` file, `kayo.toml`, or project directory) for `--replay`.
    #[arg(long, requires = "replay")]
    pub spec: Option<PathBuf>,
}

#[derive(Debug, Serialize)]
struct StepView {
    step_index: usize,
    rule: Option<String>,
    inputs: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    events: Option<Value>,
    variables: BTreeMap<String, Value>,
}

#[derive(Debug, Serialize)]
struct TraceInspectReport {
    file: String,
    total_steps: usize,
    vars: Vec<String>,
    kayo: Value,
    #[serde(skip_serializing_if = "Option::is_none")]
    step: Option<StepView>,
}

#[derive(Debug, Serialize)]
struct TraceReplayReport {
    verified: bool,
    file: String,
    spec: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    machine: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    machine_digest: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    total_steps: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    end: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    kayo: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    step: Option<StepView>,
    #[serde(skip_serializing_if = "Option::is_none")]
    error_kind: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    error: Option<String>,
}

fn load_spec_with_hooks(spec: &Path) -> Result<(CoreProgram, WasmHooks), CliError> {
    if (spec.is_dir() && spec.join("kayo.toml").is_file())
        || spec.file_name().is_some_and(|n| n == "kayo.toml")
    {
        let proj = load_project(spec)?;
        let hooks = proj.load_wasm_hooks()?;
        Ok((proj.core, hooks))
    } else {
        let core = elaborate_project_or_path(spec)?;
        Ok((core, BTreeMap::new()))
    }
}

fn extract_step_view(states: &[Value], index: usize) -> Result<StepView, CliError> {
    let state = states.get(index).ok_or_else(|| {
        CliError::InvalidArgument(format!(
            "step index {index} out of range (trace has {} state(s))",
            states.len()
        ))
    })?;
    let obj = state.as_object().ok_or_else(|| {
        CliError::InvalidArgument(format!("state at index {index} is not a JSON object"))
    })?;
    let rule = obj.get(RULE_VAR).and_then(Value::as_str).map(str::to_owned);
    let inputs = obj.get(INPUTS_VAR).cloned();
    let events = obj.get(EVENTS_VAR).cloned();
    let mut variables = BTreeMap::new();
    for (k, v) in obj {
        if k == "#meta" || k == RULE_VAR || k == INPUTS_VAR || k == EVENTS_VAR {
            continue;
        }
        variables.insert(k.clone(), v.clone());
    }
    Ok(StepView {
        step_index: index,
        rule,
        inputs,
        events,
        variables,
    })
}

fn render_step_text(out: &mut String, step: &StepView, total: usize) {
    let _ = writeln!(out, "step {}/{}", step.step_index, total.saturating_sub(1));
    if let Some(rule) = &step.rule {
        let _ = writeln!(out, "  {RULE_VAR}: {rule}");
    }
    if let Some(inputs) = &step.inputs {
        let _ = writeln!(out, "  {INPUTS_VAR}: {inputs}");
    }
    if let Some(events) = &step.events {
        let _ = writeln!(out, "  {EVENTS_VAR}: {events}");
    }
    for (name, val) in &step.variables {
        let _ = writeln!(out, "  {name}: {val}");
    }
}

fn render_json<T: Serialize>(value: &T) -> Result<String, CliError> {
    let mut text = serde_json::to_string_pretty(value)?;
    text.push('\n');
    Ok(text)
}

fn run_inspect(args: &TraceArgs, itf: &Value, json_output: bool) -> Result<(bool, String), CliError> {
    if itf["#meta"]["format"].as_str() != Some("ITF") {
        return Err(CliError::InvalidArgument(format!(
            "`{}` is not an ADR-015 ITF trace (`#meta.format != \"ITF\"`)",
            args.file.display()
        )));
    }
    let states = itf
        .get("states")
        .and_then(Value::as_array)
        .ok_or_else(|| {
            CliError::InvalidArgument(format!(
                "`{}` is missing a top-level `states` array",
                args.file.display()
            ))
        })?;
    let vars: Vec<String> = itf
        .get("vars")
        .and_then(Value::as_array)
        .map(|arr| {
            arr.iter()
                .filter_map(Value::as_str)
                .map(str::to_owned)
                .collect()
        })
        .unwrap_or_default();
    let kayo = itf
        .get("#meta")
        .and_then(|m| m.get("kayo"))
        .cloned()
        .unwrap_or(Value::Null);
    let step = match args.at {
        Some(n) => Some(extract_step_view(states, n)?),
        None => None,
    };

    let report = TraceInspectReport {
        file: args.file.display().to_string(),
        total_steps: states.len(),
        vars,
        kayo,
        step,
    };

    if json_output {
        return Ok((true, render_json(&report)?));
    }

    let mut out = String::new();
    let _ = writeln!(out, "trace: {} ({} state(s))", report.file, report.total_steps);
    if !report.kayo.is_null() {
        let _ = writeln!(out, "kayo: {}", report.kayo);
    }
    if let Some(step) = &report.step {
        render_step_text(&mut out, step, report.total_steps);
    } else {
        let _ = writeln!(out, "vars: {}", report.vars.join(", "));
    }
    Ok((true, out))
}

fn run_replay(args: &TraceArgs, itf: &Value, json_output: bool) -> Result<(bool, String), CliError> {
    let spec_path = args.spec.as_deref().ok_or_else(|| {
        CliError::InvalidArgument("`--replay` requires `--spec <path>`".to_owned())
    })?;
    let (core, wasm_hooks) = load_spec_with_hooks(spec_path)?;
    let hooks_ref = (!wasm_hooks.is_empty()).then_some(&wasm_hooks);

    match replay_itf_trace(&core, itf, hooks_ref) {
        Ok(replayed) => {
            let replayed_itf = export_trace_to_itf_json(&replayed);
            let states = replayed_itf
                .get("states")
                .and_then(Value::as_array)
                .map(Vec::as_slice)
                .unwrap_or_default();
            let step = match args.at {
                Some(n) => Some(extract_step_view(states, n)?),
                None => None,
            };
            let machine = itf["#meta"]["kayo"]["replay"]["machine"]
                .as_str()
                .map(str::to_owned);
            let machine_digest = machine
                .as_deref()
                .and_then(|m| machine_exec_digest(&core, m).ok());
            let end = replayed_itf["#meta"]["kayo"].get("end").cloned();
            let kayo = itf["#meta"].get("kayo").cloned().unwrap_or(json!(null));

            let report = TraceReplayReport {
                verified: true,
                file: args.file.display().to_string(),
                spec: spec_path.display().to_string(),
                machine,
                machine_digest,
                total_steps: Some(states.len()),
                end,
                kayo: Some(kayo),
                step,
                error_kind: None,
                error: None,
            };
            if json_output {
                return Ok((true, render_json(&report)?));
            }
            let mut out = String::new();
            let _ = writeln!(
                out,
                "replay verified: {} against {} ({} state(s))",
                report.file,
                report.spec,
                report.total_steps.unwrap_or(0)
            );
            if let (Some(m), Some(d)) = (&report.machine, &report.machine_digest) {
                let _ = writeln!(out, "machine: {m} ({d})");
            }
            if let Some(end) = &report.end {
                let _ = writeln!(out, "end: {end}");
            }
            if let Some(step) = &report.step {
                render_step_text(&mut out, step, report.total_steps.unwrap_or(0));
            }
            Ok((true, out))
        }
        Err(err) => render_replay_failure(args, spec_path, &err, json_output),
    }
}

fn render_replay_failure(
    args: &TraceArgs,
    spec_path: &Path,
    err: &ReplayError,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    if json_output {
        let report = TraceReplayReport {
            verified: false,
            file: args.file.display().to_string(),
            spec: spec_path.display().to_string(),
            machine: None,
            machine_digest: None,
            total_steps: None,
            end: None,
            kayo: None,
            step: None,
            error_kind: Some(err.kind().to_owned()),
            error: Some(err.to_string()),
        };
        return Ok((false, render_json(&report)?));
    }
    Ok((false, format!("replay failed ({}): {err}\n", err.kind())))
}

/// Runs `kayo trace` and returns `(clean_exit, rendered_output)`.
///
/// # Errors
///
/// Returns [`CliError`] on I/O, JSON parsing, specification loading, or invalid argument failure.
pub fn run(args: &TraceArgs, json_output: bool) -> Result<(bool, String), CliError> {
    let text = read_bounded_utf8(&args.file)?;
    let itf: Value = serde_json::from_str(&text)?;
    if args.replay {
        run_replay(args, &itf, json_output)
    } else {
        run_inspect(args, &itf, json_output)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Cli, Command};
    use clap::Parser as _;
    use kayo_dsl::lang::core_eval::{MachineTraceRecorder, NormativeLimits, TraceAction};
    use kayo_dsl::lang::core_ir::IntWidth;
    use kayo_dsl::lang::elaborate_spec;
    use kayo_dsl::lang::val::Val;
    use kayo_lang_verify::lang::itf_replay::{
        ReplayAction, ReplayItfMeta, export_replay_itf_string,
    };

    const SPEC: &str = "
        effect Sensor {
            fn ping(x: U8) -> U8;
            law id: forall x: U8. Sensor::ping(x) == Sensor::ping(x);
        }
        machine Counter [Sensor] emits U8 {
            tapes { x: U8, }
            states { Idle, Busy { n: U8 }, }
            rule add(k: U8): Idle -> Busy { n: k } { x: v => v + k, } where { emit v; }
            rule finish: Busy { n } -> Idle { x: v => v, }
        }
    ";

    fn write_fixture_dir(spec: &str) -> (tempfile::TempDir, PathBuf, PathBuf) {
        let dir = tempfile::tempdir().expect("tempdir");
        let spec_dir = dir.path().join("proj");
        std::fs::create_dir_all(&spec_dir).expect("mkdir");
        std::fs::write(
            spec_dir.join("kayo.toml"),
            "[package]\nname = \"counter\"\nentry = \"main.kayo\"\n",
        )
        .expect("kayo.toml");
        std::fs::write(spec_dir.join("main.kayo"), spec).expect("main.kayo");

        let core = elaborate_spec(spec).expect("elaborate");
        let init_tapes = BTreeMap::from([("x".to_owned(), Val::Int(IntWidth::U8, 1))]);
        let actions = vec![
            ReplayAction::invoke("add", vec![Val::Int(IntWidth::U8, 2)]),
            ReplayAction::Resume,
        ];
        let trace_actions: Vec<TraceAction<'_>> =
            actions.iter().map(ReplayAction::to_trace_action).collect();
        let trace = MachineTraceRecorder::record(
            &core,
            "Counter",
            init_tapes.clone(),
            &trace_actions,
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        );
        let meta = ReplayItfMeta::from_run(
            &core,
            "Counter",
            init_tapes,
            None,
            NormativeLimits::DEFAULT,
            actions,
            BTreeMap::new(),
        )
        .expect("meta");
        let itf_path = dir.path().join("counter.itf.json");
        let itf_text = export_replay_itf_string(&trace, &meta).expect("itf string");
        std::fs::write(&itf_path, itf_text).expect("write itf");
        (dir, spec_dir, itf_path)
    }

    #[test]
    fn trace_cli_inspect_at_step_json_and_text() {
        let (_dir, _spec_dir, itf_path) = write_fixture_dir(SPEC);
        let cli = Cli::try_parse_from([
            "kayo",
            "trace",
            itf_path.to_str().expect("path"),
            "--at",
            "1",
            "--json",
        ])
        .expect("parse cli");
        assert!(cli.json);
        let Command::Trace(args) = cli.command else {
            panic!("expected Command::Trace");
        };
        let (ok, rendered) = run(&args, cli.json).expect("trace --at 1 --json");
        assert!(ok);
        let v: Value = serde_json::from_str(&rendered).expect("valid JSON");
        assert_eq!(v["total_steps"], 3);
        assert_eq!(v["step"]["step_index"], 1);
        assert_eq!(v["step"]["rule"], "add");
        assert_eq!(v["step"]["inputs"], json!([{ "#bigint": "2" }]));
        assert_eq!(v["step"]["events"], json!([{ "#bigint": "1" }]));
        assert_eq!(v["step"]["variables"]["x"], json!({ "#bigint": "3" }));
        assert_eq!(v["kayo"]["end"]["kind"], "ok");
        assert_eq!(v["kayo"]["replay"]["schema"], "kayo-replay/1");

        let (ok_text, text) = run(&args, false).expect("trace --at 1 text");
        assert!(ok_text);
        assert!(text.contains("kayo::rule: add"), "{text}");
    }

    #[test]
    fn trace_cli_replay_against_spec_dir_and_detects_staleness() {
        let (_dir, spec_dir, itf_path) = write_fixture_dir(SPEC);
        let cli = Cli::try_parse_from([
            "kayo",
            "trace",
            itf_path.to_str().expect("itf"),
            "--replay",
            "--spec",
            spec_dir.to_str().expect("spec"),
            "--at",
            "2",
            "--json",
        ])
        .expect("parse cli");
        let Command::Trace(args) = cli.command else {
            panic!("expected Command::Trace");
        };
        let (ok, rendered) = run(&args, cli.json).expect("trace --replay");
        assert!(ok, "{rendered}");
        let v: Value = serde_json::from_str(&rendered).expect("json");
        assert_eq!(v["verified"], true);
        assert_eq!(v["machine"], "Counter");
        assert_eq!(v["total_steps"], 3);
        assert_eq!(v["step"]["step_index"], 2);
        assert_eq!(v["step"]["rule"], "finish");
        assert_eq!(v["step"]["variables"]["x"], json!({ "#bigint": "3" }));

        let edited_law = SPEC.replace(
            "law id: forall x: U8. Sensor::ping(x) == Sensor::ping(x);",
            "law id: forall x: U8. Sensor::ping(x) + 0 == Sensor::ping(x);",
        );
        std::fs::write(spec_dir.join("main.kayo"), edited_law).expect("edit law");
        let (ok_law, rendered_law) = run(&args, true).expect("replay after effect law edit");
        assert!(ok_law, "{rendered_law}");
        let v_law: Value = serde_json::from_str(&rendered_law).expect("json");
        assert_eq!(v_law["verified"], true);

        let edited_rule = SPEC.replace("x: v => v + k", "x: v => v + k + 1");
        std::fs::write(spec_dir.join("main.kayo"), edited_rule).expect("edit rule");
        let (ok_stale, rendered_stale) = run(&args, true).expect("replay stale");
        assert!(!ok_stale, "{rendered_stale}");
        let v_stale: Value = serde_json::from_str(&rendered_stale).expect("json");
        assert_eq!(v_stale["verified"], false);
        assert_eq!(v_stale["error_kind"], "stale-digest");
    }
}
