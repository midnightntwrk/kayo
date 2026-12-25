#![forbid(unsafe_code)]
//! `kayo dap`: trace-stepping host for `kayo_dap::dap::DebugView` tool handlers.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};

use clap::Args;
use kayo_dsl::lang::core_eval::NormativeLimits;
use kayo_dsl::lang::core_ir::CoreProgram;
use kayo_dsl::lang::elaborate_project_or_path;
use kayo_dsl::lang::ide::uri_to_local_path;
use kayo_dsl::lang::manifest::KayoManifest;
use kayo_dsl::lang::project::{WasmHooks, load_project};
use kayo_lang_verify::lang::itf_replay::{ReplayError, replay_itf_trace};
use kayo_lang_verify::lang::tool_provider::{ToolSandbox, call_tool_rule};
use kayo_lang_verify::lang::tool_registry::{
    DiscoveredToolHandler, discover_project_tools, select_handler_for_effect,
};
use serde::Serialize;
use serde_json::{Value, json};

use crate::CliError;
use crate::inspect_cmd::read_bounded_utf8;
use crate::lsp_cmd::read_bounded_line;
use crate::tools_cmd::ToolSandboxArg;

const RULE_VAR: &str = "kayo::rule";
const INPUTS_VAR: &str = "kayo::inputs";
const EVENTS_VAR: &str = "kayo::events";
const DEBUG_VIEW_EFFECT: &str = "DebugView";
const MAX_DAP_HEADER_LINE_BYTES: usize = 8 * 1024;
const MAX_DAP_FRAME_BYTES: usize = 16 * 1024 * 1024;

const fn locals_var_ref(step_idx: usize) -> u64 {
    (step_idx as u64).saturating_mul(2).saturating_add(1)
}

const fn state_var_ref(step_idx: usize) -> u64 {
    (step_idx as u64).saturating_mul(2).saturating_add(2)
}

enum DapVarScope {
    Locals(usize),
    State(usize),
}

fn decode_var_ref(var_ref: u64, total_steps: usize) -> Option<DapVarScope> {
    if var_ref == 0 {
        return None;
    }
    let idx = usize::try_from((var_ref - 1) / 2).ok()?;
    if idx >= total_steps {
        return None;
    }
    if var_ref % 2 == 1 {
        Some(DapVarScope::Locals(idx))
    } else {
        Some(DapVarScope::State(idx))
    }
}

/// Command-line arguments for `kayo dap`.
#[derive(Debug, Clone, Args)]
pub struct DapArgs {
    /// Path to a `kayo.toml` manifest or project directory containing a `DebugView` tool handler.
    #[arg(long)]
    pub spec: PathBuf,
    /// Path to an ADR-015 `.itf.json` trace file to step through.
    #[arg(long)]
    pub trace: PathBuf,
    /// Optional `[tools]` entry key to restrict `DebugView` handler discovery to.
    #[arg(long)]
    pub tool: Option<String>,
    /// Optional explicit `DebugView` handler name (`<Handler>` or `<tool>::<Handler>`).
    #[arg(long)]
    pub handler: Option<String>,
    /// Verify `#meta.kayo.replay` against `--spec` before stepping.
    #[arg(long)]
    pub replay: bool,
    /// Execution sandbox backend for `DebugView` tool calls (`core`, `auto`, `native`, `wasm`).
    #[arg(long, value_enum, default_value_t = ToolSandboxArg::Core)]
    pub sandbox: ToolSandboxArg,
    /// Zero-based step index to inspect or start stepping from.
    #[arg(long)]
    pub at: Option<usize>,
    /// Comma-separated scripted stepping commands (for example `"next,next,back,locals"`).
    #[arg(long, conflicts_with = "stdio")]
    pub steps: Option<String>,
    /// Speak Content-Length framed Debug Adapter Protocol (DAP) JSON-RPC over stdin/stdout.
    #[arg(long)]
    pub stdio: bool,
}

#[derive(Debug, Clone)]
struct TraceStep {
    index: usize,
    rule: String,
    inputs: Value,
    events: Option<Value>,
    state: BTreeMap<String, Value>,
    state_json: String,
}

/// Snapshot of one trace step enriched with `DebugView::source_span` and `DebugView::locals`.
#[derive(Debug, Clone, Serialize)]
pub struct DapStepSnapshot {
    /// Zero-based step index in the trace.
    pub index: usize,
    /// Total number of steps in the trace.
    pub total_steps: usize,
    /// Name of the rule that produced this step (`kayo::init` for step 0).
    pub rule: String,
    /// Recorded rule inputs at this step.
    pub inputs: Value,
    /// Emitted events at this step, if present.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub events: Option<Value>,
    /// State variables at this step (excluding `#meta` and `kayo::*` metadata keys).
    pub state: BTreeMap<String, Value>,
    /// Result of `DebugView::source_span(step)` (`null` or `{start, end, line, col}`).
    pub source_span: Value,
    /// Result of `DebugView::locals(step)` (JSON array of `DapLocal` objects).
    pub locals: Value,
}

#[derive(Debug, Serialize)]
struct ScriptedStepEntry {
    command: String,
    moved: bool,
    #[serde(flatten)]
    snapshot: DapStepSnapshot,
}

#[derive(Debug, Serialize)]
struct ScriptedStepsReport {
    spec: String,
    trace: String,
    handler: String,
    total_steps: usize,
    final_index: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    replay_verified: Option<bool>,
    steps: Vec<ScriptedStepEntry>,
}

#[derive(Debug, Serialize)]
struct ReplayFailureReport {
    verified: bool,
    spec: String,
    trace: String,
    error_kind: String,
    error: String,
}

/// Stateful trace-stepping session backed by a discovered `kayo_dap::dap::DebugView` handler.
#[derive(Debug)]
pub struct DapSession {
    spec_path: PathBuf,
    source_path: Option<PathBuf>,
    trace_path: PathBuf,
    machine_name: String,
    steps: Vec<TraceStep>,
    cursor: usize,
    handler: DiscoveredToolHandler,
    sandbox: ToolSandbox,
    handler_tapes: Option<Value>,
    replay_verified: Option<bool>,
}

fn resolve_dap_source_path(spec_path: &Path) -> Option<PathBuf> {
    let is_manifest = spec_path.is_dir()
        || spec_path
            .file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|n| n.eq_ignore_ascii_case("kayo.toml"));
    if is_manifest {
        let manifest_path = if spec_path.is_dir() {
            spec_path.join("kayo.toml")
        } else {
            spec_path.to_path_buf()
        };
        let manifest = KayoManifest::load(&manifest_path).ok()?;
        let entry = manifest.entry_path();
        if entry.is_file()
            && !entry
                .file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.eq_ignore_ascii_case("kayo.toml"))
        {
            return Some(entry);
        }
        return None;
    }
    if spec_path.is_file()
        && spec_path
            .extension()
            .and_then(|e| e.to_str())
            .is_some_and(|e| e.eq_ignore_ascii_case("kayo"))
    {
        return Some(spec_path.to_path_buf());
    }
    None
}

fn resolve_frame_source_path(source_span: &Value, default_source: Option<&Path>) -> Option<PathBuf> {
    if let Some(uri) = source_span.get("uri").and_then(Value::as_str) {
        if let Some(p) = uri_to_local_path(uri)
            && p.is_file()
        {
            return Some(p);
        }
        let raw = PathBuf::from(uri);
        if raw.is_file() {
            return Some(raw);
        }
    }
    default_source.map(Path::to_path_buf)
}

impl DapSession {
    /// Opens an ADR-015 ITF trace and binds a `DebugView` tool handler from `args.spec`.
    ///
    /// # Errors
    ///
    /// Returns [`CliError`] on I/O, JSON decoding, invalid ITF structure, replay failure (when
    /// `--stdio` and `--replay` are combined), or missing/ambiguous `DebugView` handler.
    pub fn open(args: &DapArgs) -> Result<Result<Self, ReplayError>, CliError> {
        let text = read_bounded_utf8(&args.trace)?;
        let itf: Value = serde_json::from_str(&text)?;
        if itf["#meta"]["format"].as_str() != Some("ITF") {
            return Err(CliError::InvalidArgument(format!(
                "`{}` is not an ADR-015 ITF trace (`#meta.format != \"ITF\"`)",
                args.trace.display()
            )));
        }

        let replay_verified = if args.replay {
            let (core, wasm_hooks) = load_spec_with_hooks(&args.spec)?;
            let hooks_ref = (!wasm_hooks.is_empty()).then_some(&wasm_hooks);
            match replay_itf_trace(&core, &itf, hooks_ref) {
                Ok(_) => Some(true),
                Err(err) => return Ok(Err(err)),
            }
        } else {
            None
        };

        let states = itf
            .get("states")
            .and_then(Value::as_array)
            .ok_or_else(|| {
                CliError::InvalidArgument(format!(
                    "`{}` is missing a top-level `states` array",
                    args.trace.display()
                ))
            })?;
        if states.is_empty() {
            return Err(CliError::InvalidArgument(format!(
                "`{}` has an empty `states` array",
                args.trace.display()
            )));
        }

        let mut steps = Vec::with_capacity(states.len());
        for (index, state_val) in states.iter().enumerate() {
            steps.push(parse_trace_step(index, state_val)?);
        }

        let initial_cursor = args.at.unwrap_or(0);
        if initial_cursor >= steps.len() {
            return Err(CliError::InvalidArgument(format!(
                "step index {initial_cursor} out of range (trace has {} state(s))",
                steps.len()
            )));
        }

        let handlers = discover_project_tools(&args.spec, args.tool.as_deref())?;
        let selected =
            select_handler_for_effect(&handlers, DEBUG_VIEW_EFFECT, args.handler.as_deref())
                .map_err(|err| CliError::InvalidArgument(err.to_string()))?
                .clone();

        let machine_name = itf["#meta"]["kayo"]["replay"]["machine"]
            .as_str()
            .unwrap_or("machine")
            .to_owned();

        let source_path = resolve_dap_source_path(&args.spec);

        Ok(Ok(Self {
            spec_path: args.spec.clone(),
            source_path,
            trace_path: args.trace.clone(),
            machine_name,
            steps,
            cursor: initial_cursor,
            handler: selected,
            sandbox: args.sandbox.into(),
            handler_tapes: None,
            replay_verified,
        }))
    }

    /// Number of states in the loaded trace.
    #[must_use]
    pub fn total_steps(&self) -> usize {
        self.steps.len()
    }

    /// Current 0-based step cursor.
    #[must_use]
    pub const fn cursor(&self) -> usize {
        self.cursor
    }

    /// Qualified `<tool>::<handler>` name of the active `DebugView` handler.
    #[must_use]
    pub fn handler_name(&self) -> String {
        self.handler.qualified_name()
    }

    fn step_arg_json(&self, index: usize) -> Result<Value, CliError> {
        let step = self.steps.get(index).ok_or_else(|| {
            CliError::InvalidArgument(format!(
                "step index {index} out of range (trace has {} state(s))",
                self.steps.len()
            ))
        })?;
        Ok(json!([{
            "index": index as u64,
            "rule": step.rule,
            "state_json": step.state_json,
        }]))
    }

    fn call_debug_view_rule(&mut self, rule_name: &str, index: usize) -> Result<Value, CliError> {
        let arg = self.step_arg_json(index)?;
        let outcome = call_tool_rule(
            &self.handler,
            rule_name,
            &arg,
            self.handler_tapes.as_ref(),
            self.sandbox,
            NormativeLimits::DEFAULT,
        )?;
        if outcome.next_tapes.is_some() {
            self.handler_tapes = outcome.next_tapes;
        }
        Ok(outcome.result)
    }

    /// Inspects step `index` by invoking `DebugView::source_span` and `DebugView::locals`.
    ///
    /// # Errors
    ///
    /// Returns [`CliError`] if `index` is out of range or tool evaluation fails.
    pub fn inspect_step(&mut self, index: usize) -> Result<DapStepSnapshot, CliError> {
        if index >= self.steps.len() {
            return Err(CliError::InvalidArgument(format!(
                "step index {index} out of range (trace has {} state(s))",
                self.steps.len()
            )));
        }
        let source_span = self.call_debug_view_rule("source_span", index)?;
        let locals = self.call_debug_view_rule("locals", index)?;
        let step = &self.steps[index];
        Ok(DapStepSnapshot {
            index: step.index,
            total_steps: self.steps.len(),
            rule: step.rule.clone(),
            inputs: step.inputs.clone(),
            events: step.events.clone(),
            state: step.state.clone(),
            source_span,
            locals,
        })
    }

    /// Advances the step cursor by one if not already at the final step; returns whether it moved.
    pub fn step_next(&mut self) -> bool {
        if self.cursor + 1 < self.steps.len() {
            self.cursor += 1;
            true
        } else {
            false
        }
    }

    /// Moves the step cursor back by one if not already at step 0; returns whether it moved.
    pub fn step_back(&mut self) -> bool {
        if self.cursor > 0 {
            self.cursor -= 1;
            true
        } else {
            false
        }
    }

    /// Moves the step cursor to `index` after bounds checking.
    ///
    /// # Errors
    ///
    /// Returns [`CliError::InvalidArgument`] if `index >= self.total_steps()`.
    pub fn goto(&mut self, index: usize) -> Result<bool, CliError> {
        if index >= self.steps.len() {
            return Err(CliError::InvalidArgument(format!(
                "step index {index} out of range (trace has {} state(s))",
                self.steps.len()
            )));
        }
        let moved = self.cursor != index;
        self.cursor = index;
        Ok(moved)
    }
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

fn parse_trace_step(index: usize, state_val: &Value) -> Result<TraceStep, CliError> {
    let obj = state_val.as_object().ok_or_else(|| {
        CliError::InvalidArgument(format!("state at index {index} is not a JSON object"))
    })?;
    let rule = obj
        .get(RULE_VAR)
        .and_then(Value::as_str)
        .unwrap_or("kayo::init")
        .to_owned();
    let inputs = obj
        .get(INPUTS_VAR)
        .cloned()
        .unwrap_or_else(|| Value::Array(Vec::new()));
    let events = obj.get(EVENTS_VAR).cloned();
    let mut state = BTreeMap::new();
    for (k, v) in obj {
        if k == "#meta" || k == RULE_VAR || k == INPUTS_VAR || k == EVENTS_VAR {
            continue;
        }
        state.insert(k.clone(), v.clone());
    }
    let state_json = serde_json::to_string(&state)?;
    Ok(TraceStep {
        index,
        rule,
        inputs,
        events,
        state,
        state_json,
    })
}

fn render_json<T: Serialize>(value: &T) -> Result<String, CliError> {
    let mut text = serde_json::to_string_pretty(value)?;
    text.push('\n');
    Ok(text)
}

fn render_snapshot_text(out: &mut String, snap: &DapStepSnapshot) {
    let _ = writeln!(
        out,
        "step {}/{} [{}]",
        snap.index,
        snap.total_steps.saturating_sub(1),
        snap.rule
    );
    if !snap.source_span.is_null() {
        let _ = writeln!(out, "  source_span: {}", snap.source_span);
    }
    if let Some(arr) = snap.locals.as_array()
        && !arr.is_empty()
    {
        let _ = writeln!(out, "  locals:");
        for local in arr {
            let name = local.get("name").and_then(Value::as_str).unwrap_or("?");
            let value = local.get("value").and_then(Value::as_str).unwrap_or("");
            match local.get("ty").and_then(Value::as_str) {
                Some(ty) => {
                    let _ = writeln!(out, "    {name}: {ty} = {value}");
                }
                None => {
                    let _ = writeln!(out, "    {name} = {value}");
                }
            }
        }
    }
    for (name, val) in &snap.state {
        let _ = writeln!(out, "  state.{name}: {val}");
    }
}

fn run_scripted_steps(
    session: &mut DapSession,
    script: &str,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let mut entries = Vec::new();
    for raw in script.split(',') {
        let cmd = raw.trim();
        if cmd.is_empty() {
            continue;
        }
        let lower = cmd.to_ascii_lowercase();
        let moved = match lower.as_str() {
            "next" | "step" | "stepover" | "forward" => session.step_next(),
            "back" | "stepback" | "step_back" | "prev" => session.step_back(),
            "locals" | "variables" | "vars" | "span" | "source_span" | "where" | "stack"
            | "stacktrace" | "state" | "inspect" => false,
            _ => {
                if let Some(rest) = lower
                    .strip_prefix("goto ")
                    .or_else(|| lower.strip_prefix("at "))
                {
                    let target: usize = rest.trim().parse().map_err(|_| {
                        CliError::InvalidArgument(format!(
                            "invalid step index in DAP command `{cmd}`"
                        ))
                    })?;
                    session.goto(target)?
                } else {
                    return Err(CliError::InvalidArgument(format!(
                        "unknown DAP stepping command `{cmd}`; expected next, back, locals, span, state, or goto <N>"
                    )));
                }
            }
        };
        let snapshot = session.inspect_step(session.cursor())?;
        entries.push(ScriptedStepEntry {
            command: cmd.to_owned(),
            moved,
            snapshot,
        });
    }

    let report = ScriptedStepsReport {
        spec: session.spec_path.display().to_string(),
        trace: session.trace_path.display().to_string(),
        handler: session.handler_name(),
        total_steps: session.total_steps(),
        final_index: session.cursor(),
        replay_verified: session.replay_verified,
        steps: entries,
    };

    if json_output {
        return Ok((true, render_json(&report)?));
    }

    let mut out = String::new();
    let _ = writeln!(
        out,
        "dap: {} ({} step(s), handler={})",
        report.trace, report.total_steps, report.handler
    );
    for entry in &report.steps {
        let _ = writeln!(out, ">> {}", entry.command);
        render_snapshot_text(&mut out, &entry.snapshot);
    }
    Ok((true, out))
}

enum DapReadOutcome {
    Message(Value),
    Eof,
    ParseError(String),
    InvalidFrame(String),
}

fn read_dap_message<R: BufRead>(reader: &mut R) -> Result<DapReadOutcome, CliError> {
    let mut content_length: Option<usize> = None;
    let mut saw_header = false;
    let mut line_bytes = Vec::new();
    loop {
        match read_bounded_line(reader, &mut line_bytes, MAX_DAP_HEADER_LINE_BYTES)? {
            None => {
                return Ok(if saw_header {
                    DapReadOutcome::InvalidFrame(
                        "unexpected EOF while reading DAP headers".to_owned(),
                    )
                } else {
                    DapReadOutcome::Eof
                });
            }
            Some(false) => {
                return Ok(DapReadOutcome::InvalidFrame(format!(
                    "DAP header line exceeds maximum {MAX_DAP_HEADER_LINE_BYTES} bytes"
                )));
            }
            Some(true) => {}
        }
        let Ok(line) = std::str::from_utf8(&line_bytes) else {
            return Ok(DapReadOutcome::InvalidFrame(
                "non-UTF-8 DAP header line".to_owned(),
            ));
        };
        let trimmed = line.trim_end_matches(['\r', '\n']);
        if trimmed.is_empty() {
            break;
        }
        saw_header = true;
        if let Some((name, value)) = trimmed.split_once(':')
            && name.trim().eq_ignore_ascii_case("Content-Length")
        {
            match value.trim().parse::<usize>() {
                Ok(len) if len <= MAX_DAP_FRAME_BYTES => content_length = Some(len),
                Ok(len) => {
                    return Ok(DapReadOutcome::InvalidFrame(format!(
                        "Content-Length {len} exceeds maximum {MAX_DAP_FRAME_BYTES} bytes"
                    )));
                }
                Err(_) => {
                    return Ok(DapReadOutcome::InvalidFrame(
                        "invalid Content-Length header".to_owned(),
                    ));
                }
            }
        }
    }
    let Some(len) = content_length else {
        return Ok(if saw_header {
            DapReadOutcome::InvalidFrame("missing Content-Length header".to_owned())
        } else {
            DapReadOutcome::Eof
        });
    };
    let mut buf = vec![0u8; len];
    if let Err(err) = reader.read_exact(&mut buf) {
        if err.kind() == io::ErrorKind::UnexpectedEof {
            return Ok(DapReadOutcome::InvalidFrame(
                "unexpected EOF while reading DAP message body".to_owned(),
            ));
        }
        return Err(CliError::Io(err));
    }
    match serde_json::from_slice::<Value>(&buf) {
        Ok(msg) => Ok(DapReadOutcome::Message(msg)),
        Err(err) => Ok(DapReadOutcome::ParseError(format!(
            "invalid DAP JSON payload: {err}"
        ))),
    }
}

fn write_dap_message<W: Write>(writer: &mut W, msg: &Value) -> Result<(), CliError> {
    let payload = serde_json::to_vec(msg)?;
    write!(writer, "Content-Length: {}\r\n\r\n", payload.len())?;
    writer.write_all(&payload)?;
    writer.flush()?;
    Ok(())
}

fn write_dap_response<W: Write>(
    writer: &mut W,
    seq: &mut u64,
    request_seq: u64,
    command: &str,
    success: bool,
    body_or_message: Result<Value, String>,
) -> Result<(), CliError> {
    *seq += 1;
    let msg = match body_or_message {
        Ok(body) => json!({
            "seq": *seq,
            "type": "response",
            "request_seq": request_seq,
            "success": success,
            "command": command,
            "body": body,
        }),
        Err(message) => json!({
            "seq": *seq,
            "type": "response",
            "request_seq": request_seq,
            "success": false,
            "command": command,
            "message": message,
        }),
    };
    write_dap_message(writer, &msg)
}

fn write_dap_event<W: Write>(
    writer: &mut W,
    seq: &mut u64,
    event: &str,
    body: Option<Value>,
) -> Result<(), CliError> {
    *seq += 1;
    let msg = match body {
        Some(b) => json!({
            "seq": *seq,
            "type": "event",
            "event": event,
            "body": b,
        }),
        None => json!({
            "seq": *seq,
            "type": "event",
            "event": event,
        }),
    };
    write_dap_message(writer, &msg)
}

fn dap_locals_to_variables(locals: &Value) -> Vec<Value> {
    let Some(items) = locals.as_array() else {
        return Vec::new();
    };
    items
        .iter()
        .map(|item| {
            let name = item.get("name").and_then(Value::as_str).unwrap_or("");
            let value = item
                .get("value")
                .map_or_else(String::new, |v| {
                    v.as_str().map_or_else(|| v.to_string(), str::to_owned)
                });
            let mut obj = serde_json::Map::new();
            obj.insert("name".to_owned(), json!(name));
            obj.insert("value".to_owned(), json!(value));
            if let Some(ty) = item.get("ty").and_then(Value::as_str) {
                obj.insert("type".to_owned(), json!(ty));
            }
            obj.insert("variablesReference".to_owned(), json!(0));
            Value::Object(obj)
        })
        .collect()
}

fn dap_state_to_variables(step: &TraceStep) -> Vec<Value> {
    let mut vars = Vec::with_capacity(step.state.len() + 2);
    vars.push(json!({
        "name": RULE_VAR,
        "value": step.rule,
        "type": "Str",
        "variablesReference": 0,
    }));
    vars.push(json!({
        "name": INPUTS_VAR,
        "value": step.inputs.to_string(),
        "type": "Json",
        "variablesReference": 0,
    }));
    for (k, v) in &step.state {
        vars.push(json!({
            "name": k,
            "value": v.to_string(),
            "variablesReference": 0,
        }));
    }
    vars
}

fn step_index_for_frame_id(session: &DapSession, frame_id: Option<u64>) -> usize {
    match frame_id.and_then(|id| id.checked_sub(1)).and_then(|i| usize::try_from(i).ok()) {
        Some(idx) if idx < session.total_steps() => idx,
        _ => session.cursor(),
    }
}

/// Runs the Content-Length framed Debug Adapter Protocol JSON-RPC loop against `session`.
///
/// Supports `initialize`, `launch`, `configurationDone`, `threads`, `stackTrace`, `scopes`,
/// `variables`, `next`, `stepBack`, and `disconnect`.
///
/// # Errors
///
/// Returns [`CliError`] on stream I/O or malformed framing errors.
#[expect(
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "DAP request dispatch handles each standard JSON-RPC command in one flat match"
)]
pub fn run_dap_stdio<R: BufRead, W: Write>(
    session: &mut DapSession,
    reader: &mut R,
    writer: &mut W,
) -> Result<(), CliError> {
    let mut seq: u64 = 0;
    loop {
        let msg = match read_dap_message(reader)? {
            DapReadOutcome::Message(msg) => msg,
            DapReadOutcome::Eof => break,
            DapReadOutcome::ParseError(detail) => {
                write_dap_response(writer, &mut seq, 0, "", false, Err(detail))?;
                continue;
            }
            DapReadOutcome::InvalidFrame(detail) => {
                write_dap_response(writer, &mut seq, 0, "", false, Err(detail))?;
                break;
            }
        };
        let req_seq = msg.get("seq").and_then(Value::as_u64).unwrap_or(0);
        let command = msg.get("command").and_then(Value::as_str).unwrap_or("");
        let arguments = msg.get("arguments");

        match command {
            "initialize" => {
                write_dap_response(
                    writer,
                    &mut seq,
                    req_seq,
                    command,
                    true,
                    Ok(json!({
                        "supportsStepBack": true,
                        "supportsConfigurationDoneRequest": true,
                        "supportsTerminateRequest": true,
                    })),
                )?;
                write_dap_event(writer, &mut seq, "initialized", None)?;
            }
            "launch" | "attach" => {
                if let Some(step_val) = arguments
                    .and_then(|a| a.get("step").or_else(|| a.get("at")))
                    .and_then(Value::as_u64)
                    .and_then(|n| usize::try_from(n).ok())
                    && let Err(err) = session.goto(step_val)
                {
                    write_dap_response(
                        writer,
                        &mut seq,
                        req_seq,
                        command,
                        false,
                        Err(err.to_string()),
                    )?;
                    continue;
                }
                write_dap_response(
                    writer,
                    &mut seq,
                    req_seq,
                    command,
                    true,
                    Ok(json!({
                        "machine": session.machine_name,
                        "handler": session.handler_name(),
                        "currentStep": session.cursor(),
                        "totalSteps": session.total_steps(),
                    })),
                )?;
                write_dap_event(
                    writer,
                    &mut seq,
                    "stopped",
                    Some(json!({
                        "reason": "entry",
                        "threadId": 1,
                        "allThreadsStopped": true,
                    })),
                )?;
            }
            "configurationDone" => {
                write_dap_response(writer, &mut seq, req_seq, command, true, Ok(json!({})))?;
            }
            "threads" => {
                write_dap_response(
                    writer,
                    &mut seq,
                    req_seq,
                    command,
                    true,
                    Ok(json!({
                        "threads": [{
                            "id": 1,
                            "name": format!("{} (trace)", session.machine_name),
                        }],
                    })),
                )?;
            }
            "stackTrace" => {
                let idx = session.cursor();
                match session.inspect_step(idx) {
                    Ok(snap) => {
                        let line = snap
                            .source_span
                            .get("line")
                            .and_then(Value::as_u64)
                            .unwrap_or(0);
                        let col = snap
                            .source_span
                            .get("col")
                            .and_then(Value::as_u64)
                            .unwrap_or(0);
                        let mut frame_obj = serde_json::Map::new();
                        frame_obj.insert("id".to_owned(), json!(idx + 1));
                        frame_obj.insert(
                            "name".to_owned(),
                            json!(format!("step {}: {}", snap.index, snap.rule)),
                        );
                        if let Some(resolved_source) =
                            resolve_frame_source_path(&snap.source_span, session.source_path.as_deref())
                        {
                            let source_name = resolved_source
                                .file_name()
                                .and_then(|n| n.to_str())
                                .unwrap_or("main.kayo");
                            frame_obj.insert(
                                "source".to_owned(),
                                json!({
                                    "name": source_name,
                                    "path": resolved_source.display().to_string(),
                                }),
                            );
                        }
                        frame_obj.insert("line".to_owned(), json!(line));
                        frame_obj.insert("column".to_owned(), json!(col));
                        let frame = Value::Object(frame_obj);
                        write_dap_response(
                            writer,
                            &mut seq,
                            req_seq,
                            command,
                            true,
                            Ok(json!({
                                "stackFrames": [frame],
                                "totalFrames": 1,
                            })),
                        )?;
                    }
                    Err(err) => {
                        write_dap_response(
                            writer,
                            &mut seq,
                            req_seq,
                            command,
                            false,
                            Err(err.to_string()),
                        )?;
                    }
                }
            }
            "scopes" => {
                let frame_id = arguments.and_then(|a| a.get("frameId")).and_then(Value::as_u64);
                let idx = step_index_for_frame_id(session, frame_id);
                write_dap_response(
                    writer,
                    &mut seq,
                    req_seq,
                    command,
                    true,
                    Ok(json!({
                        "scopes": [
                            {
                                "name": "Locals",
                                "variablesReference": locals_var_ref(idx),
                                "expensive": false,
                            },
                            {
                                "name": "Trace State",
                                "variablesReference": state_var_ref(idx),
                                "expensive": false,
                            },
                        ],
                    })),
                )?;
            }
            "variables" => {
                let var_ref = arguments
                    .and_then(|a| a.get("variablesReference"))
                    .and_then(Value::as_u64)
                    .unwrap_or(0);
                let result = match decode_var_ref(var_ref, session.total_steps()) {
                    Some(DapVarScope::State(idx)) => Ok(json!({
                        "variables": dap_state_to_variables(&session.steps[idx]),
                    })),
                    Some(DapVarScope::Locals(idx)) => session
                        .call_debug_view_rule("locals", idx)
                        .map(|locals| json!({ "variables": dap_locals_to_variables(&locals) }))
                        .map_err(|e| e.to_string()),
                    None => Err(format!(
                        "invalid or out-of-range variablesReference {var_ref}"
                    )),
                };
                let ok = result.is_ok();
                write_dap_response(writer, &mut seq, req_seq, command, ok, result)?;
            }
            "next" | "stepIn" | "stepOut" => {
                let moved = session.step_next();
                write_dap_response(
                    writer,
                    &mut seq,
                    req_seq,
                    command,
                    true,
                    Ok(json!({
                        "index": session.cursor(),
                        "totalSteps": session.total_steps(),
                        "moved": moved,
                    })),
                )?;
                if moved {
                    write_dap_event(
                        writer,
                        &mut seq,
                        "stopped",
                        Some(json!({
                            "reason": "step",
                            "threadId": 1,
                            "allThreadsStopped": true,
                        })),
                    )?;
                } else {
                    write_dap_event(writer, &mut seq, "terminated", Some(json!({})))?;
                }
            }
            "continue" => {
                let last = session.total_steps().saturating_sub(1);
                let _ = session.goto(last);
                write_dap_response(
                    writer,
                    &mut seq,
                    req_seq,
                    command,
                    true,
                    Ok(json!({
                        "allThreadsContinued": true,
                        "index": session.cursor(),
                        "totalSteps": session.total_steps(),
                    })),
                )?;
                write_dap_event(writer, &mut seq, "terminated", Some(json!({})))?;
            }
            "reverseContinue" => {
                let _ = session.goto(0);
                write_dap_response(
                    writer,
                    &mut seq,
                    req_seq,
                    command,
                    true,
                    Ok(json!({
                        "index": session.cursor(),
                        "totalSteps": session.total_steps(),
                    })),
                )?;
                write_dap_event(
                    writer,
                    &mut seq,
                    "stopped",
                    Some(json!({
                        "reason": "entry",
                        "threadId": 1,
                        "allThreadsStopped": true,
                    })),
                )?;
            }
            "stepBack" => {
                let moved = session.step_back();
                write_dap_response(
                    writer,
                    &mut seq,
                    req_seq,
                    command,
                    true,
                    Ok(json!({
                        "index": session.cursor(),
                        "totalSteps": session.total_steps(),
                        "moved": moved,
                    })),
                )?;
                write_dap_event(
                    writer,
                    &mut seq,
                    "stopped",
                    Some(json!({
                        "reason": "step",
                        "threadId": 1,
                        "allThreadsStopped": true,
                    })),
                )?;
            }
            "disconnect" | "terminate" => {
                write_dap_response(writer, &mut seq, req_seq, command, true, Ok(json!({})))?;
                break;
            }
            other => {
                write_dap_response(
                    writer,
                    &mut seq,
                    req_seq,
                    other,
                    false,
                    Err(format!("unsupported DAP command `{other}`")),
                )?;
            }
        }
    }
    Ok(())
}

/// Runs `kayo dap` and returns `(clean_exit, rendered_output)`.
///
/// # Errors
///
/// Returns [`CliError`] on I/O, JSON decoding, invalid arguments, handler discovery, or tool
/// execution failure.
pub fn run(args: &DapArgs, json_output: bool) -> Result<(bool, String), CliError> {
    let mut session = match DapSession::open(args)? {
        Ok(session) => session,
        Err(err) => {
            if args.stdio {
                return Err(CliError::PolicyViolation(format!(
                    "trace replay failed ({}): {err}",
                    err.kind()
                )));
            }
            if json_output {
                let report = ReplayFailureReport {
                    verified: false,
                    spec: args.spec.display().to_string(),
                    trace: args.trace.display().to_string(),
                    error_kind: err.kind().to_owned(),
                    error: err.to_string(),
                };
                return Ok((false, render_json(&report)?));
            }
            return Ok((false, format!("replay failed ({}): {err}\n", err.kind())));
        }
    };

    if args.stdio {
        let stdin = io::stdin();
        let stdout = io::stdout();
        let mut reader = stdin.lock();
        let mut writer = stdout.lock();
        run_dap_stdio(&mut session, &mut reader, &mut writer)?;
        return Ok((true, String::new()));
    }

    if let Some(script) = &args.steps {
        return run_scripted_steps(&mut session, script, json_output);
    }

    let snapshot = session.inspect_step(session.cursor())?;
    if json_output {
        return Ok((true, render_json(&snapshot)?));
    }

    let mut out = String::new();
    let _ = writeln!(
        out,
        "dap: {} ({} step(s), handler={})",
        session.trace_path.display(),
        session.total_steps(),
        session.handler_name()
    );
    render_snapshot_text(&mut out, &snapshot);
    Ok((true, out))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Cli, Command};
    use clap::Parser as _;
    use kayo_dsl::lang::core_eval::{
        EvalOutcome, MachineTraceRecorder, PreparedProgram, TraceAction,
    };
    use kayo_dsl::lang::core_ir::IntWidth;
    use kayo_dsl::lang::val::Val;
    use kayo_lang_verify::lang::itf_replay::{
        ReplayAction, ReplayItfMeta, export_replay_itf_string,
    };
    use std::io::Cursor;

    const TOY_VM_SRC: &str = r"
pub machine ToyVm {
    tapes {
        pc: U64,
        acc: U64,
    }
    states {
        Running,
        Halted,
    }
    rule add(k: U64): Running -> Running {
        pc: p => p + 1,
        acc: a => a + k,
    }
    rule mul(k: U64): Running -> Running {
        pc: p => p + 1,
        acc: a => a * k,
    }
    rule halt(code: U64): Running -> Halted {
        pc: p => p + 1,
        acc: a => a + code,
    }
}
";

    const TOY_DAP_TOOL_SRC: &str = r#"
import kayo_dap::dap::{DebugView, DapLocal, DapStepInfo};

enum VmLine {
    Op(Str),
}

enum VmDoc {
    Prog(List<VmLine>),
}

tokens VmLex {
    #[skip] Ws = "[ \t\r\n]+",
    Ident: Str = "[a-z]+",
}

grammar VmSrc: VmLex <-> VmDoc {
    VmDoc {
        lines:VmLine* <-> VmDoc::Prog(lines);
    }
    VmLine {
        Ident(name) <-> VmLine::Op(name);
    }
}

fn find_line_span(lines: List<VmLine>, rule_name: Str) -> Option<Span> {
    List::fold(lines, Option::None, |acc, line| {
        match acc {
            Option::Some(_) => acc,
            Option::None => match line {
                VmLine::Op(name) => if name == rule_name {
                    Option::Some(span_of(line))
                } else {
                    Option::None
                },
            },
        }
    })
}

fn vm_span(step: DapStepInfo) -> Option<Span> {
    match VmSrc_parse_cst("add\nmul\nhalt\n") {
        Option::Some(cst) => match cst.ast {
            VmDoc::Prog(lines) => find_line_span(lines, step.rule),
        },
        Option::None => Option::None,
    }
}

fn vm_locals(step: DapStepInfo) -> List<DapLocal> {
    [
        new DapLocal {
            name: "rule",
            value: step.rule,
            ty: Option::Some("Str"),
        },
        new DapLocal {
            name: "state",
            value: step.state_json,
            ty: Option::Some("Json"),
        },
    ]
}

pub machine ToyDap : DebugView {
    rule source_span = vm_span;
    rule locals = vm_locals;
}
"#;

    const CACHED_TOOL_SRC: &str = r#"
pub effect LookupTool {
    fn lookup(key: Str) -> Str;
}

pub machine CachedTool : LookupTool {
    tapes {
        hits: U64,
        log: List<Str>,
    }
    rule lookup(key: Str) -> Str {
        hits: h => h + 1,
        log: xs => xs ++ [key],
    } where {
        "val:" ++ key
    }
}

pub query total_hits(t: Trace<CachedTool>) -> U64 {
    t.last.tapes.hits
}

pub query logged_keys(t: Trace<CachedTool>) -> List<Str> {
    t.last.tapes.log
}
"#;

    fn write_toy_vm_fixture() -> (tempfile::TempDir, PathBuf, PathBuf) {
        let dir = tempfile::tempdir().expect("tempdir");
        let proj = dir.path().join("toy-vm");
        std::fs::create_dir_all(proj.join("src")).expect("mkdir src");
        std::fs::create_dir_all(proj.join("tools")).expect("mkdir tools");
        std::fs::write(
            proj.join("kayo.toml"),
            "[package]\nname = \"toy-vm\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\ndap = \"tools/dap.kayo\"\ncached = \"tools/cached.kayo\"\n",
        )
        .expect("kayo.toml");
        std::fs::write(proj.join("src/main.kayo"), TOY_VM_SRC).expect("main.kayo");
        std::fs::write(proj.join("tools/dap.kayo"), TOY_DAP_TOOL_SRC).expect("dap.kayo");
        std::fs::write(proj.join("tools/cached.kayo"), CACHED_TOOL_SRC).expect("cached.kayo");

        let core = elaborate_project_or_path(&proj).expect("elaborate ToyVm");
        let init_tapes = BTreeMap::from([
            ("pc".to_owned(), Val::Int(IntWidth::U64, 0)),
            ("acc".to_owned(), Val::Int(IntWidth::U64, 0)),
        ]);
        let actions = vec![
            ReplayAction::invoke("add", vec![Val::Int(IntWidth::U64, 3)]),
            ReplayAction::invoke("mul", vec![Val::Int(IntWidth::U64, 4)]),
            ReplayAction::invoke("add", vec![Val::Int(IntWidth::U64, 2)]),
            ReplayAction::invoke("halt", vec![Val::Int(IntWidth::U64, 0)]),
        ];
        let trace_actions: Vec<TraceAction<'_>> =
            actions.iter().map(ReplayAction::to_trace_action).collect();
        let trace = MachineTraceRecorder::record(
            &core,
            "ToyVm",
            init_tapes.clone(),
            &trace_actions,
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        );
        let meta = ReplayItfMeta::from_run(
            &core,
            "ToyVm",
            init_tapes,
            None,
            NormativeLimits::DEFAULT,
            actions,
            BTreeMap::new(),
        )
        .expect("replay meta");
        let itf_path = dir.path().join("toy_vm.itf.json");
        let itf_text = export_replay_itf_string(&trace, &meta).expect("export itf");
        std::fs::write(&itf_path, itf_text).expect("write itf");
        (dir, proj, itf_path)
    }

    fn frame_dap(msg: &Value) -> Vec<u8> {
        let mut buf = Vec::new();
        write_dap_message(&mut buf, msg).expect("frame DAP message");
        buf
    }

    fn read_all_dap_messages(bytes: &[u8]) -> Vec<Value> {
        let mut cursor = Cursor::new(bytes);
        let mut out = Vec::new();
        loop {
            match read_dap_message(&mut cursor).expect("read DAP frame") {
                DapReadOutcome::Message(msg) => out.push(msg),
                DapReadOutcome::Eof => break,
                DapReadOutcome::ParseError(detail) | DapReadOutcome::InvalidFrame(detail) => {
                    panic!("invalid DAP frame: {detail}")
                }
            }
        }
        out
    }

    #[test]
    fn dap_cli_toy_vm_at_steps_replay_and_staleness() {
        let (_dir, proj, itf_path) = write_toy_vm_fixture();

        let cli = Cli::try_parse_from([
            "kayo",
            "dap",
            "--spec",
            proj.to_str().expect("proj"),
            "--trace",
            itf_path.to_str().expect("itf"),
            "--at",
            "2",
            "--replay",
            "--json",
        ])
        .expect("parse dap --at");
        let Command::Dap(args) = cli.command else {
            panic!("expected Command::Dap");
        };
        let (ok, rendered) = run(&args, cli.json).expect("run dap --at 2 --replay --json");
        assert!(ok, "{rendered}");
        let v: Value = serde_json::from_str(&rendered).expect("valid JSON");
        assert_eq!(v["index"], 2);
        assert_eq!(v["total_steps"], 5);
        assert_eq!(v["rule"], "mul");
        assert_eq!(v["inputs"], json!([{ "#bigint": "4" }]));
        assert_eq!(v["state"]["acc"], json!({ "#bigint": "12" }));
        assert_eq!(v["state"]["pc"], json!({ "#bigint": "2" }));
        assert_eq!(
            v["source_span"],
            json!({ "start": 4, "end": 7, "line": 2, "col": 1 })
        );
        let locals = v["locals"].as_array().expect("locals array");
        assert_eq!(locals.len(), 2);
        assert_eq!(locals[0]["name"], "rule");
        assert_eq!(locals[0]["value"], "mul");
        assert_eq!(locals[0]["ty"], "Str");
        assert_eq!(locals[1]["name"], "state");
        assert!(
            locals[1]["value"]
                .as_str()
                .expect("state json")
                .contains("\"12\"")
        );

        let cli_steps = Cli::try_parse_from([
            "kayo",
            "dap",
            "--spec",
            proj.to_str().expect("proj"),
            "--trace",
            itf_path.to_str().expect("itf"),
            "--steps",
            "next,next,back,locals",
            "--json",
        ])
        .expect("parse dap --steps");
        let Command::Dap(steps_args) = cli_steps.command else {
            panic!("expected Command::Dap");
        };
        let (ok_steps, rendered_steps) =
            run(&steps_args, cli_steps.json).expect("run dap --steps");
        assert!(ok_steps, "{rendered_steps}");
        let sv: Value = serde_json::from_str(&rendered_steps).expect("valid steps JSON");
        assert_eq!(sv["total_steps"], 5);
        assert_eq!(sv["final_index"], 1);
        let trace_steps = sv["steps"].as_array().expect("steps array");
        assert_eq!(trace_steps.len(), 4);
        assert_eq!(trace_steps[0]["index"], 1);
        assert_eq!(trace_steps[0]["rule"], "add");
        assert_eq!(trace_steps[0]["source_span"]["line"], 1);
        assert_eq!(trace_steps[1]["index"], 2);
        assert_eq!(trace_steps[1]["rule"], "mul");
        assert_eq!(trace_steps[1]["source_span"]["line"], 2);
        assert_eq!(trace_steps[2]["index"], 1);
        assert_eq!(trace_steps[2]["rule"], "add");
        assert_eq!(trace_steps[2]["source_span"]["line"], 1);
        assert_eq!(trace_steps[3]["command"], "locals");
        assert_eq!(trace_steps[3]["index"], 1);
        assert_eq!(trace_steps[3]["locals"][0]["value"], "add");

        let mutated = TOY_VM_SRC.replace("acc: a => a + k", "acc: a => a + k + 1");
        std::fs::write(proj.join("src/main.kayo"), mutated).expect("mutate ToyVm");
        let (ok_stale, rendered_stale) =
            run(&args, true).expect("run dap --replay on mutated spec");
        assert!(!ok_stale, "{rendered_stale}");
        let stale_json: Value = serde_json::from_str(&rendered_stale).expect("stale JSON");
        assert_eq!(stale_json["verified"], false);
        assert_eq!(stale_json["error_kind"], "stale-digest");
    }

    #[test]
    fn dap_stdio_jsonrpc_steps_forward_and_back_with_debug_view() {
        let (_dir, proj, itf_path) = write_toy_vm_fixture();
        let args = DapArgs {
            spec: proj,
            trace: itf_path,
            tool: Some("dap".to_owned()),
            handler: Some("ToyDap".to_owned()),
            replay: true,
            sandbox: ToolSandboxArg::Core,
            at: None,
            steps: None,
            stdio: true,
        };
        let mut session = DapSession::open(&args)
            .expect("open session")
            .expect("replay verified");

        let requests = [
            json!({ "seq": 1, "type": "request", "command": "initialize", "arguments": { "adapterID": "kayo" } }),
            json!({ "seq": 2, "type": "request", "command": "launch", "arguments": {} }),
            json!({ "seq": 3, "type": "request", "command": "threads" }),
            json!({ "seq": 4, "type": "request", "command": "stackTrace", "arguments": { "threadId": 1 } }),
            json!({ "seq": 5, "type": "request", "command": "scopes", "arguments": { "frameId": 1 } }),
            json!({ "seq": 6, "type": "request", "command": "variables", "arguments": { "variablesReference": locals_var_ref(0) } }),
            json!({ "seq": 7, "type": "request", "command": "next", "arguments": { "threadId": 1 } }),
            json!({ "seq": 8, "type": "request", "command": "stackTrace", "arguments": { "threadId": 1 } }),
            json!({ "seq": 9, "type": "request", "command": "variables", "arguments": { "variablesReference": locals_var_ref(1) } }),
            json!({ "seq": 10, "type": "request", "command": "next", "arguments": { "threadId": 1 } }),
            json!({ "seq": 11, "type": "request", "command": "stackTrace", "arguments": { "threadId": 1 } }),
            json!({ "seq": 12, "type": "request", "command": "stepBack", "arguments": { "threadId": 1 } }),
            json!({ "seq": 13, "type": "request", "command": "stackTrace", "arguments": { "threadId": 1 } }),
            json!({ "seq": 14, "type": "request", "command": "disconnect", "arguments": {} }),
        ];
        let mut input = Vec::new();
        for req in &requests {
            input.extend(frame_dap(req));
        }
        let mut output = Vec::new();
        run_dap_stdio(&mut session, &mut Cursor::new(input), &mut output)
            .expect("run DAP stdio loop");

        let messages = read_all_dap_messages(&output);
        let resp_for = |req_seq: u64| -> &Value {
            messages
                .iter()
                .find(|m| {
                    m.get("type").and_then(Value::as_str) == Some("response")
                        && m.get("request_seq").and_then(Value::as_u64) == Some(req_seq)
                })
                .unwrap_or_else(|| panic!("missing response for request_seq {req_seq}"))
        };

        assert_eq!(resp_for(1)["success"], true);
        assert_eq!(resp_for(1)["body"]["supportsStepBack"], true);
        assert!(messages.iter().any(|m| {
            m.get("type").and_then(Value::as_str) == Some("event")
                && m.get("event").and_then(Value::as_str) == Some("initialized")
        }));
        assert_eq!(resp_for(2)["success"], true);
        assert_eq!(resp_for(3)["body"]["threads"][0]["id"], 1);

        assert_eq!(resp_for(4)["body"]["stackFrames"][0]["line"], 0);
        assert_eq!(
            resp_for(4)["body"]["stackFrames"][0]["name"],
            "step 0: kayo::init"
        );
        assert_eq!(resp_for(5)["body"]["scopes"][0]["name"], "Locals");
        assert_eq!(
            resp_for(5)["body"]["scopes"][0]["variablesReference"],
            locals_var_ref(0)
        );
        assert_eq!(
            resp_for(5)["body"]["scopes"][1]["variablesReference"],
            state_var_ref(0)
        );
        assert_eq!(resp_for(6)["body"]["variables"][0]["name"], "rule");
        assert_eq!(resp_for(6)["body"]["variables"][0]["value"], "kayo::init");

        assert_eq!(resp_for(7)["body"]["index"], 1);
        assert_eq!(resp_for(8)["body"]["stackFrames"][0]["line"], 1);
        assert_eq!(resp_for(8)["body"]["stackFrames"][0]["name"], "step 1: add");
        assert_eq!(resp_for(9)["body"]["variables"][0]["value"], "add");
        assert!(
            resp_for(9)["body"]["variables"][1]["value"]
                .as_str()
                .expect("state string")
                .contains("\"3\"")
        );

        assert_eq!(resp_for(10)["body"]["index"], 2);
        assert_eq!(resp_for(11)["body"]["stackFrames"][0]["line"], 2);
        assert_eq!(
            resp_for(11)["body"]["stackFrames"][0]["name"],
            "step 2: mul"
        );

        assert_eq!(resp_for(12)["body"]["index"], 1);
        assert_eq!(resp_for(13)["body"]["stackFrames"][0]["line"], 1);
        assert_eq!(
            resp_for(13)["body"]["stackFrames"][0]["name"],
            "step 1: add"
        );
        assert_eq!(resp_for(14)["success"], true);
    }

    #[test]
    fn stateful_tool_query_and_itf_replay_history_proof() {
        let (_dir, proj, _itf_path) = write_toy_vm_fixture();

        let handlers = discover_project_tools(&proj, Some("cached"))
            .expect("discover stateful CachedTool");
        let cached = select_handler_for_effect(&handlers, "LookupTool", None)
            .expect("select CachedTool");
        assert!(!cached.info.stateless, "CachedTool must be stateful");

        let mut tapes: Option<Value> = None;
        let keys = ["alpha", "beta", "gamma"];
        for (i, key) in keys.iter().enumerate() {
            let outcome = call_tool_rule(
                cached,
                "lookup",
                &json!([*key]),
                tapes.as_ref(),
                ToolSandbox::Core,
                NormativeLimits::DEFAULT,
            )
            .expect("invoke stateful CachedTool::lookup");
            assert_eq!(outcome.backend, "core");
            assert_eq!(outcome.result, json!(format!("val:{key}")));
            let next_tapes = outcome
                .next_tapes
                .expect("stateful handler returns updated tapes");
            assert_eq!(next_tapes["hits"], json!((i + 1) as u64));
            assert_eq!(next_tapes["log"].as_array().map(Vec::len), Some(i + 1));
            tapes = Some(next_tapes);
        }

        let init_tapes = BTreeMap::from([
            ("hits".to_owned(), Val::Int(IntWidth::U64, 0)),
            ("log".to_owned(), Val::List(Vec::new().into())),
        ]);
        let actions: Vec<ReplayAction> = keys
            .iter()
            .map(|k| ReplayAction::invoke("lookup", vec![Val::str((*k).to_owned())]))
            .collect();
        let trace_actions: Vec<TraceAction<'_>> =
            actions.iter().map(ReplayAction::to_trace_action).collect();
        let recorded = MachineTraceRecorder::record(
            &cached.core,
            &cached.info.handler,
            init_tapes.clone(),
            &trace_actions,
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        );
        assert_eq!(recorded.steps().len(), 4, "init + 3 lookup steps");

        let trace_val = Val::List(
            recorded
                .steps()
                .iter()
                .map(|s| s.state_after.clone())
                .collect::<Vec<_>>()
                .into(),
        );
        let prepared = PreparedProgram::new(&cached.core);
        let total_hits_name = cached
            .core
            .queries
            .iter()
            .find(|q| cached.core.decl_modules.source_name(&q.name) == "total_hits")
            .map(|q| q.name.as_str())
            .expect("total_hits query present");
        let logged_keys_name = cached
            .core
            .queries
            .iter()
            .find(|q| cached.core.decl_modules.source_name(&q.name) == "logged_keys")
            .map(|q| q.name.as_str())
            .expect("logged_keys query present");

        let (hits_outcome, _) = prepared.eval_query(
            total_hits_name,
            vec![trace_val.clone()],
            NormativeLimits::DEFAULT,
        );
        assert_eq!(
            hits_outcome,
            EvalOutcome::Finished(Val::Int(IntWidth::U64, 3)),
            "query total_hits over stateful tool trace"
        );
        let (keys_outcome, _) = prepared.eval_query(
            logged_keys_name,
            vec![trace_val],
            NormativeLimits::DEFAULT,
        );
        assert_eq!(
            keys_outcome,
            EvalOutcome::Finished(Val::List(
                vec![
                    Val::str("alpha".to_owned()),
                    Val::str("beta".to_owned()),
                    Val::str("gamma".to_owned()),
                ]
                .into()
            )),
            "query logged_keys over stateful tool trace"
        );

        let meta = ReplayItfMeta::from_run(
            &cached.core,
            &cached.info.handler,
            init_tapes,
            None,
            NormativeLimits::DEFAULT,
            actions,
            BTreeMap::new(),
        )
        .expect("build ReplayItfMeta for stateful CachedTool");
        let itf_text =
            export_replay_itf_string(&recorded, &meta).expect("export CachedTool ITF+replay");
        let itf: Value = serde_json::from_str(&itf_text).expect("valid ITF JSON");
        assert_eq!(itf["#meta"]["format"], "ITF");
        assert_eq!(itf["#meta"]["kayo"]["replay"]["schema"], "kayo-replay/1");
        assert_eq!(itf["states"].as_array().map(Vec::len), Some(4));
        assert_eq!(itf["states"][3]["hits"], json!({ "#bigint": "3" }));
        assert_eq!(itf["states"][3]["log"], json!(["alpha", "beta", "gamma"]));

        let replayed = replay_itf_trace(&cached.core, &itf, None)
            .expect("replay stateful tool ITF history deterministically");
        assert_eq!(replayed.steps(), recorded.steps());
    }

    #[test]
    fn dap_variable_refs_stay_disjoint_past_step_1000_and_reject_oob() {
        let (_dir, proj, itf_path) = write_toy_vm_fixture();
        let args = DapArgs {
            spec: proj,
            trace: itf_path,
            tool: Some("dap".to_owned()),
            handler: Some("ToyDap".to_owned()),
            replay: false,
            sandbox: ToolSandboxArg::Core,
            at: None,
            steps: None,
            stdio: true,
        };
        let mut session = DapSession::open(&args)
            .expect("open session")
            .expect("opened");

        // Expand session trace to 1105 steps so step 1100 would have collided with STATE_SCOPE_BASE.
        session.steps = (0..1105)
            .map(|i| {
                let mut state = BTreeMap::new();
                state.insert("step_num".to_owned(), json!(i));
                let state_json = serde_json::to_string(&state).expect("encode state");
                TraceStep {
                    index: i,
                    rule: format!("r{i}"),
                    inputs: json!([]),
                    events: None,
                    state,
                    state_json,
                }
            })
            .collect();
        session.goto(1100).expect("goto 1100");

        let requests = [
            json!({ "seq": 1, "type": "request", "command": "scopes", "arguments": { "frameId": 1101 } }),
            json!({ "seq": 2, "type": "request", "command": "variables", "arguments": { "variablesReference": locals_var_ref(1100) } }),
            json!({ "seq": 3, "type": "request", "command": "variables", "arguments": { "variablesReference": state_var_ref(1100) } }),
            json!({ "seq": 4, "type": "request", "command": "variables", "arguments": { "variablesReference": 0 } }),
            json!({ "seq": 5, "type": "request", "command": "variables", "arguments": { "variablesReference": 999_999 } }),
            json!({ "seq": 6, "type": "request", "command": "disconnect", "arguments": {} }),
        ];
        let mut input = Vec::new();
        for req in &requests {
            input.extend(frame_dap(req));
        }
        let mut output = Vec::new();
        run_dap_stdio(&mut session, &mut Cursor::new(input), &mut output).expect("run dap");
        let messages = read_all_dap_messages(&output);
        let resp_for = |req_seq: u64| -> &Value {
            messages
                .iter()
                .find(|m| {
                    m.get("type").and_then(Value::as_str) == Some("response")
                        && m.get("request_seq").and_then(Value::as_u64) == Some(req_seq)
                })
                .unwrap_or_else(|| panic!("missing response for request_seq {req_seq}"))
        };

        assert_eq!(resp_for(1)["body"]["scopes"][0]["variablesReference"], json!(2201));
        assert_eq!(resp_for(1)["body"]["scopes"][1]["variablesReference"], json!(2202));

        // Locals of step 1100 (NOT Trace State of step 100!).
        let locals_vars = resp_for(2)["body"]["variables"].as_array().expect("locals");
        assert_eq!(locals_vars[0]["name"], json!("rule"));
        assert_eq!(locals_vars[0]["value"], json!("r1100"));

        // Trace State of step 1100.
        let state_vars = resp_for(3)["body"]["variables"].as_array().expect("state");
        assert!(
            state_vars
                .iter()
                .any(|v| v["name"] == json!("step_num") && v["value"] == json!("1100")),
            "expected step 1100 state: {state_vars:?}"
        );

        // Invalid & OOB variablesReference must return clean DAP error response (not fallback).
        assert_eq!(resp_for(4)["success"], json!(false));
        assert_eq!(resp_for(5)["success"], json!(false));
    }

    #[test]
    fn dap_terminated_continue_reverse_continue_and_malformed_json_recovery() {
        let (_dir, proj, itf_path) = write_toy_vm_fixture();
        let args = DapArgs {
            spec: proj,
            trace: itf_path,
            tool: Some("dap".to_owned()),
            handler: Some("ToyDap".to_owned()),
            replay: false,
            sandbox: ToolSandboxArg::Core,
            at: None,
            steps: None,
            stdio: true,
        };
        let mut session = DapSession::open(&args)
            .expect("open session")
            .expect("opened");

        let mut input = Vec::new();
        // 1. Continue jumps to last step (4) and emits `terminated`.
        input.extend(frame_dap(&json!({ "seq": 1, "type": "request", "command": "continue", "arguments": { "threadId": 1 } })));
        // 2. `next` past last step emits `terminated` (not `stopped`).
        input.extend(frame_dap(&json!({ "seq": 2, "type": "request", "command": "next", "arguments": { "threadId": 1 } })));
        // 3. `reverseContinue` jumps back to step 0 and emits `stopped`.
        input.extend(frame_dap(&json!({ "seq": 3, "type": "request", "command": "reverseContinue", "arguments": { "threadId": 1 } })));
        // 4. Malformed JSON in a validly-framed body must NOT crash the session!
        input.extend_from_slice(b"Content-Length: 5\r\n\r\n{bad!");
        // 5. Subsequent valid request still succeeds cleanly!
        input.extend(frame_dap(&json!({ "seq": 4, "type": "request", "command": "threads" })));
        input.extend(frame_dap(&json!({ "seq": 5, "type": "request", "command": "disconnect", "arguments": {} })));

        let mut output = Vec::new();
        run_dap_stdio(&mut session, &mut Cursor::new(input), &mut output)
            .expect("malformed JSON body must recover instead of exiting with error");
        let messages = read_all_dap_messages(&output);

        let resp_for = |req_seq: u64| -> &Value {
            messages
                .iter()
                .find(|m| {
                    m.get("type").and_then(Value::as_str) == Some("response")
                        && m.get("request_seq").and_then(Value::as_u64) == Some(req_seq)
                })
                .unwrap_or_else(|| panic!("missing response for request_seq {req_seq}"))
        };

        assert_eq!(resp_for(1)["success"], json!(true));
        assert_eq!(resp_for(1)["body"]["index"], json!(4));
        assert_eq!(resp_for(2)["success"], json!(true));
        assert_eq!(resp_for(2)["body"]["moved"], json!(false));
        assert_eq!(resp_for(3)["success"], json!(true));
        assert_eq!(resp_for(3)["body"]["index"], json!(0));
        // Error response for malformed JSON frame (request_seq = 0, success = false).
        assert!(
            messages.iter().any(|m| {
                m.get("type") == Some(&json!("response"))
                    && m.get("request_seq") == Some(&json!(0))
                    && m.get("success") == Some(&json!(false))
            }),
            "expected error response for malformed JSON body: {messages:?}"
        );
        // Following `threads` request still succeeded!
        assert_eq!(resp_for(4)["success"], json!(true));
        assert_eq!(resp_for(4)["body"]["threads"][0]["id"], json!(1));

        let terminated_count = messages
            .iter()
            .filter(|m| {
                m.get("type") == Some(&json!("event"))
                    && m.get("event") == Some(&json!("terminated"))
            })
            .count();
        assert_eq!(
            terminated_count, 2,
            "expected terminated events from continue and next-at-end: {messages:?}"
        );

        // Oversized header line (> 8 KiB) returns clean error response without OOM or panic.
        let mut oversized_input = b"X-Pad: ".to_vec();
        oversized_input.extend(std::iter::repeat_n(b'A', MAX_DAP_HEADER_LINE_BYTES + 64));
        oversized_input.extend_from_slice(b"\r\n\r\n");
        let mut oversized_out = Vec::new();
        run_dap_stdio(
            &mut session,
            &mut Cursor::new(oversized_input),
            &mut oversized_out,
        )
        .expect("oversized header line must terminate cleanly with error response");
        let err_msgs = read_all_dap_messages(&oversized_out);
        assert_eq!(err_msgs.len(), 1, "{err_msgs:?}");
        assert_eq!(err_msgs[0]["success"], json!(false));
    }

    #[test]
    fn r2b_m7_dap_stack_trace_resolves_real_kayo_source_or_omits_source() {
        let (_dir, spec_dir, trace_path) = write_toy_vm_fixture();
        let expected_entry = spec_dir.join("src/main.kayo");
        assert!(expected_entry.is_file());

        // Passing directory or kayo.toml must resolve source.path to the real .kayo entry file.
        for spec_arg in [spec_dir.clone(), spec_dir.join("kayo.toml")] {
            let args = DapArgs {
                spec: spec_arg,
                trace: trace_path.clone(),
                tool: None,
                handler: None,
                replay: false,
                sandbox: ToolSandboxArg::Core,
                at: Some(1),
                steps: None,
                stdio: true,
            };
            let mut session = DapSession::open(&args)
                .expect("open dap")
                .expect("replay ok");
            let mut input = Vec::new();
            input.extend(frame_dap(&json!({
                "seq": 1, "type": "request", "command": "stackTrace", "arguments": { "threadId": 1 }
            })));
            let mut out = Vec::new();
            run_dap_stdio(&mut session, &mut Cursor::new(input), &mut out).expect("stdio");
            let msgs = read_all_dap_messages(&out);
            let frame = &msgs[0]["body"]["stackFrames"][0];
            assert_eq!(frame["source"]["name"], json!("main.kayo"), "{frame}");
            assert_eq!(
                frame["source"]["path"],
                json!(expected_entry.display().to_string()),
                "DAP stackTrace source.path must point at the .kayo source, not directory/kayo.toml: {frame}"
            );
        }

        // When no real source file is resolved, `source` must be omitted rather than pointing at kayo.toml.
        let args_missing = DapArgs {
            spec: spec_dir,
            trace: trace_path,
            tool: None,
            handler: None,
            replay: false,
            sandbox: ToolSandboxArg::Core,
            at: Some(1),
            steps: None,
            stdio: true,
        };
        let mut session = DapSession::open(&args_missing)
            .expect("open dap")
            .expect("replay ok");
        session.source_path = None;
        let mut input = Vec::new();
        input.extend(frame_dap(&json!({
            "seq": 1, "type": "request", "command": "stackTrace", "arguments": { "threadId": 1 }
        })));
        let mut out = Vec::new();
        run_dap_stdio(&mut session, &mut Cursor::new(input), &mut out).expect("stdio");
        let msgs = read_all_dap_messages(&out);
        let frame = &msgs[0]["body"]["stackFrames"][0];
        assert!(
            frame.get("source").is_none(),
            "unresolved DAP frame source must be omitted: {frame}"
        );
    }
}
