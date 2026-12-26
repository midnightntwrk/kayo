#![forbid(unsafe_code)]
//! `kayo dap`: DAP 1.6x + custom `kayo/*` time-travel debugging host backed by [`TraceEngine`],
//! optional [`CrashSession`], and `kayo_dap::dap` tool handlers (`DebugView`, `DebugResugar`,
//! `DebugMoldableView`, `DebugMultiverse`).

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::io::{self, BufRead, Write};
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;

use clap::Args;
use kayo_dsl::lang::ast::{MachineItem, TopItem};
use kayo_dsl::lang::core_eval::{
    CrashEpochTrace, CrashPhase, CrashRefinementCheck, CrashRefinementConfig, CrashSession,
    EvalOutcome, HostBudgetLimits, INIT_RULE_NAME, MachineSession, NormativeLimits,
    PreparedProgram, StepTraceEntry, TraceEnd,
};
use kayo_dsl::lang::core_ir::CoreProgram;
use kayo_dsl::lang::ide::uri_to_local_path;
use kayo_dsl::lang::manifest::KayoManifest;
use kayo_dsl::lang::project::{WasmHooks, load_project};
use kayo_dsl::lang::val::{StructVal, Val};
use kayo_dsl::lang::{
    LoadMode, elaborate_project_or_path, load_program_and_sources_confined_with_mode,
};
use kayo_lang_verify::lang::itf_export::itf_value;
use kayo_lang_verify::lang::itf_replay::{ReplayError, decode_itf_value, replay_itf_trace};
use kayo_lang_verify::lang::kayotrc::{
    KayotrcExtensions, KayotrcIncarnation, KayotrcReader, KayotrcWriteInput, WireCrashMeta,
    WireVal, is_ktrc_file, verify_ktrc_replay, write_kayotrc_bytes,
};
use kayo_lang_verify::lang::tool_provider::{ToolCallOutcome, ToolSandbox, call_tool_rule};
use kayo_lang_verify::lang::tool_registry::{
    DiscoveredToolHandler, discover_project_tools, json_args_to_vals, json_tapes_to_vals,
    select_handler_for_effect, val_to_json,
};
use kayo_lang_verify::lang::trace_engine::{
    BisectMode, DEFAULT_PROBE_MAX_STEPS, DEFAULT_QUERY_FUEL, MAX_QUERY_FUEL, NormalizedStep,
    ProbeAction, ProbeStep, ReplayProbeOptions, SummaryMode, TraceEngine, TracePredicate,
    WatchDirection, resolve_itf_state_path,
};
use serde::{Deserialize, Serialize};
use serde_json::{Map, Value, json};

use crate::CliError;
use crate::cache_adapter::default_user_cas_dir;
use crate::inspect_cmd::read_bounded_utf8;
use crate::tools_cmd::ToolSandboxArg;

const RULE_VAR: &str = "kayo::rule";
const INPUTS_VAR: &str = "kayo::inputs";
const EVENTS_VAR: &str = "kayo::events";
const INCARNATION_VAR: &str = "kayo::incarnation";

const DEBUG_VIEW_EFFECT: &str = "DebugView";
const DEBUG_RESUGAR_EFFECT: &str = "DebugResugar";
const DEBUG_MOLDABLE_VIEW_EFFECT: &str = "DebugMoldableView";
const DEBUG_MULTIVERSE_EFFECT: &str = "DebugMultiverse";

const ROOT_UNIVERSE_ID: &str = "default";

#[cfg(test)]
const MAX_DAP_HEADER_LINE_BYTES: usize = crate::jsonrpc_frame::MAX_HEADER_LINE_BYTES;
const MAX_DAP_FRAME_BYTES: usize = 16 * 1024 * 1024;
const MAX_UNIVERSES: usize = 16;
const MAX_BREAKPOINTS: usize = 256;
const MAX_FUNCTION_BREAKPOINTS: usize = 256;
const MAX_DATA_BREAKPOINTS: usize = 64;
const MAX_EVAL_EXPR_BYTES: usize = 4 * 1024;
const MAX_GOTO_TARGETS: usize = 256;
const MAX_STEP_LINE_SCAN: usize = 4 * 1024;
const MAX_BP_SCAN: usize = 4 * 1024;
const MAX_CACHED_STEPS: usize = 512;
const MAX_CACHED_FRAMES: usize = 512;
const MAX_CACHED_STEP_KINDS: usize = 512;
const MAX_FORK_PREFIX_STEPS: usize = 4 * 1024;
const MAX_FORK_PROBE_ACTIONS: usize = 2 * 1024;
const MAX_FORK_TAPE_OVERRIDES: usize = 256;
const DAP_PROBE_MAX_WORK_STEPS: u64 = 1_000_000;
const DAP_PROBE_MAX_HEAP_BYTES: usize = 32 * 1024 * 1024;
const DAP_PROBE_MAX_LIMBS: usize = 4_096;
const MAX_TIMELINE_WINDOW_STEPS: u64 = 256;
const MAX_CRASH_LOG_OPS: usize = 512;

const VAR_REF_SCOPE_BITS: u32 = 2;
const VAR_REF_FRAME_BITS: u32 = 9;
const VAR_REF_STEP_BITS: u32 = 20;
const MAX_ENCODABLE_STEPS: usize = 1 << VAR_REF_STEP_BITS;
const MAX_ENCODABLE_FRAMES: usize = 1 << VAR_REF_FRAME_BITS;
const SCOPE_TAG_LOCALS: u32 = 1;
const SCOPE_TAG_STATE: u32 = 2;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DapScopeKind {
    Locals,
    State,
}

fn encode_frame_id(step_idx: usize, frame_idx: usize) -> Option<i32> {
    if step_idx >= MAX_ENCODABLE_STEPS || frame_idx >= MAX_ENCODABLE_FRAMES {
        return None;
    }
    let step_u32 = u32::try_from(step_idx).ok()?;
    let frame_u32 = u32::try_from(frame_idx).ok()?;
    let raw = (step_u32 << VAR_REF_FRAME_BITS) | frame_u32;
    i32::try_from(raw.checked_add(1)?).ok()
}

fn decode_frame_id(frame_id: i64, total_steps: usize) -> Option<(usize, usize)> {
    if !(1..=i64::from(i32::MAX)).contains(&frame_id) {
        return None;
    }
    let raw = u32::try_from(frame_id - 1).ok()?;
    let frame_mask = (1_u32 << VAR_REF_FRAME_BITS) - 1;
    let frame_idx = usize::try_from(raw & frame_mask).ok()?;
    let step_idx = usize::try_from(raw >> VAR_REF_FRAME_BITS).ok()?;
    if step_idx >= total_steps {
        return None;
    }
    Some((step_idx, frame_idx))
}

fn encode_var_ref(step_idx: usize, frame_idx: usize, scope: DapScopeKind) -> Option<i32> {
    if step_idx >= MAX_ENCODABLE_STEPS || frame_idx >= MAX_ENCODABLE_FRAMES {
        return None;
    }
    let step_u32 = u32::try_from(step_idx).ok()?;
    let frame_u32 = u32::try_from(frame_idx).ok()?;
    let tag = match scope {
        DapScopeKind::Locals => SCOPE_TAG_LOCALS,
        DapScopeKind::State => SCOPE_TAG_STATE,
    };
    let raw = (step_u32 << (VAR_REF_FRAME_BITS + VAR_REF_SCOPE_BITS))
        | (frame_u32 << VAR_REF_SCOPE_BITS)
        | tag;
    i32::try_from(raw).ok()
}

fn decode_var_ref(var_ref: i64, total_steps: usize) -> Option<(usize, usize, DapScopeKind)> {
    if !(1..=i64::from(i32::MAX)).contains(&var_ref) {
        return None;
    }
    let raw = u32::try_from(var_ref).ok()?;
    let scope_mask = (1_u32 << VAR_REF_SCOPE_BITS) - 1;
    let scope = match raw & scope_mask {
        SCOPE_TAG_LOCALS => DapScopeKind::Locals,
        SCOPE_TAG_STATE => DapScopeKind::State,
        _ => return None,
    };
    let frame_mask = (1_u32 << VAR_REF_FRAME_BITS) - 1;
    let frame_idx = usize::try_from((raw >> VAR_REF_SCOPE_BITS) & frame_mask).ok()?;
    let step_idx = usize::try_from(raw >> (VAR_REF_FRAME_BITS + VAR_REF_SCOPE_BITS)).ok()?;
    if step_idx >= total_steps {
        return None;
    }
    Some((step_idx, frame_idx, scope))
}

/// Command-line arguments for `kayo serve dap`.
#[derive(Debug, Clone, Args)]
pub struct DapArgs {
    /// Path to a `kayo.toml` manifest or project directory containing a `DebugView` tool handler.
    #[arg(long)]
    pub spec: PathBuf,
    /// Path to an `.itf.json` or `.ktrc` trace file to step through.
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
    /// Execution sandbox backend for DAP tool calls (`core`, `auto`, `native`, `wasm`).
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
    /// Optional crash refinement name to attach an interactive [`CrashSession`] for `kayo/choices` and `kayo/fork`.
    #[arg(long)]
    pub refinement: Option<String>,
}

#[derive(Debug, Clone)]
struct TraceStep {
    index: usize,
    incarnation: u64,
    rule: String,
    inputs: Value,
    inputs_json: OnceCell<String>,
    events: Option<Value>,
    events_json: OnceCell<Option<String>>,
    state: BTreeMap<String, Value>,
    state_json: OnceCell<String>,
}

impl TraceStep {
    fn inputs_json(&self) -> Result<&str, CliError> {
        if let Some(cached) = self.inputs_json.get() {
            return Ok(cached.as_str());
        }
        let rendered = serde_json::to_string(&self.inputs)?;
        let _ = self.inputs_json.set(rendered);
        Ok(self.inputs_json.get().map_or("", String::as_str))
    }

    fn events_json(&self) -> Result<Option<&str>, CliError> {
        if let Some(cached) = self.events_json.get() {
            return Ok(cached.as_deref());
        }
        let rendered = match &self.events {
            Some(ev) => Some(serde_json::to_string(ev)?),
            None => None,
        };
        let _ = self.events_json.set(rendered);
        Ok(self.events_json.get().and_then(Option::as_deref))
    }

    fn state_json(&self) -> Result<&str, CliError> {
        if let Some(cached) = self.state_json.get() {
            return Ok(cached.as_str());
        }
        let rendered = serde_json::to_string(&self.state)?;
        let _ = self.state_json.set(rendered);
        Ok(self.state_json.get().map_or("", String::as_str))
    }
}

#[derive(Debug, Clone)]
struct RuleLocation {
    uri: String,
    span: DapSpan,
}

/// Source span attached to a DAP stack frame.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DapSpan {
    /// Start byte offset (inclusive).
    pub start: u64,
    /// End byte offset (exclusive).
    pub end: u64,
    /// 1-based line number.
    pub line: u64,
    /// 1-based column number.
    pub col: u64,
}

/// Local variable entry returned by `DebugView::frames`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DapLocal {
    /// Variable name.
    pub name: String,
    /// Rendered variable value.
    pub value: String,
    /// Optional type label.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ty: Option<String>,
    /// Optional presentation hint kind.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub presentation: Option<String>,
}

/// Stack frame returned by `DebugView::frames`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DapFrame {
    /// Human-readable frame name.
    pub name: String,
    /// Optional source URI or path.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub uri: Option<String>,
    /// Optional content digest for verifying source identity.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_digest: Option<String>,
    /// Optional source span within `uri` (or the default spec source).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub span: Option<DapSpan>,
    /// Local variables visible in this frame.
    #[serde(default)]
    pub locals: Vec<DapLocal>,
    /// Optional DAP `presentationHint` (`normal`, `label`, `subtle`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub presentation: Option<String>,
}

/// Step classification returned by optional `DebugResugar::classify_step`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum DapStepKind {
    /// Entering a logical operation or call frame.
    Enter,
    /// User-visible logical step.
    Step,
    /// Exiting a logical operation or call frame.
    Exit,
    /// Internal micro-step hidden when stepping at `"line"` granularity.
    Internal,
    /// Crash / power-loss boundary step.
    Crash,
    /// Post-crash recovery step.
    Recover,
}

/// Moldable view specification returned by optional `DebugMoldableView::views`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DapViewSpec {
    /// Stable view identifier.
    pub id: String,
    /// Human-readable view title.
    pub title: String,
    /// View kind (e.g. `"table"`, `"state_diff"`, `"graph"`).
    pub kind: String,
    /// Structured JSON payload serialized as string.
    pub payload_json: String,
}

/// Multiverse choice returned by optional `DebugMultiverse::choices` or crash/rule affordances.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DapChoice {
    /// Stable choice identifier.
    pub id: String,
    /// Human-readable choice label.
    pub label: String,
    /// Choice kind (e.g. `"crash_fault"`, `"barrier"`, `"rule_fork"`, `"fork"`).
    pub kind: String,
    /// Structured JSON payload serialized as string.
    pub payload_json: String,
}

/// Snapshot of one trace step enriched with `DebugView::frames`.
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
    /// Stack frames returned by `DebugView::frames(step)`.
    pub frames: Vec<DapFrame>,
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

#[derive(Debug, Clone, PartialEq, Eq)]
struct LineBreakpoint {
    id: i64,
    source_key: String,
    source_name: Option<String>,
    line: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct FunctionBreakpoint {
    id: i64,
    rule_name: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct DataBreakpoint {
    id: i64,
    dim_path: String,
}

#[derive(Debug, Clone)]
enum CrashReplayOp {
    Invoke {
        rule: String,
        args: Vec<Value>,
        settle: bool,
    },
    InsertBarrier(usize),
    PowerLoss {
        fault_index: usize,
        auto_recover: bool,
    },
    Reboot,
    SettleRecovery,
}

fn insert_bounded_cache<V>(cache: &mut BTreeMap<usize, V>, key: usize, value: V, cap: usize) {
    if !cache.contains_key(&key) {
        while cache.len() >= cap {
            let _ = cache.pop_first();
        }
    }
    cache.insert(key, value);
}

#[derive(Debug)]
struct DapUniverse {
    id: String,
    parent_id: Option<String>,
    fork_step: Option<usize>,
    label: Option<String>,
    engine: Box<TraceEngine>,
    total_steps: usize,
    cursor: usize,
    step_cache: BTreeMap<usize, TraceStep>,
    frame_cache: BTreeMap<usize, Vec<DapFrame>>,
    step_kind_cache: BTreeMap<usize, DapStepKind>,
    crash_refinement: Option<String>,
    crash_backed: bool,
    crash_log: Vec<CrashReplayOp>,
}

impl DapUniverse {
    #[expect(
        clippy::too_many_arguments,
        reason = "internal universe constructor bundles metadata, trace engine, and per-universe crash state"
    )]
    fn new(
        id: String,
        parent_id: Option<String>,
        fork_step: Option<usize>,
        label: Option<String>,
        engine: TraceEngine,
        initial_cursor: usize,
        crash_refinement: Option<String>,
        crash_backed: bool,
        crash_log: Vec<CrashReplayOp>,
    ) -> Result<Self, CliError> {
        let total_steps = usize::try_from(engine.total_steps()).map_err(|_| {
            CliError::InvalidArgument("trace step count exceeds addressable usize".to_owned())
        })?;
        if total_steps == 0 {
            return Err(CliError::InvalidArgument(
                "trace has zero states".to_owned(),
            ));
        }
        if initial_cursor >= total_steps {
            return Err(CliError::InvalidArgument(format!(
                "step index {initial_cursor} out of range (trace has {total_steps} state(s))"
            )));
        }
        Ok(Self {
            id,
            parent_id,
            fork_step,
            label,
            engine: Box::new(engine),
            total_steps,
            cursor: initial_cursor,
            step_cache: BTreeMap::new(),
            frame_cache: BTreeMap::new(),
            step_kind_cache: BTreeMap::new(),
            crash_refinement,
            crash_backed,
            crash_log,
        })
    }

    fn get_step(&mut self, index: usize) -> Result<&TraceStep, CliError> {
        if index >= self.total_steps {
            return Err(CliError::InvalidArgument(format!(
                "step index {index} out of range (trace has {} state(s))",
                self.total_steps
            )));
        }
        if !self.step_cache.contains_key(&index) {
            let norm = self
                .engine
                .read_step(index as u64)
                .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
            let step = normalized_to_trace_step(norm);
            insert_bounded_cache(&mut self.step_cache, index, step, MAX_CACHED_STEPS);
        }
        self.step_cache.get(&index).ok_or_else(|| {
            CliError::InvalidArgument(format!("step index {index} missing from cache"))
        })
    }

    fn peek_rule_name(&mut self, index: usize) -> Result<String, CliError> {
        if let Some(step) = self.step_cache.get(&index) {
            return Ok(step.rule.clone());
        }
        let norm = self
            .engine
            .read_step(index as u64)
            .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
        Ok(norm.rule)
    }
}

/// Stateful trace-stepping session backed by [`TraceEngine`], optional [`CrashSession`], and
/// discovered `kayo_dap::dap` tool handlers.
#[derive(Debug)]
pub struct DapSession {
    spec_path: PathBuf,
    spec_root: Option<PathBuf>,
    source_path: Option<PathBuf>,
    trace_path: PathBuf,
    machine_name: String,
    universes: Vec<DapUniverse>,
    active_universe: usize,
    next_universe_seq: u64,
    handler: DiscoveredToolHandler,
    handler_tapes: Option<Value>,
    resugar_handler: Option<DiscoveredToolHandler>,
    resugar_tapes: Option<Value>,
    moldable_handler: Option<DiscoveredToolHandler>,
    moldable_tapes: Option<Value>,
    multiverse_handler: Option<DiscoveredToolHandler>,
    multiverse_tapes: Option<Value>,
    sandbox: ToolSandbox,
    replay_verified: Option<bool>,
    spec_core: Option<Arc<CoreProgram>>,
    wasm_hooks: WasmHooks,
    rule_locations: BTreeMap<(String, String), RuleLocation>,
    rule_locations_by_name: BTreeMap<String, RuleLocation>,
    line_breakpoints: Vec<LineBreakpoint>,
    function_breakpoints: Vec<FunctionBreakpoint>,
    data_breakpoints: Vec<DataBreakpoint>,
    next_breakpoint_id: i64,
    goto_targets: BTreeMap<i32, usize>,
}

fn resolve_spec_root(spec_path: &Path) -> Option<PathBuf> {
    let dir = if spec_path.is_dir() {
        spec_path
    } else {
        let parent = spec_path.parent()?;
        if parent.as_os_str().is_empty() {
            Path::new(".")
        } else {
            parent
        }
    };
    std::fs::canonicalize(dir).ok()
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

fn has_unsafe_path_components(path: &Path) -> bool {
    path.components()
        .any(|c| matches!(c, Component::ParentDir))
}

fn resolve_confined_candidate(candidate: &Path, spec_root: Option<&Path>) -> Option<PathBuf> {
    let root = spec_root?;
    if !candidate.is_file() {
        return None;
    }
    let canon = std::fs::canonicalize(candidate).ok()?;
    canon.starts_with(root).then_some(canon)
}

fn resolve_frame_source_path(
    uri: Option<&str>,
    default_source: Option<&Path>,
    spec_root: Option<&Path>,
) -> Option<PathBuf> {
    if let Some(uri) = uri
        && !uri.is_empty()
        && !uri.contains('\0')
    {
        if let Some(local) = uri_to_local_path(uri)
            && !has_unsafe_path_components(&local)
            && let Some(confined) = resolve_confined_candidate(&local, spec_root)
        {
            return Some(confined);
        }
        let raw = PathBuf::from(uri);
        if !has_unsafe_path_components(&raw) {
            if let Some(root) = spec_root
                && raw.is_relative()
            {
                if let Some(confined) = resolve_confined_candidate(&root.join(&raw), spec_root) {
                    return Some(confined);
                }
                for ancestor in root.ancestors().skip(1).take(6) {
                    if let Some(confined) =
                        resolve_confined_candidate(&ancestor.join(&raw), spec_root)
                    {
                        return Some(confined);
                    }
                }
            }
            if let Some(confined) = resolve_confined_candidate(&raw, spec_root) {
                return Some(confined);
            }
        }
    }
    default_source.map(Path::to_path_buf)
}

fn normalized_to_trace_step(norm: NormalizedStep) -> TraceStep {
    let inputs = Value::Array(norm.inputs);
    let events = (!norm.events.is_empty()).then_some(Value::Array(norm.events));
    TraceStep {
        index: usize::try_from(norm.step).unwrap_or(usize::MAX),
        incarnation: norm.incarnation,
        rule: norm.rule,
        inputs,
        inputs_json: OnceCell::new(),
        events,
        events_json: OnceCell::new(),
        state: norm.state_vars,
        state_json: OnceCell::new(),
    }
}

fn index_spec_rule_locations(
    source_path: Option<&Path>,
    spec_root: Option<&Path>,
) -> (
    BTreeMap<(String, String), RuleLocation>,
    BTreeMap<String, RuleLocation>,
) {
    let mut by_machine_rule = BTreeMap::new();
    let mut by_name = BTreeMap::new();
    let Some(entry) = source_path else {
        return (by_machine_rule, by_name);
    };
    let Some(root) = spec_root else {
        return (by_machine_rule, by_name);
    };
    let Ok((program, sources)) = load_program_and_sources_confined_with_mode(
        entry,
        &BTreeMap::new(),
        Some(root),
        LoadMode::World1,
    ) else {
        return (by_machine_rule, by_name);
    };
    let mut mod_uris: BTreeMap<String, String> = BTreeMap::new();
    for src in sources {
        let Ok(canon) = std::fs::canonicalize(&src.file) else {
            continue;
        };
        let Ok(rel) = canon.strip_prefix(root) else {
            continue;
        };
        if rel.as_os_str().is_empty() || has_unsafe_path_components(rel) {
            continue;
        }
        mod_uris.insert(src.module, rel.display().to_string());
    }
    for mod_info in &program.modules {
        let Some(uri) = mod_uris.get(&mod_info.id) else {
            continue;
        };
        for item in &program.items[mod_info.items.clone()] {
            let TopItem::Machine(machine) = item else {
                continue;
            };
            let source_machine = program.decl_modules.source_name(&machine.name).into_owned();
            for mitem in &machine.items {
                let MachineItem::Rule(rule) = mitem else {
                    continue;
                };
                if !rule.span.is_real() {
                    continue;
                }
                let loc = RuleLocation {
                    uri: uri.clone(),
                    span: DapSpan {
                        start: rule.span.start as u64,
                        end: rule.span.end as u64,
                        line: u64::from(rule.span.line),
                        col: u64::from(rule.span.col),
                    },
                };
                by_machine_rule.insert((machine.name.clone(), rule.name.clone()), loc.clone());
                if source_machine != machine.name {
                    by_machine_rule.insert((source_machine.clone(), rule.name.clone()), loc.clone());
                }
                by_name.entry(rule.name.clone()).or_insert(loc);
            }
        }
    }
    (by_machine_rule, by_name)
}

struct CorePreparedPool {
    cores: Vec<Arc<CoreProgram>>,
}

impl CorePreparedPool {
    fn from_session(session: &DapSession) -> Self {
        let mut cores: Vec<Arc<CoreProgram>> = Vec::new();
        if session.sandbox != ToolSandbox::Core {
            return Self { cores };
        }
        let mut push_unique = |core: &Arc<CoreProgram>| {
            if !cores
                .iter()
                .any(|c| c.semantic_digest == core.semantic_digest)
            {
                cores.push(Arc::clone(core));
            }
        };
        push_unique(&session.handler.core);
        if let Some(h) = &session.resugar_handler {
            push_unique(&h.core);
        }
        if let Some(h) = &session.moldable_handler {
            push_unique(&h.core);
        }
        if let Some(h) = &session.multiverse_handler {
            push_unique(&h.core);
        }
        Self { cores }
    }

    fn prepare(&self) -> CorePreparedHandlers<'_> {
        let by_digest = self
            .cores
            .iter()
            .map(|core| (core.semantic_digest.as_str(), PreparedProgram::new(core)))
            .collect();
        CorePreparedHandlers { by_digest }
    }
}

struct CorePreparedHandlers<'a> {
    by_digest: BTreeMap<&'a str, PreparedProgram<'a>>,
}

impl<'a> CorePreparedHandlers<'a> {
    fn get(&self, core: &CoreProgram) -> Option<&PreparedProgram<'a>> {
        self.by_digest.get(core.semantic_digest.as_str())
    }
}

fn eval_outcome_to_cli_err(outcome: EvalOutcome, handler: &str, rule_name: &str) -> CliError {
    let detail = match outcome {
        EvalOutcome::Finished(_) => format!("unexpected finished outcome for `{handler}::{rule_name}`"),
        EvalOutcome::Refused(reason) => format!("tool rule `{handler}::{rule_name}` refused: {reason}"),
        EvalOutcome::Incomplete { reason } => {
            format!("tool rule `{handler}::{rule_name}` did not complete: {reason}")
        }
        EvalOutcome::SoundnessFault { reason } => {
            format!("tool rule `{handler}::{rule_name}` soundness fault: {reason}")
        }
    };
    CliError::InvalidArgument(detail)
}

fn call_tool_rule_cached(
    discovered: &DiscoveredToolHandler,
    rule_name: &str,
    args_json: &Value,
    tapes_json: Option<&Value>,
    sandbox: ToolSandbox,
    limits: NormativeLimits,
    prepared: Option<&CorePreparedHandlers<'_>>,
) -> Result<ToolCallOutcome, CliError> {
    if sandbox == ToolSandbox::Core
        && let Some(prep) = prepared.and_then(|p| p.get(&discovered.core))
        && let Some(rule) = discovered.info.rules.iter().find(|r| r.name == rule_name)
        && let Value::Array(args_slice) = args_json
    {
        if discovered.info.stateless
            && let Some(synth_fn) = rule.synthetic_fn.as_deref()
            && tapes_json.is_none_or(|v| v.as_object().is_some_and(Map::is_empty))
        {
            let vals = json_args_to_vals(&discovered.core, &discovered.info, rule_name, args_slice)?;
            let outcome = prep.eval_fn(synth_fn, vals, limits);
            return match outcome {
                EvalOutcome::Finished(val) => Ok(ToolCallOutcome {
                    backend: "core".to_owned(),
                    result: val_to_json(&val),
                    next_tapes: None,
                }),
                other => Err(eval_outcome_to_cli_err(
                    other,
                    &discovered.info.handler,
                    rule_name,
                )),
            };
        }
        if !discovered.info.stateless {
            let vals = json_args_to_vals(&discovered.core, &discovered.info, rule_name, args_slice)?;
            let empty_map = Map::new();
            let tapes_obj = match tapes_json {
                Some(Value::Object(obj)) => obj,
                None => &empty_map,
                Some(_) => {
                    return Err(CliError::InvalidArgument(format!(
                        "tapes for tool handler `{}` must be a JSON object",
                        discovered.info.handler
                    )));
                }
            };
            let init_tapes = json_tapes_to_vals(&discovered.core, &discovered.info, tapes_obj)?;
            let mut session =
                MachineSession::init(prep, &discovered.info.handler, init_tapes, limits).map_err(
                    |outcome| eval_outcome_to_cli_err(outcome, &discovered.info.handler, rule_name),
                )?;
            let fired = session.fire(rule_name, vals).map_err(|outcome| {
                eval_outcome_to_cli_err(outcome, &discovered.info.handler, rule_name)
            })?;
            let next_tapes = Value::Object(
                session
                    .tapes()
                    .iter()
                    .map(|(k, v)| (k.clone(), val_to_json(v)))
                    .collect(),
            );
            return Ok(ToolCallOutcome {
                backend: "core".to_owned(),
                result: val_to_json(&fired.returned.unwrap_or(Val::Unit)),
                next_tapes: Some(next_tapes),
            });
        }
    }
    Ok(call_tool_rule(
        discovered, rule_name, args_json, tapes_json, sandbox, limits,
    )?)
}

fn parse_step_kind_json(raw: &Value) -> Option<DapStepKind> {
    let tag = raw
        .as_str()
        .or_else(|| raw.get("variant").and_then(Value::as_str))
        .or_else(|| raw.get("tag").and_then(Value::as_str))?;
    match tag {
        "Enter" => Some(DapStepKind::Enter),
        "Step" => Some(DapStepKind::Step),
        "Exit" => Some(DapStepKind::Exit),
        "Internal" => Some(DapStepKind::Internal),
        "Crash" => Some(DapStepKind::Crash),
        "Recover" => Some(DapStepKind::Recover),
        _ => None,
    }
}

fn normalize_source_key(path: &str) -> String {
    let p = Path::new(path);
    std::fs::canonicalize(p)
        .unwrap_or_else(|_| p.to_path_buf())
        .display()
        .to_string()
}

fn source_matches(
    bp_source_key: &str,
    bp_source_name: Option<&str>,
    frame_source: Option<&Path>,
    frame_uri: Option<&str>,
) -> bool {
    if let Some(fs) = frame_source {
        let fs_key = normalize_source_key(&fs.display().to_string());
        if fs_key == bp_source_key {
            return true;
        }
        if let Some(name) = bp_source_name
            && fs.file_name().and_then(|n| n.to_str()) == Some(name)
        {
            return true;
        }
    }
    if let Some(uri) = frame_uri {
        if uri == bp_source_key {
            return true;
        }
        if let Some(name) = bp_source_name
            && Path::new(uri).file_name().and_then(|n| n.to_str()) == Some(name)
        {
            return true;
        }
    }
    false
}

fn format_eval_value(val: &Value) -> (String, &'static str) {
    if let Some(bigint) = val.get("#bigint").and_then(Value::as_str) {
        return (bigint.to_owned(), "Int");
    }
    match val {
        Value::Null => ("null".to_owned(), "Null"),
        Value::Bool(b) => (b.to_string(), "Bool"),
        Value::Number(n) => (n.to_string(), "Number"),
        Value::String(s) => (s.clone(), "Str"),
        Value::Array(_) => (val.to_string(), "Array"),
        Value::Object(_) => (val.to_string(), "Object"),
    }
}

impl DapSession {
    /// Opens an ADR-015 `.itf.json` or Tier-2 `.ktrc` trace and binds `kayo_dap::dap` tool
    /// handlers from `args.spec`.
    ///
    /// # Errors
    ///
    /// Returns [`CliError`] on I/O, JSON/KTRC decoding, invalid trace structure, or
    /// missing/ambiguous `DebugView` handler.
    pub fn open(args: &DapArgs) -> Result<Result<Self, ReplayError>, CliError> {
        let is_ktrc = is_ktrc_file(&args.trace)?;
        let replay_init = match verify_replay_if_requested(args, is_ktrc)? {
            Ok(init) => init,
            Err(err) => return Ok(Err(err)),
        };

        let engine = match replay_init.engine {
            Some(engine) => *engine,
            None => TraceEngine::open(&args.trace).map_err(|err| {
                CliError::InvalidArgument(format!("{}: {err}", args.trace.display()))
            })?,
        };
        let machine_name = engine
            .recorded_machine()
            .unwrap_or_else(|| "machine".to_owned());
        let crash_refinement = args
            .refinement
            .clone()
            .or_else(|| engine.crash_meta().and_then(|m| m.refinement.clone()));

        let initial_cursor = args.at.unwrap_or(0);
        let crash_backed = crash_refinement.is_some();
        let root_universe = DapUniverse::new(
            ROOT_UNIVERSE_ID.to_owned(),
            None,
            None,
            Some("root".to_owned()),
            engine,
            initial_cursor,
            crash_refinement,
            crash_backed,
            Vec::new(),
        )?;

        let handlers = discover_project_tools(&args.spec, args.tool.as_deref())?;
        let selected =
            select_handler_for_effect(&handlers, DEBUG_VIEW_EFFECT, args.handler.as_deref())
                .map_err(|err| CliError::InvalidArgument(err.to_string()))?
                .clone();
        let resugar_handler =
            select_handler_for_effect(&handlers, DEBUG_RESUGAR_EFFECT, None)
                .ok()
                .cloned();
        let moldable_handler =
            select_handler_for_effect(&handlers, DEBUG_MOLDABLE_VIEW_EFFECT, None)
                .ok()
                .cloned();
        let multiverse_handler =
            select_handler_for_effect(&handlers, DEBUG_MULTIVERSE_EFFECT, None)
                .ok()
                .cloned();

        let source_path = resolve_dap_source_path(&args.spec);
        let spec_root = resolve_spec_root(&args.spec);
        let (rule_locations, rule_locations_by_name) =
            index_spec_rule_locations(source_path.as_deref(), spec_root.as_deref());

        Ok(Ok(Self {
            spec_path: args.spec.clone(),
            spec_root,
            source_path,
            trace_path: args.trace.clone(),
            machine_name,
            universes: vec![root_universe],
            active_universe: 0,
            next_universe_seq: 1,
            handler: selected,
            handler_tapes: None,
            resugar_handler,
            resugar_tapes: None,
            moldable_handler,
            moldable_tapes: None,
            multiverse_handler,
            multiverse_tapes: None,
            sandbox: args.sandbox.into(),
            replay_verified: replay_init.replay_verified,
            spec_core: replay_init.spec_core,
            wasm_hooks: replay_init.wasm_hooks,
            rule_locations,
            rule_locations_by_name,
            line_breakpoints: Vec::new(),
            function_breakpoints: Vec::new(),
            data_breakpoints: Vec::new(),
            next_breakpoint_id: 1,
            goto_targets: BTreeMap::new(),
        }))
    }

    fn current_universe(&self) -> &DapUniverse {
        &self.universes[self.active_universe]
    }

    fn current_universe_mut(&mut self) -> &mut DapUniverse {
        &mut self.universes[self.active_universe]
    }

    /// Active multiverse universe identifier (starts at `"default"`).
    #[must_use]
    pub fn active_universe_id(&self) -> &str {
        &self.current_universe().id
    }

    /// Number of states in the active universe's trace.
    #[must_use]
    pub fn total_steps(&self) -> usize {
        self.current_universe().total_steps
    }

    /// Current 0-based step cursor in the active universe.
    #[must_use]
    pub fn cursor(&self) -> usize {
        self.current_universe().cursor
    }

    /// Qualified `<tool>::<handler>` name of the active `DebugView` handler.
    #[must_use]
    pub fn handler_name(&self) -> String {
        self.handler.qualified_name()
    }

    /// Attaches a crash refinement name to the active universe so `kayo/choices` and `kayo/fork`
    /// can drive a live [`CrashSession`].
    pub fn attach_crash_refinement(&mut self, refinement: impl Into<String>) {
        let univ = self.current_universe_mut();
        univ.crash_refinement = Some(refinement.into());
        univ.crash_backed = true;
        univ.crash_log.clear();
    }

    fn ensure_spec_core(&mut self) -> Result<Arc<CoreProgram>, CliError> {
        if let Some(core) = &self.spec_core {
            return Ok(Arc::clone(core));
        }
        let (core, hooks) = load_spec_with_hooks(&self.spec_path)?;
        let arc = Arc::new(core);
        self.spec_core = Some(Arc::clone(&arc));
        self.wasm_hooks = hooks;
        Ok(arc)
    }

    fn rule_location_for(&self, rule_name: &str) -> Option<&RuleLocation> {
        self.rule_locations
            .get(&(self.machine_name.clone(), rule_name.to_owned()))
            .or_else(|| self.rule_locations_by_name.get(rule_name))
    }

    fn step_arg_json(&mut self, index: usize) -> Result<Value, CliError> {
        let univ_id = self.current_universe().id.clone();
        let (rule, state_json, inputs_json, events_json, incarnation) = {
            let step = self.current_universe_mut().get_step(index)?;
            (
                step.rule.clone(),
                step.state_json()?.to_owned(),
                step.inputs_json()?.to_owned(),
                step.events_json()?.map(ToOwned::to_owned),
                step.incarnation,
            )
        };
        let (rule_uri, rule_span) = self
            .rule_location_for(&rule)
            .map_or((None, None), |loc| (Some(loc.uri.as_str()), Some(&loc.span)));
        Ok(json!([{
            "index": index as u64,
            "rule": rule,
            "state_json": state_json,
            "inputs_json": inputs_json,
            "events_json": events_json,
            "incarnation": incarnation,
            "universe_id": univ_id,
            "rule_uri": rule_uri,
            "rule_span": rule_span,
        }]))
    }

    fn call_debug_view_rule(
        &mut self,
        rule_name: &str,
        index: usize,
        prepared: Option<&CorePreparedHandlers<'_>>,
    ) -> Result<Value, CliError> {
        let arg = self.step_arg_json(index)?;
        let outcome = call_tool_rule_cached(
            &self.handler,
            rule_name,
            &arg,
            self.handler_tapes.as_ref(),
            self.sandbox,
            NormativeLimits::DEFAULT,
            prepared,
        )?;
        if outcome.next_tapes.is_some() {
            self.handler_tapes = outcome.next_tapes;
        }
        Ok(outcome.result)
    }

    fn classify_step_kind(
        &mut self,
        index: usize,
        prepared: Option<&CorePreparedHandlers<'_>>,
    ) -> Result<Option<DapStepKind>, CliError> {
        if let Some(&cached) = self.current_universe().step_kind_cache.get(&index) {
            return Ok(Some(cached));
        }
        let Some(handler) = self.resugar_handler.clone() else {
            return Ok(None);
        };
        let arg = self.step_arg_json(index)?;
        let outcome = call_tool_rule_cached(
            &handler,
            "classify_step",
            &arg,
            self.resugar_tapes.as_ref(),
            self.sandbox,
            NormativeLimits::DEFAULT,
            prepared,
        )?;
        if outcome.next_tapes.is_some() {
            self.resugar_tapes = outcome.next_tapes;
        }
        let Some(kind) = parse_step_kind_json(&outcome.result) else {
            return Ok(None);
        };
        insert_bounded_cache(
            &mut self.current_universe_mut().step_kind_cache,
            index,
            kind,
            MAX_CACHED_STEP_KINDS,
        );
        Ok(Some(kind))
    }

    fn group_label_for_step(
        &mut self,
        index: usize,
        prepared: Option<&CorePreparedHandlers<'_>>,
    ) -> Result<Option<String>, CliError> {
        let Some(handler) = self.resugar_handler.clone() else {
            return Ok(None);
        };
        let arg = self.step_arg_json(index)?;
        let outcome = call_tool_rule_cached(
            &handler,
            "group_label",
            &arg,
            self.resugar_tapes.as_ref(),
            self.sandbox,
            NormativeLimits::DEFAULT,
            prepared,
        )?;
        if outcome.next_tapes.is_some() {
            self.resugar_tapes = outcome.next_tapes;
        }
        Ok(outcome.result.as_str().map(ToOwned::to_owned))
    }

    fn moldable_views_for_step(
        &mut self,
        index: usize,
        prepared: Option<&CorePreparedHandlers<'_>>,
    ) -> Result<Vec<DapViewSpec>, CliError> {
        let Some(handler) = self.moldable_handler.clone() else {
            return Ok(Vec::new());
        };
        let arg = self.step_arg_json(index)?;
        let outcome = call_tool_rule_cached(
            &handler,
            "views",
            &arg,
            self.moldable_tapes.as_ref(),
            self.sandbox,
            NormativeLimits::DEFAULT,
            prepared,
        )?;
        if outcome.next_tapes.is_some() {
            self.moldable_tapes = outcome.next_tapes;
        }
        serde_json::from_value(outcome.result).map_err(|err| {
            CliError::InvalidArgument(format!(
                "DebugMoldableView::views returned invalid view list for step {index}: {err}"
            ))
        })
    }

    fn multiverse_choices_for_step(
        &mut self,
        index: usize,
        prepared: Option<&CorePreparedHandlers<'_>>,
    ) -> Result<Vec<DapChoice>, CliError> {
        let Some(handler) = self.multiverse_handler.clone() else {
            return Ok(Vec::new());
        };
        let arg = self.step_arg_json(index)?;
        let outcome = call_tool_rule_cached(
            &handler,
            "choices",
            &arg,
            self.multiverse_tapes.as_ref(),
            self.sandbox,
            NormativeLimits::DEFAULT,
            prepared,
        )?;
        if outcome.next_tapes.is_some() {
            self.multiverse_tapes = outcome.next_tapes;
        }
        serde_json::from_value(outcome.result).map_err(|err| {
            CliError::InvalidArgument(format!(
                "DebugMultiverse::choices returned invalid choice list for step {index}: {err}"
            ))
        })
    }

    /// Evaluates and caches `DebugView::frames` for step `index`.
    ///
    /// # Errors
    ///
    /// Returns [`CliError`] if `index` is out of range, tool evaluation fails, or the
    /// returned JSON cannot be decoded as `Vec<DapFrame>`.
    pub fn frames_for_step(&mut self, index: usize) -> Result<&[DapFrame], CliError> {
        self.frames_for_step_with(index, None)
    }

    fn frames_for_step_with(
        &mut self,
        index: usize,
        prepared: Option<&CorePreparedHandlers<'_>>,
    ) -> Result<&[DapFrame], CliError> {
        if index >= self.total_steps() {
            return Err(CliError::InvalidArgument(format!(
                "step index {index} out of range (trace has {} state(s))",
                self.total_steps()
            )));
        }
        if !self.current_universe().frame_cache.contains_key(&index) {
            let raw = self.call_debug_view_rule("frames", index, prepared)?;
            let frames: Vec<DapFrame> = serde_json::from_value(raw).map_err(|err| {
                CliError::InvalidArgument(format!(
                    "DebugView::frames returned invalid frame list for step {index}: {err}"
                ))
            })?;
            insert_bounded_cache(
                &mut self.current_universe_mut().frame_cache,
                index,
                frames,
                MAX_CACHED_FRAMES,
            );
        }
        Ok(self
            .current_universe()
            .frame_cache
            .get(&index)
            .map_or(&[], Vec::as_slice))
    }

    /// Inspects step `index` by invoking (or reading cached) `DebugView::frames`.
    ///
    /// # Errors
    ///
    /// Returns [`CliError`] if `index` is out of range or tool evaluation fails.
    pub fn inspect_step(&mut self, index: usize) -> Result<DapStepSnapshot, CliError> {
        self.inspect_step_with(index, None)
    }

    fn inspect_step_with(
        &mut self,
        index: usize,
        prepared: Option<&CorePreparedHandlers<'_>>,
    ) -> Result<DapStepSnapshot, CliError> {
        let frames = self.frames_for_step_with(index, prepared)?.to_vec();
        let total_steps = self.total_steps();
        let step = self.current_universe_mut().get_step(index)?.clone();
        Ok(DapStepSnapshot {
            index: step.index,
            total_steps,
            rule: step.rule,
            inputs: step.inputs,
            events: step.events,
            state: step.state,
            frames,
        })
    }

    /// Advances the step cursor by one if not already at the final step; returns whether it moved.
    pub fn step_next(&mut self) -> bool {
        let univ = self.current_universe_mut();
        if univ.cursor + 1 < univ.total_steps {
            univ.cursor += 1;
            true
        } else {
            false
        }
    }

    /// Moves the step cursor back by one if not already at step 0; returns whether it moved.
    pub fn step_back(&mut self) -> bool {
        let univ = self.current_universe_mut();
        if univ.cursor > 0 {
            univ.cursor -= 1;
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
        let total = self.total_steps();
        if index >= total {
            return Err(CliError::InvalidArgument(format!(
                "step index {index} out of range (trace has {total} state(s))"
            )));
        }
        let univ = self.current_universe_mut();
        let moved = univ.cursor != index;
        univ.cursor = index;
        Ok(moved)
    }

    fn frame_top_location(
        &mut self,
        index: usize,
        prepared: Option<&CorePreparedHandlers<'_>>,
    ) -> Result<Option<(Option<String>, u64)>, CliError> {
        let frames = self.frames_for_step_with(index, prepared)?;
        let Some(top) = frames.first() else {
            return Ok(None);
        };
        let Some(span) = &top.span else {
            return Ok(None);
        };
        if span.line == 0 {
            return Ok(None);
        }
        Ok(Some((top.uri.clone(), span.line)))
    }

    fn step_with_granularity(
        &mut self,
        forward: bool,
        step_out: bool,
        granularity: &str,
        prepared: Option<&CorePreparedHandlers<'_>>,
    ) -> Result<bool, CliError> {
        if !step_out && (granularity == "statement" || granularity == "instruction") {
            return Ok(if forward {
                self.step_next()
            } else {
                self.step_back()
            });
        }
        let start = self.cursor();
        let start_loc = self.frame_top_location(start, prepared)?;
        let start_group = if step_out {
            self.group_label_for_step(start, prepared)?
        } else {
            None
        };
        let total = self.total_steps();
        let mut candidate = start;
        let mut scanned = 0_usize;

        while scanned < MAX_STEP_LINE_SCAN {
            if forward {
                if candidate + 1 >= total {
                    break;
                }
                candidate += 1;
            } else {
                if candidate == 0 {
                    break;
                }
                candidate -= 1;
            }
            scanned += 1;

            if let Some(kind) = self.classify_step_kind(candidate, prepared)? {
                if kind == DapStepKind::Internal {
                    continue;
                }
                if step_out {
                    if kind == DapStepKind::Exit {
                        let _ = self.goto(candidate)?;
                        return Ok(true);
                    }
                    if start_group.is_some() {
                        let cur_group = self.group_label_for_step(candidate, prepared)?;
                        if cur_group != start_group {
                            let _ = self.goto(candidate)?;
                            return Ok(true);
                        }
                        continue;
                    }
                }
                let _ = self.goto(candidate)?;
                return Ok(true);
            }

            let cand_loc = self.frame_top_location(candidate, prepared)?;
            if start_loc.is_some() && cand_loc == start_loc {
                continue;
            }
            let _ = self.goto(candidate)?;
            return Ok(true);
        }

        if candidate != start {
            let _ = self.goto(candidate)?;
            return Ok(true);
        }
        Ok(false)
    }

    fn matching_breakpoints_at(
        &mut self,
        step_idx: usize,
        prepared: Option<&CorePreparedHandlers<'_>>,
    ) -> Result<(Vec<i64>, Option<&'static str>), CliError> {
        let mut hit_ids = Vec::new();
        let mut reason: Option<&'static str> = None;

        if !self.function_breakpoints.is_empty() {
            let rule = self.current_universe_mut().peek_rule_name(step_idx)?;
            for bp in &self.function_breakpoints {
                if bp.rule_name == rule {
                    hit_ids.push(bp.id);
                    reason.get_or_insert("function breakpoint");
                }
            }
        }

        if !self.line_breakpoints.is_empty() {
            let default_source = self.source_path.clone();
            let spec_root = self.spec_root.clone();
            let frames = self.frames_for_step_with(step_idx, prepared)?.to_vec();
            for bp in &self.line_breakpoints {
                let matched = frames.iter().any(|frame| {
                    let Some(span) = &frame.span else {
                        return false;
                    };
                    if span.line != bp.line {
                        return false;
                    }
                    let resolved = resolve_frame_source_path(
                        frame.uri.as_deref(),
                        default_source.as_deref(),
                        spec_root.as_deref(),
                    );
                    source_matches(
                        &bp.source_key,
                        bp.source_name.as_deref(),
                        resolved.as_deref(),
                        frame.uri.as_deref(),
                    )
                });
                if matched {
                    hit_ids.push(bp.id);
                    reason.get_or_insert("breakpoint");
                }
            }
        }

        Ok((hit_ids, reason))
    }

    fn nearest_data_breakpoint_hit(
        &mut self,
        from_step: usize,
        direction: WatchDirection,
    ) -> Result<Option<(usize, Vec<i64>)>, CliError> {
        if self.data_breakpoints.is_empty() {
            return Ok(None);
        }
        let bps = self.data_breakpoints.clone();
        let mut best_step: Option<usize> = None;
        let mut best_ids: Vec<i64> = Vec::new();

        for bp in &bps {
            let watch_res = self
                .current_universe_mut()
                .engine
                .watch(&bp.dim_path, from_step as u64, direction)
                .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
            let Some(m_step_u64) = watch_res.match_step else {
                continue;
            };
            let Ok(m_step) = usize::try_from(m_step_u64) else {
                continue;
            };
            let is_better = match (best_step, direction) {
                (None, _) => true,
                (Some(prev), WatchDirection::Forward) => m_step < prev,
                (Some(prev), WatchDirection::Backward) => m_step > prev,
            };
            if is_better {
                best_step = Some(m_step);
                best_ids.clear();
                best_ids.push(bp.id);
            } else if best_step == Some(m_step) {
                best_ids.push(bp.id);
            }
        }

        Ok(best_step.map(|s| (s, best_ids)))
    }

    fn build_crash_session<'a>(
        core: &'a CoreProgram,
        refinement: &str,
        crash_log: &[CrashReplayOp],
    ) -> Result<CrashSession<'a>, CliError> {
        let mut session = CrashSession::new(core, refinement, CrashRefinementConfig::default())
            .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
        for op in crash_log {
            apply_crash_op(&mut session, core, op)?;
        }
        Ok(session)
    }
}

fn apply_crash_op(
    session: &mut CrashSession<'_>,
    core: &CoreProgram,
    op: &CrashReplayOp,
) -> Result<(), CliError> {
    match op {
        CrashReplayOp::Invoke { rule, args, settle } => {
            let decoded = decode_rule_args_for_crash_session(core, session, rule, args)?;
            let _ = session
                .invoke(rule, decoded)
                .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
            if *settle {
                let _ = session
                    .settle_call()
                    .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
            }
        }
        CrashReplayOp::InsertBarrier(idx) => {
            let _ = session
                .insert_barrier(*idx)
                .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
        }
        CrashReplayOp::PowerLoss {
            fault_index,
            auto_recover,
        } => {
            let _ = session
                .power_loss(*fault_index)
                .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
            if *auto_recover {
                let _ = session
                    .reboot()
                    .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
                let _ = session
                    .settle_recovery()
                    .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
            }
        }
        CrashReplayOp::Reboot => {
            let _ = session
                .reboot()
                .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
        }
        CrashReplayOp::SettleRecovery => {
            let _ = session
                .settle_recovery()
                .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
        }
    }
    Ok(())
}

fn decode_rule_args_for_crash_session(
    core: &CoreProgram,
    session: &CrashSession<'_>,
    rule_name: &str,
    raw_args: &[Value],
) -> Result<Vec<Val>, CliError> {
    let machine_name = session
        .current_epoch_steps()
        .first()
        .and_then(|s| match &s.state_after {
            Val::Step(sv) => Some(sv.machine.as_str()),
            _ => None,
        });
    let machine = machine_name
        .and_then(|name| core.resolve_machine(name))
        .ok_or_else(|| {
            CliError::InvalidArgument(
                "cannot resolve implementation machine for CrashSession".to_owned(),
            )
        })?;
    let rule = machine
        .rules
        .iter()
        .find(|r| r.name == rule_name && !r.is_autonomous())
        .ok_or_else(|| {
            CliError::InvalidArgument(format!(
                "machine `{}` has no input rule `{rule_name}`",
                machine.name
            ))
        })?;
    let param_tys: Vec<_> = rule
        .input
        .iter()
        .chain(&rule.extra_inputs)
        .map(|(_, ty)| ty)
        .collect();
    if param_tys.len() != raw_args.len() {
        return Err(CliError::InvalidArgument(format!(
            "rule `{rule_name}` expects {} argument(s), got {}",
            param_tys.len(),
            raw_args.len()
        )));
    }
    let mut vals = Vec::with_capacity(raw_args.len());
    for (raw, ty) in raw_args.iter().zip(param_tys) {
        let val = decode_itf_value(core, ty, raw).map_err(|e| {
            CliError::InvalidArgument(format!("failed to decode argument for `{rule_name}`: {e}"))
        })?;
        vals.push(val);
    }
    Ok(vals)
}

fn crash_history_to_ktrc_bytes(
    refinement: &str,
    machine_name: &str,
    epochs: &[CrashEpochTrace],
) -> Result<Vec<u8>, String> {
    let mut steps: Vec<StepTraceEntry> = Vec::new();
    let mut step_incarnations: Vec<u64> = Vec::new();
    let mut incarnations: Vec<KayotrcIncarnation> = Vec::with_capacity(epochs.len());

    for epoch in epochs {
        let inc_id = epoch.incarnation as u64;
        let start_step = steps.len() as u64;
        let mut wire_faults = Vec::with_capacity(epoch.crash_faults.len());
        for (tape, fault) in &epoch.crash_faults {
            wire_faults.push((
                tape.clone(),
                WireVal::from_val(fault).map_err(|e| e.to_string())?,
            ));
        }

        for (step_pos, entry) in epoch.steps.iter().enumerate() {
            let is_crash_boot = epoch.incarnation > 0 && step_pos == 0;
            if is_crash_boot {
                let fault_inputs: Vec<Val> = epoch
                    .crash_faults
                    .iter()
                    .map(|(tape, fault)| {
                        Val::Struct(Arc::new(StructVal {
                            name: "CrashFault".to_owned(),
                            fields: BTreeMap::from([
                                ("tape".to_owned(), Val::Str(Arc::new(tape.clone()))),
                                ("fault".to_owned(), fault.clone()),
                            ]),
                        }))
                    })
                    .collect();
                steps.push(StepTraceEntry {
                    step_index: steps.len(),
                    rule_name: "kayo::crash".to_owned(),
                    inputs: fault_inputs,
                    state_after: entry.state_after.clone(),
                    emitted_events: entry.emitted_events.clone(),
                });
            } else {
                let mut cloned = entry.clone();
                cloned.step_index = steps.len();
                if cloned.rule_name == INIT_RULE_NAME {
                    "kayo::init".clone_into(&mut cloned.rule_name);
                }
                steps.push(cloned);
            }
            step_incarnations.push(inc_id);
        }

        if steps.len() as u64 > start_step {
            incarnations.push(KayotrcIncarnation {
                incarnation: inc_id,
                start_step,
                end_step: (steps.len() as u64) - 1,
                crash_faults: wire_faults,
            });
        }
    }

    let init_tapes = steps
        .first()
        .and_then(|s| match &s.state_after {
            Val::Step(sv) => Some(sv.tapes.clone()),
            _ => None,
        })
        .unwrap_or_default();
    let end = epochs
        .last()
        .map_or(TraceEnd::Ok, |epoch| epoch.end.clone());

    let input = KayotrcWriteInput {
        machine: machine_name.to_owned(),
        spec_digest: String::new(),
        schema: String::new(),
        source_digest: None,
        def_digests: BTreeMap::new(),
        spec_snapshot_digest: None,
        hook_tape_digests: BTreeMap::new(),
        inline_hook_cassettes: BTreeMap::new(),
        init_tapes,
        init_state: None,
        limits: NormativeLimits::DEFAULT,
        actions: Vec::new(),
        steps,
        step_incarnations,
        incarnations,
        end,
        checkpoints: Vec::new(),
        extensions: Some(KayotrcExtensions {
            crash: Some(WireCrashMeta {
                entry: String::new(),
                spec_world1_digest: String::new(),
                refinement: refinement.to_owned(),
                depth: epochs.len().saturating_sub(1) as u64,
                diagnosis: String::new(),
                observed_mismatch: String::new(),
            }),
            refinement: None,
        }),
    };
    write_kayotrc_bytes(&input).map_err(|e| e.to_string())
}

fn build_forked_itf_json(
    machine_name: &str,
    prefix: &[NormalizedStep],
    probe_steps: &[ProbeStep],
    end_kind: &str,
) -> Value {
    let mut vars: BTreeSet<String> = BTreeSet::new();
    let mut states: Vec<Value> = Vec::with_capacity(prefix.len() + probe_steps.len());

    for (idx, step) in prefix.iter().enumerate() {
        let mut obj = Map::new();
        obj.insert("#meta".to_owned(), json!({ "index": idx }));
        obj.insert(
            INCARNATION_VAR.to_owned(),
            json!({ "#bigint": step.incarnation.to_string() }),
        );
        obj.insert(RULE_VAR.to_owned(), Value::String(step.rule.clone()));
        obj.insert(INPUTS_VAR.to_owned(), Value::Array(step.inputs.clone()));
        if !step.events.is_empty() {
            obj.insert(EVENTS_VAR.to_owned(), Value::Array(step.events.clone()));
        }
        for (k, v) in &step.state_vars {
            vars.insert(k.clone());
            obj.insert(k.clone(), v.clone());
        }
        states.push(Value::Object(obj));
    }

    let base_incarnation = prefix.last().map_or(0, |s| s.incarnation);
    for step in probe_steps {
        let idx = states.len();
        let mut obj = Map::new();
        obj.insert("#meta".to_owned(), json!({ "index": idx }));
        obj.insert(
            INCARNATION_VAR.to_owned(),
            json!({ "#bigint": base_incarnation.to_string() }),
        );
        obj.insert(RULE_VAR.to_owned(), Value::String(step.rule.clone()));
        obj.insert(INPUTS_VAR.to_owned(), Value::Array(step.inputs.clone()));
        if !step.events.is_empty() {
            obj.insert(EVENTS_VAR.to_owned(), Value::Array(step.events.clone()));
        }
        for (k, v) in &step.state {
            vars.insert(k.clone());
            obj.insert(k.clone(), v.clone());
        }
        states.push(Value::Object(obj));
    }

    let mut var_list: Vec<String> = vars.into_iter().collect();
    var_list.push(RULE_VAR.to_owned());
    var_list.push(INPUTS_VAR.to_owned());

    json!({
        "#meta": {
            "format": "ITF",
            "kayo": {
                "end": { "kind": end_kind },
                "replay": {
                    "machine": machine_name,
                },
            },
        },
        "vars": var_list,
        "states": states,
    })
}

struct ReplayInitState {
    replay_verified: Option<bool>,
    spec_core: Option<Arc<CoreProgram>>,
    wasm_hooks: WasmHooks,
    engine: Option<Box<TraceEngine>>,
}

fn verify_ktrc_replay_init(
    trace_path: &Path,
    core_arc: Arc<CoreProgram>,
    wasm_hooks: WasmHooks,
) -> Result<Result<ReplayInitState, ReplayError>, CliError> {
    let mut reader = match KayotrcReader::open(trace_path) {
        Ok(reader) => Box::new(reader),
        Err(err) => {
            return Ok(Err(ReplayError::Malformed(format!(
                "invalid .ktrc archive: {err}"
            ))));
        }
    };
    match verify_ktrc_replay(
        &mut reader,
        &core_arc,
        &wasm_hooks,
        default_user_cas_dir().as_deref(),
    ) {
        Ok(()) => {
            let engine = TraceEngine::from_ktrc_reader(*reader).map_err(|err| {
                CliError::InvalidArgument(format!("{}: {err}", trace_path.display()))
            })?;
            Ok(Ok(ReplayInitState {
                replay_verified: Some(true),
                spec_core: Some(core_arc),
                wasm_hooks,
                engine: Some(Box::new(engine)),
            }))
        }
        Err(err) => Ok(Err(err)),
    }
}

fn verify_replay_if_requested(
    args: &DapArgs,
    is_ktrc: bool,
) -> Result<Result<ReplayInitState, ReplayError>, CliError> {
    if !args.replay {
        return Ok(Ok(ReplayInitState {
            replay_verified: None,
            spec_core: None,
            wasm_hooks: BTreeMap::new(),
            engine: None,
        }));
    }
    let (core, wasm_hooks) = load_spec_with_hooks(&args.spec)?;
    let core_arc = Arc::new(core);
    if is_ktrc {
        return verify_ktrc_replay_init(&args.trace, core_arc, wasm_hooks);
    }
    let text = read_bounded_utf8(&args.trace)?;
    let itf: Value = serde_json::from_str(&text)?;
    if itf["#meta"]["format"].as_str() != Some("ITF") {
        return Err(CliError::InvalidArgument(format!(
            "`{}` is not an ADR-015 ITF trace (`#meta.format != \"ITF\"`)",
            args.trace.display()
        )));
    }
    let hooks_ref = (!wasm_hooks.is_empty()).then_some(&wasm_hooks);
    match replay_itf_trace(&core_arc, &itf, hooks_ref) {
        Ok(_) => {
            let engine = TraceEngine::from_itf_json(itf).map_err(|err| {
                CliError::InvalidArgument(format!("{}: {err}", args.trace.display()))
            })?;
            Ok(Ok(ReplayInitState {
                replay_verified: Some(true),
                spec_core: Some(core_arc),
                wasm_hooks,
                engine: Some(Box::new(engine)),
            }))
        }
        Err(err) => Ok(Err(err)),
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

fn render_json<T: Serialize>(value: &T) -> Result<String, CliError> {
    let mut val = serde_json::to_value(value)?;
    if let Value::Object(ref mut map) = val {
        map.entry("schema".to_owned())
            .or_insert_with(|| Value::String("kayo-dap/1".to_owned()));
    }
    let mut text = serde_json::to_string_pretty(&val)?;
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
    for (idx, frame) in snap.frames.iter().enumerate() {
        let _ = write!(out, "  frame[{idx}]: {}", frame.name);
        if let Some(uri) = &frame.uri {
            let _ = write!(out, " ({uri})");
        }
        if let Some(span) = &frame.span {
            let _ = write!(
                out,
                " {}:{} ({}..{})",
                span.line, span.col, span.start, span.end
            );
        }
        let _ = writeln!(out);
        for local in &frame.locals {
            match &local.ty {
                Some(ty) => {
                    let _ = writeln!(out, "    {}: {ty} = {}", local.name, local.value);
                }
                None => {
                    let _ = writeln!(out, "    {} = {}", local.name, local.value);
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
    let pool = CorePreparedPool::from_session(session);
    let prepared = pool.prepare();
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
            "locals" | "variables" | "vars" | "frames" | "span" | "source_span" | "where"
            | "stack" | "stacktrace" | "state" | "inspect" => false,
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
        let snapshot = session.inspect_step_with(session.cursor(), Some(&prepared))?;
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
    Ok(
        match crate::jsonrpc_frame::read_content_length_frame(reader, "DAP", MAX_DAP_FRAME_BYTES)? {
            crate::jsonrpc_frame::FrameReadOutcome::Eof => DapReadOutcome::Eof,
            crate::jsonrpc_frame::FrameReadOutcome::Message(msg) => DapReadOutcome::Message(msg),
            crate::jsonrpc_frame::FrameReadOutcome::TruncatedBody => DapReadOutcome::InvalidFrame(
                "unexpected EOF while reading DAP message body".to_owned(),
            ),
            crate::jsonrpc_frame::FrameReadOutcome::ParseError(err) => {
                DapReadOutcome::ParseError(format!("invalid DAP JSON payload: {err}"))
            }
            crate::jsonrpc_frame::FrameReadOutcome::Oversized(msg)
            | crate::jsonrpc_frame::FrameReadOutcome::InvalidFrame(msg) => {
                DapReadOutcome::InvalidFrame(msg)
            }
        },
    )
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

fn dap_locals_to_variables(locals: &[DapLocal]) -> Vec<Value> {
    locals
        .iter()
        .map(|item| {
            let mut obj = Map::new();
            obj.insert("name".to_owned(), json!(item.name));
            obj.insert("value".to_owned(), json!(item.value));
            if let Some(ty) = &item.ty {
                obj.insert("type".to_owned(), json!(ty));
            }
            if let Some(hint) = &item.presentation {
                obj.insert("presentationHint".to_owned(), json!({ "kind": hint }));
            }
            obj.insert("variablesReference".to_owned(), json!(0));
            Value::Object(obj)
        })
        .collect()
}

fn build_dap_stack_frame(
    frame_id: i32,
    frame: &DapFrame,
    default_source: Option<&Path>,
    spec_root: Option<&Path>,
) -> Value {
    let mut frame_obj = Map::new();
    frame_obj.insert("id".to_owned(), json!(frame_id));
    frame_obj.insert("name".to_owned(), json!(frame.name));
    if let Some(resolved_source) =
        resolve_frame_source_path(frame.uri.as_deref(), default_source, spec_root)
    {
        let source_name = resolved_source
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("main.kayo");
        let mut src_obj = Map::new();
        src_obj.insert("name".to_owned(), json!(source_name));
        src_obj.insert("path".to_owned(), json!(resolved_source.display().to_string()));
        if let Some(digest) = frame.source_digest.as_deref() {
            src_obj.insert(
                "checksums".to_owned(),
                json!([{ "algorithm": "SHA256", "checksum": digest }]),
            );
            src_obj.insert("adapterData".to_owned(), json!({ "sourceDigest": digest }));
        }
        frame_obj.insert("source".to_owned(), Value::Object(src_obj));
    }
    frame_obj.insert(
        "line".to_owned(),
        json!(frame.span.as_ref().map_or(0, |s| s.line)),
    );
    frame_obj.insert(
        "column".to_owned(),
        json!(frame.span.as_ref().map_or(0, |s| s.col)),
    );
    if let Some(hint) = frame.presentation.as_deref() {
        frame_obj.insert("presentationHint".to_owned(), json!(hint));
    }
    Value::Object(frame_obj)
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

fn handle_stack_trace(
    session: &mut DapSession,
    arguments: Option<&Value>,
    prepared: Option<&CorePreparedHandlers<'_>>,
) -> Result<Value, String> {
    let idx = session.cursor();
    let default_source = session.source_path.clone();
    let spec_root = session.spec_root.clone();
    let fallback_rule = session
        .current_universe_mut()
        .get_step(idx)
        .map_err(|e| e.to_string())?
        .rule
        .clone();
    let fallback_name = format!("step {idx}: {fallback_rule}");

    let frames = session
        .frames_for_step_with(idx, prepared)
        .map_err(|e| e.to_string())?
        .to_vec();
    let mut stack_frames = Vec::with_capacity(frames.len().max(1));
    if frames.is_empty() {
        let frame_id = encode_frame_id(idx, 0)
            .ok_or_else(|| format!("step {idx} exceeds encodable DAP frameId range"))?;
        let fallback_frame = DapFrame {
            name: fallback_name,
            uri: None,
            source_digest: None,
            span: None,
            locals: Vec::new(),
            presentation: None,
        };
        stack_frames.push(build_dap_stack_frame(
            frame_id,
            &fallback_frame,
            default_source.as_deref(),
            spec_root.as_deref(),
        ));
    } else {
        for (frame_idx, frame) in frames.iter().enumerate() {
            let frame_id = encode_frame_id(idx, frame_idx).ok_or_else(|| {
                format!("frame ({idx}, {frame_idx}) exceeds encodable DAP frameId range")
            })?;
            stack_frames.push(build_dap_stack_frame(
                frame_id,
                frame,
                default_source.as_deref(),
                spec_root.as_deref(),
            ));
        }
    }

    let total_frames = stack_frames.len();
    let start_frame = arguments
        .and_then(|a| a.get("startFrame"))
        .and_then(Value::as_u64)
        .and_then(|n| usize::try_from(n).ok())
        .unwrap_or(0);
    let levels = arguments
        .and_then(|a| a.get("levels"))
        .and_then(Value::as_u64)
        .and_then(|n| usize::try_from(n).ok())
        .unwrap_or(0);
    let paged: Vec<Value> = if start_frame >= stack_frames.len() {
        Vec::new()
    } else if levels > 0 {
        stack_frames
            .into_iter()
            .skip(start_frame)
            .take(levels)
            .collect()
    } else {
        stack_frames.into_iter().skip(start_frame).collect()
    };

    Ok(json!({
        "stackFrames": paged,
        "totalFrames": total_frames,
    }))
}

fn handle_scopes(session: &DapSession, arguments: Option<&Value>) -> Result<Value, String> {
    let (step_idx, frame_idx) = match arguments.and_then(|a| a.get("frameId")) {
        Some(raw_id) => raw_id
            .as_i64()
            .and_then(|fid| decode_frame_id(fid, session.total_steps()))
            .ok_or_else(|| format!("invalid or out-of-range frameId {raw_id}"))?,
        None => (session.cursor(), 0),
    };
    let locals_ref = encode_var_ref(step_idx, frame_idx, DapScopeKind::Locals).ok_or_else(|| {
        format!(
            "scope ({step_idx}, {frame_idx}, Locals) exceeds encodable i32 variablesReference range"
        )
    })?;
    let state_ref = encode_var_ref(step_idx, frame_idx, DapScopeKind::State).ok_or_else(|| {
        format!(
            "scope ({step_idx}, {frame_idx}, State) exceeds encodable i32 variablesReference range"
        )
    })?;
    Ok(json!({
        "scopes": [
            {
                "name": "Locals",
                "variablesReference": locals_ref,
                "expensive": false,
            },
            {
                "name": "Trace State",
                "variablesReference": state_ref,
                "expensive": false,
            },
        ],
    }))
}

fn handle_variables(
    session: &mut DapSession,
    arguments: Option<&Value>,
    prepared: Option<&CorePreparedHandlers<'_>>,
) -> Result<Value, String> {
    let var_ref = arguments
        .and_then(|a| a.get("variablesReference"))
        .and_then(Value::as_i64)
        .unwrap_or(0);
    match decode_var_ref(var_ref, session.total_steps()) {
        Some((step_idx, frame_idx, DapScopeKind::State)) => {
            if frame_idx != 0 {
                let frames_len = session
                    .frames_for_step_with(step_idx, prepared)
                    .map_err(|e| e.to_string())?
                    .len();
                if frame_idx >= frames_len {
                    return Err(format!(
                        "frame index {frame_idx} out of range for step {step_idx}"
                    ));
                }
            }
            let step = session
                .current_universe_mut()
                .get_step(step_idx)
                .map_err(|e| e.to_string())?;
            Ok(json!({
                "variables": dap_state_to_variables(step),
            }))
        }
        Some((step_idx, frame_idx, DapScopeKind::Locals)) => {
            let frames = session
                .frames_for_step_with(step_idx, prepared)
                .map_err(|e| e.to_string())?;
            if frames.is_empty() && frame_idx == 0 {
                Ok(json!({ "variables": [] }))
            } else if let Some(frame) = frames.get(frame_idx) {
                Ok(json!({
                    "variables": dap_locals_to_variables(&frame.locals),
                }))
            } else {
                Err(format!(
                    "frame index {frame_idx} out of range for step {step_idx}"
                ))
            }
        }
        None => Err(format!(
            "invalid or out-of-range variablesReference {var_ref}"
        )),
    }
}

fn handle_set_breakpoints(
    session: &mut DapSession,
    arguments: Option<&Value>,
) -> Result<Value, String> {
    let args = arguments.ok_or_else(|| "missing `arguments` for setBreakpoints".to_owned())?;
    let source = args.get("source");
    let raw_path = source
        .and_then(|s| s.get("path").and_then(Value::as_str))
        .or_else(|| source.and_then(|s| s.get("name").and_then(Value::as_str)))
        .ok_or_else(|| "setBreakpoints requires `source.path` or `source.name`".to_owned())?;
    let source_key = normalize_source_key(raw_path);
    let source_name = source
        .and_then(|s| s.get("name").and_then(Value::as_str))
        .map(ToOwned::to_owned)
        .or_else(|| {
            Path::new(raw_path)
                .file_name()
                .and_then(|n| n.to_str())
                .map(ToOwned::to_owned)
        });

    session
        .line_breakpoints
        .retain(|bp| bp.source_key != source_key);

    let req_bps = args
        .get("breakpoints")
        .and_then(Value::as_array)
        .map_or(&[][..], Vec::as_slice);
    let mut response_bps = Vec::with_capacity(req_bps.len());

    for item in req_bps {
        if session.line_breakpoints.len() >= MAX_BREAKPOINTS {
            return Err(format!(
                "line breakpoint limit ({MAX_BREAKPOINTS}) exceeded"
            ));
        }
        let Some(line) = item.get("line").and_then(Value::as_u64) else {
            response_bps.push(json!({
                "verified": false,
                "message": "missing positive line number",
            }));
            continue;
        };
        let id = session.next_breakpoint_id;
        session.next_breakpoint_id += 1;
        session.line_breakpoints.push(LineBreakpoint {
            id,
            source_key: source_key.clone(),
            source_name: source_name.clone(),
            line,
        });
        response_bps.push(json!({
            "id": id,
            "verified": true,
            "line": line,
            "source": source.cloned().unwrap_or_else(|| json!({ "path": raw_path })),
        }));
    }

    Ok(json!({ "breakpoints": response_bps }))
}

fn handle_set_function_breakpoints(
    session: &mut DapSession,
    arguments: Option<&Value>,
) -> Result<Value, String> {
    let req_bps = arguments
        .and_then(|a| a.get("breakpoints"))
        .and_then(Value::as_array)
        .map_or(&[][..], Vec::as_slice);
    if req_bps.len() > MAX_FUNCTION_BREAKPOINTS {
        return Err(format!(
            "function breakpoint count exceeds limit ({MAX_FUNCTION_BREAKPOINTS})"
        ));
    }
    session.function_breakpoints.clear();
    let mut response_bps = Vec::with_capacity(req_bps.len());
    for item in req_bps {
        let Some(name) = item
            .get("name")
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
        else {
            response_bps.push(json!({
                "verified": false,
                "message": "empty rule name",
            }));
            continue;
        };
        let id = session.next_breakpoint_id;
        session.next_breakpoint_id += 1;
        session.function_breakpoints.push(FunctionBreakpoint {
            id,
            rule_name: name.to_owned(),
        });
        response_bps.push(json!({
            "id": id,
            "verified": true,
            "message": format!("rule `{name}`"),
        }));
    }
    Ok(json!({ "breakpoints": response_bps }))
}

fn handle_data_breakpoint_info(arguments: Option<&Value>) -> Value {
    let raw_name = arguments
        .and_then(|a| a.get("name"))
        .and_then(Value::as_str)
        .unwrap_or("")
        .trim();
    if raw_name.is_empty() {
        return json!({
            "dataId": Value::Null,
            "description": "empty variable name",
        });
    }
    let normalized = raw_name.strip_prefix("state.").unwrap_or(raw_name);
    json!({
        "dataId": normalized,
        "description": format!("Watch mutations on `{normalized}`"),
        "accessTypes": ["write"],
        "canPersist": true,
    })
}

fn handle_set_data_breakpoints(
    session: &mut DapSession,
    arguments: Option<&Value>,
) -> Result<Value, String> {
    let req_bps = arguments
        .and_then(|a| a.get("breakpoints"))
        .and_then(Value::as_array)
        .map_or(&[][..], Vec::as_slice);
    if req_bps.len() > MAX_DATA_BREAKPOINTS {
        return Err(format!(
            "data breakpoint count exceeds limit ({MAX_DATA_BREAKPOINTS})"
        ));
    }
    session.data_breakpoints.clear();
    let mut response_bps = Vec::with_capacity(req_bps.len());
    for item in req_bps {
        let Some(data_id) = item
            .get("dataId")
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
        else {
            response_bps.push(json!({
                "verified": false,
                "message": "empty dataId",
            }));
            continue;
        };
        let dim_path = data_id.strip_prefix("state.").unwrap_or(data_id).to_owned();
        let id = session.next_breakpoint_id;
        session.next_breakpoint_id += 1;
        session.data_breakpoints.push(DataBreakpoint {
            id,
            dim_path: dim_path.clone(),
        });
        response_bps.push(json!({
            "id": id,
            "verified": true,
            "message": format!("watch `{dim_path}`"),
        }));
    }
    Ok(json!({ "breakpoints": response_bps }))
}

fn handle_continue_request(
    session: &mut DapSession,
    prepared: Option<&CorePreparedHandlers<'_>>,
) -> Result<(Value, &'static str, Option<Value>), String> {
    let cur = session.cursor();
    let total = session.total_steps();
    let last = total.saturating_sub(1);

    let data_hit = session
        .nearest_data_breakpoint_hit(cur, WatchDirection::Forward)
        .map_err(|e| e.to_string())?;
    let target_end = data_hit.as_ref().map_or(last, |(step, _)| *step);

    let mut hit_step: Option<usize> = None;
    let mut hit_ids: Vec<i64> = Vec::new();
    let mut hit_reason: Option<&'static str> = None;
    let mut scan_budget_hit: Option<usize> = None;

    if !session.line_breakpoints.is_empty() || !session.function_breakpoints.is_empty() {
        let scan_end = target_end.min(cur.saturating_add(MAX_BP_SCAN));
        for s in (cur + 1)..=scan_end {
            let (ids, reason) = session
                .matching_breakpoints_at(s, prepared)
                .map_err(|e| e.to_string())?;
            if !ids.is_empty() {
                hit_step = Some(s);
                hit_ids = ids;
                hit_reason = reason;
                break;
            }
        }
        if hit_step.is_none() && scan_end < target_end {
            scan_budget_hit = Some(scan_end);
        }
    }

    if let Some(budget_step) = scan_budget_hit {
        let _ = session.goto(budget_step).map_err(|e| e.to_string())?;
        let resp = json!({
            "allThreadsContinued": true,
            "index": session.cursor(),
            "totalSteps": total,
            "scanLimitReached": true,
        });
        let event_body = json!({
            "reason": "pause",
            "description": format!("breakpoint scan limit ({MAX_BP_SCAN} steps) reached"),
            "threadId": 1,
            "allThreadsStopped": true,
        });
        return Ok((resp, "stopped", Some(event_body)));
    }

    if let Some((data_step, data_ids)) = data_hit {
        match hit_step {
            Some(s) if s < data_step => {}
            Some(s) if s == data_step => {
                hit_ids.extend(data_ids);
            }
            _ => {
                hit_step = Some(data_step);
                hit_ids = data_ids;
                hit_reason = Some("data breakpoint");
            }
        }
    }

    if let Some(target) = hit_step {
        let _ = session.goto(target).map_err(|e| e.to_string())?;
        let reason = hit_reason.unwrap_or("breakpoint");
        let resp = json!({
            "allThreadsContinued": true,
            "index": session.cursor(),
            "totalSteps": total,
            "hitBreakpointIds": hit_ids,
        });
        let event_body = json!({
            "reason": reason,
            "threadId": 1,
            "allThreadsStopped": true,
            "hitBreakpointIds": hit_ids,
        });
        Ok((resp, "stopped", Some(event_body)))
    } else {
        let _ = session.goto(last).map_err(|e| e.to_string())?;
        let resp = json!({
            "allThreadsContinued": true,
            "index": session.cursor(),
            "totalSteps": total,
        });
        Ok((resp, "terminated", Some(json!({}))))
    }
}

fn handle_reverse_continue_request(
    session: &mut DapSession,
    prepared: Option<&CorePreparedHandlers<'_>>,
) -> Result<(Value, Option<Value>), String> {
    let cur = session.cursor();
    let total = session.total_steps();
    if cur == 0 {
        let resp = json!({
            "index": 0,
            "totalSteps": total,
        });
        let event_body = json!({
            "reason": "entry",
            "threadId": 1,
            "allThreadsStopped": true,
        });
        return Ok((resp, Some(event_body)));
    }

    let data_hit = session
        .nearest_data_breakpoint_hit(cur - 1, WatchDirection::Backward)
        .map_err(|e| e.to_string())?;
    let target_low = data_hit.as_ref().map_or(0, |(step, _)| *step);

    let mut hit_step: Option<usize> = None;
    let mut hit_ids: Vec<i64> = Vec::new();
    let mut hit_reason: Option<&'static str> = None;
    let mut scan_budget_hit: Option<usize> = None;

    if !session.line_breakpoints.is_empty() || !session.function_breakpoints.is_empty() {
        let scan_low = target_low.max(cur.saturating_sub(MAX_BP_SCAN));
        for s in (scan_low..cur).rev() {
            let (ids, reason) = session
                .matching_breakpoints_at(s, prepared)
                .map_err(|e| e.to_string())?;
            if !ids.is_empty() {
                hit_step = Some(s);
                hit_ids = ids;
                hit_reason = reason;
                break;
            }
        }
        if hit_step.is_none() && scan_low > target_low {
            scan_budget_hit = Some(scan_low);
        }
    }

    if let Some(budget_step) = scan_budget_hit {
        let _ = session.goto(budget_step).map_err(|e| e.to_string())?;
        let resp = json!({
            "index": session.cursor(),
            "totalSteps": total,
            "scanLimitReached": true,
        });
        let event_body = json!({
            "reason": "pause",
            "description": format!("reverse breakpoint scan limit ({MAX_BP_SCAN} steps) reached"),
            "threadId": 1,
            "allThreadsStopped": true,
        });
        return Ok((resp, Some(event_body)));
    }

    if let Some((data_step, data_ids)) = data_hit {
        match hit_step {
            Some(s) if s > data_step => {}
            Some(s) if s == data_step => {
                hit_ids.extend(data_ids);
            }
            _ => {
                hit_step = Some(data_step);
                hit_ids = data_ids;
                hit_reason = Some("data breakpoint");
            }
        }
    }

    if let Some(target) = hit_step {
        let _ = session.goto(target).map_err(|e| e.to_string())?;
        let reason = hit_reason.unwrap_or("breakpoint");
        let resp = json!({
            "index": session.cursor(),
            "totalSteps": total,
            "hitBreakpointIds": hit_ids,
        });
        let event_body = json!({
            "reason": reason,
            "threadId": 1,
            "allThreadsStopped": true,
            "hitBreakpointIds": hit_ids,
        });
        Ok((resp, Some(event_body)))
    } else {
        let _ = session.goto(0).map_err(|e| e.to_string())?;
        let resp = json!({
            "index": 0,
            "totalSteps": total,
        });
        let event_body = json!({
            "reason": "entry",
            "threadId": 1,
            "allThreadsStopped": true,
        });
        Ok((resp, Some(event_body)))
    }
}

fn goto_target_for_step(
    session: &mut DapSession,
    step_u64: u64,
    prepared: Option<&CorePreparedHandlers<'_>>,
) -> Result<Value, String> {
    let total = session.total_steps();
    let step_idx = usize::try_from(step_u64)
        .map_err(|_| format!("step {step_u64} exceeds addressable range"))?;
    if step_idx >= total {
        return Err(format!(
            "goto target step {step_idx} out of range (totalSteps={total})"
        ));
    }
    let target_id = i32::try_from(step_idx.saturating_add(1))
        .map_err(|_| "goto target id exceeds i32".to_owned())?;
    let rule = session
        .current_universe_mut()
        .get_step(step_idx)
        .map_err(|e| e.to_string())?
        .rule
        .clone();
    let line = session
        .frames_for_step_with(step_idx, prepared)
        .ok()
        .and_then(|fs| fs.first())
        .and_then(|f| f.span.as_ref())
        .map_or(0, |sp| sp.line);
    session.goto_targets.insert(target_id, step_idx);
    Ok(json!({
        "targets": [{
            "id": target_id,
            "label": format!("step {step_idx}: {rule}"),
            "line": line,
            "column": 1,
        }]
    }))
}

fn handle_goto_targets(
    session: &mut DapSession,
    arguments: Option<&Value>,
    prepared: Option<&CorePreparedHandlers<'_>>,
) -> Result<Value, String> {
    session.goto_targets.clear();
    if let Some(step_u64) = arguments.and_then(|a| a.get("step")).and_then(Value::as_u64) {
        return goto_target_for_step(session, step_u64, prepared);
    }

    let total = session.total_steps();
    let line = arguments
        .and_then(|a| a.get("line"))
        .and_then(Value::as_u64)
        .ok_or_else(|| "gotoTargets requires `line` or `step`".to_owned())?;
    let source_filter = arguments
        .and_then(|a| a.get("source"))
        .and_then(|s| s.get("path").or_else(|| s.get("name")))
        .and_then(Value::as_str)
        .map(|raw| {
            let key = normalize_source_key(raw);
            let name = Path::new(raw)
                .file_name()
                .and_then(|n| n.to_str())
                .map(ToOwned::to_owned);
            (key, name)
        });

    let default_source = session.source_path.clone();
    let spec_root = session.spec_root.clone();
    let scan_limit = total.min(MAX_STEP_LINE_SCAN);
    let mut targets = Vec::new();

    for step_idx in 0..scan_limit {
        if targets.len() >= MAX_GOTO_TARGETS {
            break;
        }
        let frames = session
            .frames_for_step_with(step_idx, prepared)
            .map_err(|e| e.to_string())?
            .to_vec();
        let matched = frames.iter().find(|frame| {
            let Some(span) = &frame.span else {
                return false;
            };
            if span.line != line {
                return false;
            }
            match &source_filter {
                Some((key, name)) => {
                    let resolved = resolve_frame_source_path(
                        frame.uri.as_deref(),
                        default_source.as_deref(),
                        spec_root.as_deref(),
                    );
                    source_matches(key, name.as_deref(), resolved.as_deref(), frame.uri.as_deref())
                }
                None => true,
            }
        });
        if let Some(frame) = matched {
            let Ok(target_id) = i32::try_from(step_idx.saturating_add(1)) else {
                break;
            };
            let rule = session
                .current_universe_mut()
                .get_step(step_idx)
                .map_err(|e| e.to_string())?
                .rule
                .clone();
            session.goto_targets.insert(target_id, step_idx);
            targets.push(json!({
                "id": target_id,
                "label": format!("step {step_idx}: {rule} ({})", frame.name),
                "line": line,
                "column": frame.span.as_ref().map_or(1, |s| s.col),
            }));
        }
    }

    if targets.is_empty()
        && let Ok(step_idx) = usize::try_from(line)
        && step_idx < total
        && let Ok(target_id) = i32::try_from(step_idx.saturating_add(1))
    {
        let rule = session
            .current_universe_mut()
            .get_step(step_idx)
            .map_err(|e| e.to_string())?
            .rule
            .clone();
        session.goto_targets.insert(target_id, step_idx);
        targets.push(json!({
            "id": target_id,
            "label": format!("step {step_idx}: {rule}"),
            "line": line,
            "column": 1,
        }));
    }

    Ok(json!({ "targets": targets }))
}

fn handle_goto(session: &mut DapSession, arguments: Option<&Value>) -> Result<Value, String> {
    let step_idx = if let Some(target_id_i64) = arguments
        .and_then(|a| a.get("targetId"))
        .and_then(Value::as_i64)
    {
        let target_id = i32::try_from(target_id_i64)
            .map_err(|_| format!("invalid goto targetId {target_id_i64}"))?;
        if let Some(&mapped) = session.goto_targets.get(&target_id) {
            mapped
        } else if target_id >= 1 {
            usize::try_from(target_id - 1)
                .map_err(|_| format!("invalid goto targetId {target_id}"))?
        } else {
            return Err(format!("invalid goto targetId {target_id}"));
        }
    } else if let Some(step_u64) = arguments.and_then(|a| a.get("step")).and_then(Value::as_u64) {
        usize::try_from(step_u64).map_err(|_| format!("step {step_u64} out of range"))?
    } else {
        return Err("goto requires `targetId` or `step`".to_owned());
    };

    let _ = session.goto(step_idx).map_err(|e| e.to_string())?;
    Ok(json!({
        "index": session.cursor(),
        "totalSteps": session.total_steps(),
    }))
}

fn eval_metadata_var(step: &TraceStep, expr: &str) -> Result<Option<Value>, String> {
    match expr {
        RULE_VAR => Ok(Some(json!({
            "result": step.rule,
            "type": "Str",
            "variablesReference": 0,
        }))),
        INPUTS_VAR => Ok(Some(json!({
            "result": step.inputs_json().map_err(|e| e.to_string())?,
            "type": "Json",
            "variablesReference": 0,
        }))),
        EVENTS_VAR => Ok(Some(json!({
            "result": step.events_json().map_err(|e| e.to_string())?.unwrap_or("[]"),
            "type": "Json",
            "variablesReference": 0,
        }))),
        INCARNATION_VAR => Ok(Some(json!({
            "result": step.incarnation.to_string(),
            "type": "U64",
            "variablesReference": 0,
        }))),
        _ => Ok(None),
    }
}

fn predicate_uses_kayo_query(pred: &TracePredicate) -> bool {
    match pred {
        TracePredicate::KayoQuery { .. } => true,
        TracePredicate::And { preds } | TracePredicate::Or { preds } => {
            preds.iter().any(predicate_uses_kayo_query)
        }
        TracePredicate::Not { pred } => predicate_uses_kayo_query(pred),
        _ => false,
    }
}

fn eval_predicate_json_at(
    session: &mut DapSession,
    step_idx: usize,
    pred: &TracePredicate,
) -> Result<Value, String> {
    pred.validate().map_err(|e| e.to_string())?;
    let core_opt = if predicate_uses_kayo_query(pred) {
        Some(session.ensure_spec_core().map_err(|e| e.to_string())?)
    } else {
        session.spec_core.clone()
    };
    let step_u64 = step_idx as u64;
    let res = session
        .current_universe_mut()
        .engine
        .bisect_with_program(
            BisectMode::FirstMatch,
            pred,
            Some((step_u64, step_u64)),
            core_opt.as_deref(),
        )
        .map_err(|e| e.to_string())?;
    Ok(json!({
        "result": if res.found { "true" } else { "false" },
        "type": "Bool",
        "variablesReference": 0,
    }))
}

fn handle_evaluate(
    session: &mut DapSession,
    arguments: Option<&Value>,
    prepared: Option<&CorePreparedHandlers<'_>>,
) -> Result<Value, String> {
    let raw_expr = arguments
        .and_then(|a| a.get("expression"))
        .and_then(Value::as_str)
        .ok_or_else(|| "evaluate requires `expression`".to_owned())?;
    if raw_expr.len() > MAX_EVAL_EXPR_BYTES {
        return Err(format!(
            "expression exceeds maximum {MAX_EVAL_EXPR_BYTES} bytes"
        ));
    }
    let expr = raw_expr.trim();
    if expr.is_empty() {
        return Err("evaluate expression must be non-empty".to_owned());
    }

    let (step_idx, frame_idx) = match arguments.and_then(|a| a.get("frameId")) {
        Some(raw_id) => raw_id
            .as_i64()
            .and_then(|fid| decode_frame_id(fid, session.total_steps()))
            .ok_or_else(|| format!("invalid or out-of-range frameId {raw_id}"))?,
        None => (session.cursor(), 0),
    };

    if expr.starts_with('{')
        && let Ok(pred) = serde_json::from_str::<TracePredicate>(expr)
    {
        return eval_predicate_json_at(session, step_idx, &pred);
    }

    let step = session
        .current_universe_mut()
        .get_step(step_idx)
        .map_err(|e| e.to_string())?
        .clone();

    if expr == "state" {
        let state_ref = encode_var_ref(step_idx, frame_idx, DapScopeKind::State).unwrap_or(0);
        return Ok(json!({
            "result": step.state_json().map_err(|e| e.to_string())?,
            "type": "Object",
            "variablesReference": state_ref,
        }));
    }

    if let Some(meta_resp) = eval_metadata_var(&step, expr)? {
        return Ok(meta_resp);
    }

    let dim_path = expr.strip_prefix("state.").unwrap_or(expr);
    if let Some(val) = resolve_itf_state_path(&step.state, dim_path) {
        let (rendered, ty) = format_eval_value(val);
        return Ok(json!({
            "result": rendered,
            "type": ty,
            "variablesReference": 0,
        }));
    }

    if let Ok(frames) = session.frames_for_step_with(step_idx, prepared)
        && let Some(frame) = frames.get(frame_idx)
        && let Some(local) = frame.locals.iter().find(|l| l.name == expr)
    {
        return Ok(json!({
            "result": local.value,
            "type": local.ty.as_deref().unwrap_or("Str"),
            "variablesReference": 0,
        }));
    }

    if let Ok(core) = session.ensure_spec_core() {
        let pred = TracePredicate::KayoQuery {
            expr: expr.to_owned(),
            max_fuel: Some(DEFAULT_QUERY_FUEL),
        };
        let step_u64 = step_idx as u64;
        if let Ok(res) = session.current_universe_mut().engine.bisect_with_program(
            BisectMode::FirstMatch,
            &pred,
            Some((step_u64, step_u64)),
            Some(&core),
        ) {
            return Ok(json!({
                "result": if res.found { "true" } else { "false" },
                "type": "Bool",
                "variablesReference": 0,
            }));
        }
    }

    Err(format!("could not evaluate `{expr}` at step {step_idx}"))
}

fn handle_kayo_timeline(
    session: &mut DapSession,
    arguments: Option<&Value>,
) -> Result<Value, String> {
    let mode = match arguments.and_then(|a| a.get("mode")).and_then(Value::as_str) {
        Some("incarnations") => SummaryMode::Incarnations,
        Some("phases") => SummaryMode::Phases,
        Some("rules") => SummaryMode::Rules,
        Some("window") => {
            let start = arguments
                .and_then(|a| a.get("start"))
                .and_then(Value::as_u64)
                .unwrap_or(0);
            let max_end = start.saturating_add(MAX_TIMELINE_WINDOW_STEPS.saturating_sub(1));
            let end = arguments
                .and_then(|a| a.get("end"))
                .and_then(Value::as_u64)
                .unwrap_or_else(|| session.total_steps().saturating_sub(1) as u64)
                .min(max_end);
            SummaryMode::Window { start, end }
        }
        _ => SummaryMode::Overview,
    };

    let summary = session
        .current_universe_mut()
        .engine
        .summarize(mode)
        .map_err(|e| e.to_string())?;
    let active_idx = session.active_universe;
    let universes: Vec<Value> = session
        .universes
        .iter()
        .enumerate()
        .map(|(idx, u)| {
            json!({
                "id": u.id,
                "parentId": u.parent_id,
                "forkStep": u.fork_step,
                "label": u.label,
                "totalSteps": u.total_steps,
                "currentStep": u.cursor,
                "active": idx == active_idx,
            })
        })
        .collect();

    Ok(json!({
        "universeId": session.active_universe_id(),
        "currentStep": session.cursor(),
        "totalSteps": session.total_steps(),
        "machine": summary.machine.unwrap_or_else(|| session.machine_name.clone()),
        "sourceKind": summary.source_kind,
        "vars": summary.vars,
        "end": summary.end,
        "crashMeta": summary.crash_meta,
        "ruleHistogram": summary.rule_histogram,
        "incarnations": summary.incarnations,
        "phases": summary.phases,
        "changedDims": summary.changed_dims,
        "windowSteps": summary.window_steps,
        "universes": universes,
    }))
}

fn append_crash_session_choices(session: &mut DapSession, choices: &mut Vec<Value>) {
    let univ = session.current_universe();
    if !univ.crash_backed {
        return;
    }
    if !univ.crash_log.is_empty() && univ.cursor + 1 != univ.total_steps {
        return;
    }
    let Some(refinement) = univ.crash_refinement.clone() else {
        return;
    };
    let crash_log = univ.crash_log.clone();
    let Ok(core) = session.ensure_spec_core() else {
        return;
    };
    let Ok(crash_session) = DapSession::build_crash_session(&core, &refinement, &crash_log) else {
        return;
    };
    for b in crash_session.barriers() {
        let payload = json!({
            "barrierIndex": b.index,
            "tape": b.tape,
            "rule": b.rule,
        });
        choices.push(json!({
            "id": format!("barrier:{}", b.index),
            "label": format!("Insert barrier {}.{}", b.tape, b.rule),
            "kind": "barrier",
            "payloadJson": payload.to_string(),
            "payload": payload,
        }));
    }
    for fault in crash_session.crash_faults() {
        let fault_entries: Vec<Value> = fault
            .faults
            .iter()
            .map(|(tape, val)| json!({ "tape": tape, "fault": itf_value(val) }))
            .collect();
        let payload = json!({
            "faultIndex": fault.index,
            "faults": fault_entries,
            "resultingState": itf_value(&fault.resulting_state),
        });
        choices.push(json!({
            "id": format!("crash_fault:{}", fault.index),
            "label": format!("Inject power loss (fault #{})", fault.index),
            "kind": "crash_fault",
            "payloadJson": payload.to_string(),
            "payload": payload,
        }));
    }
    match crash_session.phase() {
        CrashPhase::Down => {
            let payload = json!({ "kind": "reboot" });
            choices.push(json!({
                "id": "crash:reboot",
                "label": "Reboot into recovery typestate",
                "kind": "reboot",
                "payloadJson": payload.to_string(),
                "payload": payload,
            }));
        }
        CrashPhase::Recovering => {
            let payload = json!({ "kind": "settle_recovery" });
            choices.push(json!({
                "id": "crash:settle_recovery",
                "label": "Settle automatic recovery",
                "kind": "settle_recovery",
                "payloadJson": payload.to_string(),
                "payload": payload,
            }));
        }
        CrashPhase::Up => {}
    }
}

fn handle_kayo_choices(
    session: &mut DapSession,
    arguments: Option<&Value>,
    prepared: Option<&CorePreparedHandlers<'_>>,
) -> Result<Value, String> {
    let step_idx = arguments
        .and_then(|a| a.get("step"))
        .and_then(Value::as_u64)
        .and_then(|n| usize::try_from(n).ok())
        .unwrap_or_else(|| session.cursor());
    if step_idx >= session.total_steps() {
        return Err(format!(
            "step index {step_idx} out of range (totalSteps={})",
            session.total_steps()
        ));
    }

    let mut choices: Vec<Value> = Vec::new();
    let tool_choices = session
        .multiverse_choices_for_step(step_idx, prepared)
        .map_err(|e| e.to_string())?;
    for c in tool_choices {
        let parsed = serde_json::from_str::<Value>(&c.payload_json).ok();
        choices.push(json!({
            "id": c.id,
            "label": c.label,
            "kind": c.kind,
            "payloadJson": c.payload_json,
            "payload": parsed,
        }));
    }

    append_crash_session_choices(session, &mut choices);

    if let Ok(core) = session.ensure_spec_core()
        && let Ok(machine) = session
            .current_universe()
            .engine
            .resolve_target_machine(&core, Some(&session.machine_name))
            .or_else(|_| {
                session
                    .current_universe()
                    .engine
                    .resolve_target_machine(&core, None)
            })
    {
        for rule in machine.rules.iter().filter(|r| !r.is_autonomous()) {
            let params: Vec<Value> = rule
                .input
                .iter()
                .chain(&rule.extra_inputs)
                .map(|(name, ty)| json!({ "name": name, "type": format!("{ty:?}") }))
                .collect();
            let payload = json!({
                "machine": machine.name,
                "rule": rule.name,
                "params": params,
            });
            choices.push(json!({
                "id": format!("rule:{}", rule.name),
                "label": format!("Fork at step {step_idx} and invoke `{}`", rule.name),
                "kind": "rule_fork",
                "payloadJson": payload.to_string(),
                "payload": payload,
            }));
        }
    }

    let fork_payload = json!({ "step": step_idx, "guided": true });
    choices.push(json!({
        "id": format!("fork:{step_idx}"),
        "label": format!("Fork counterfactual universe at step {step_idx}"),
        "kind": "fork",
        "payloadJson": fork_payload.to_string(),
        "payload": fork_payload,
    }));

    Ok(json!({
        "universeId": session.active_universe_id(),
        "step": step_idx,
        "choices": choices,
    }))
}

fn parse_crash_action(val: &Value) -> Result<CrashReplayOp, String> {
    let kind = val
        .get("kind")
        .and_then(Value::as_str)
        .ok_or_else(|| "crashAction requires `kind`".to_owned())?;
    match kind {
        "power_loss" => {
            let fault_index = val
                .get("faultIndex")
                .and_then(Value::as_u64)
                .and_then(|n| usize::try_from(n).ok())
                .unwrap_or(0);
            let auto_recover = val
                .get("autoRecover")
                .and_then(Value::as_bool)
                .unwrap_or(true);
            Ok(CrashReplayOp::PowerLoss {
                fault_index,
                auto_recover,
            })
        }
        "barrier" => {
            let barrier_index = val
                .get("barrierIndex")
                .and_then(Value::as_u64)
                .and_then(|n| usize::try_from(n).ok())
                .ok_or_else(|| "crashAction `barrier` requires `barrierIndex`".to_owned())?;
            Ok(CrashReplayOp::InsertBarrier(barrier_index))
        }
        "invoke" => {
            let rule = val
                .get("rule")
                .and_then(Value::as_str)
                .ok_or_else(|| "crashAction `invoke` requires `rule`".to_owned())?
                .to_owned();
            let args = val
                .get("args")
                .and_then(Value::as_array)
                .cloned()
                .unwrap_or_default();
            let settle = val.get("settle").and_then(Value::as_bool).unwrap_or(true);
            Ok(CrashReplayOp::Invoke { rule, args, settle })
        }
        "reboot" => Ok(CrashReplayOp::Reboot),
        "settle_recovery" => Ok(CrashReplayOp::SettleRecovery),
        other => Err(format!("unsupported crashAction kind `{other}`")),
    }
}

fn validate_crash_fork_target(
    session: &DapSession,
    arguments: Option<&Value>,
) -> Result<(String, usize, Vec<CrashReplayOp>), String> {
    let requested_refinement = arguments
        .and_then(|a| a.get("refinement"))
        .and_then(Value::as_str)
        .map(ToOwned::to_owned);
    let u = session.current_universe();
    if !u.crash_backed {
        return Err(
            "kayo/fork with `crashAction` is only supported on a crash-backed universe".to_owned(),
        );
    }
    if !u.crash_log.is_empty() && u.cursor + 1 != u.total_steps {
        return Err(format!(
            "crashAction requires cursor at universe tip (step {} of {}); current cursor is {}",
            u.total_steps.saturating_sub(1),
            u.total_steps,
            u.cursor
        ));
    }
    let refinement = match (requested_refinement, u.crash_refinement.clone()) {
        (Some(req), Some(existing)) if !u.crash_log.is_empty() && req != existing => {
            return Err(format!(
                "crashAction refinement `{req}` does not match active universe refinement `{existing}`"
            ));
        }
        (Some(req), _) => req,
        (None, Some(existing)) => existing,
        (None, None) => {
            return Err(
                "kayo/fork with `crashAction` requires an attached crash refinement".to_owned(),
            );
        }
    };
    if u.crash_log.len() >= MAX_CRASH_LOG_OPS {
        return Err(format!(
            "crash session action log limit ({MAX_CRASH_LOG_OPS}) exceeded"
        ));
    }
    Ok((refinement, u.cursor, u.crash_log.clone()))
}

fn handle_kayo_fork_crash_action(
    session: &mut DapSession,
    arguments: Option<&Value>,
    crash_action_val: &Value,
    parent_id: &str,
    label: Option<String>,
) -> Result<Value, String> {
    let (refinement, fork_at, mut next_log) = validate_crash_fork_target(session, arguments)?;
    let op = parse_crash_action(crash_action_val)?;

    let core = session.ensure_spec_core().map_err(|e| e.to_string())?;
    let base_session =
        DapSession::build_crash_session(&core, &refinement, &next_log).map_err(|e| e.to_string())?;
    let mut forked = base_session.fork();
    apply_crash_op(&mut forked, &core, &op).map_err(|e| e.to_string())?;
    next_log.push(op);

    let history = forked.history();
    let impl_machine = history
        .first()
        .and_then(|e| e.steps.first())
        .and_then(|s| match &s.state_after {
            Val::Step(sv) => Some(sv.machine.clone()),
            _ => None,
        })
        .unwrap_or_else(|| session.machine_name.clone());
    let refinement_check = match forked.check_refinement() {
        CrashRefinementCheck::Agrees {
            matching_spec_states,
        } => json!({ "status": "agrees", "matchingSpecStates": matching_spec_states }),
        CrashRefinementCheck::Mismatch {
            detail,
            recovery_stuck,
        } => json!({ "status": "mismatch", "detail": detail, "recoveryStuck": recovery_stuck }),
        CrashRefinementCheck::Undecided(reason) => {
            json!({ "status": "undecided", "reason": reason })
        }
    };
    let phase_str = match forked.phase() {
        CrashPhase::Up => "up",
        CrashPhase::Down => "down",
        CrashPhase::Recovering => "recovering",
    };
    let ktrc_bytes = crash_history_to_ktrc_bytes(&refinement, &impl_machine, &history)?;
    let engine = TraceEngine::from_ktrc_bytes(ktrc_bytes).map_err(|e| e.to_string())?;
    let total = usize::try_from(engine.total_steps()).unwrap_or(1);
    let new_cursor = total.saturating_sub(1);

    let universe_id = format!("u{}", session.next_universe_seq);
    session.next_universe_seq += 1;
    let univ = DapUniverse::new(
        universe_id.clone(),
        Some(parent_id.to_owned()),
        Some(fork_at),
        label.or_else(|| Some(format!("crash@{fork_at}"))),
        engine,
        new_cursor,
        Some(refinement),
        true,
        next_log,
    )
    .map_err(|e| e.to_string())?;
    session.universes.push(univ);
    session.active_universe = session.universes.len() - 1;
    session.goto_targets.clear();

    let forked_steps: Vec<Value> = (0..total)
        .filter_map(|i| {
            let s = session.current_universe_mut().get_step(i).ok()?;
            Some(json!({
                "step": s.index,
                "incarnation": s.incarnation,
                "rule": s.rule,
                "state": s.state,
            }))
        })
        .collect();

    Ok(json!({
        "universeId": universe_id,
        "parentUniverseId": parent_id,
        "forkAt": fork_at,
        "machine": impl_machine,
        "crashPhase": phase_str,
        "incarnation": forked.incarnation(),
        "refinementCheck": refinement_check,
        "totalSteps": total,
        "currentStep": new_cursor,
        "steps": forked_steps,
    }))
}

fn build_fork_probe_options(
    fork_at: usize,
    arguments: Option<&Value>,
) -> Result<Box<ReplayProbeOptions>, String> {
    let actions: Vec<ProbeAction> = match arguments.and_then(|a| a.get("actions")) {
        Some(Value::Array(arr)) => {
            if arr.len() > MAX_FORK_PROBE_ACTIONS {
                return Err(format!(
                    "`actions` in kayo/fork exceeds MAX_FORK_PROBE_ACTIONS ({MAX_FORK_PROBE_ACTIONS})"
                ));
            }
            serde_json::from_value(Value::Array(arr.clone()))
                .map_err(|e| format!("invalid `actions` in kayo/fork: {e}"))?
        }
        Some(_) => return Err("`actions` in kayo/fork must be a JSON array".to_owned()),
        None => Vec::new(),
    };
    let tape_overrides: BTreeMap<String, Value> = match arguments.and_then(|a| a.get("overrides")) {
        Some(Value::Object(obj)) => {
            if obj.len() > MAX_FORK_TAPE_OVERRIDES {
                return Err(format!(
                    "`overrides` in kayo/fork exceeds MAX_FORK_TAPE_OVERRIDES ({MAX_FORK_TAPE_OVERRIDES})"
                ));
            }
            obj.iter().map(|(k, v)| (k.clone(), v.clone())).collect()
        }
        Some(_) => return Err("`overrides` in kayo/fork must be a JSON object".to_owned()),
        None => BTreeMap::new(),
    };
    let host_budget = HostBudgetLimits {
        max_bytes: DAP_PROBE_MAX_HEAP_BYTES,
        max_limbs: DAP_PROBE_MAX_LIMBS,
        work_steps: DAP_PROBE_MAX_WORK_STEPS,
        ..HostBudgetLimits::default()
    };
    let mut opts = Box::new(ReplayProbeOptions::default());
    opts.fork_at = fork_at as u64;
    opts.machine = arguments
        .and_then(|a| a.get("machine"))
        .and_then(Value::as_str)
        .map(ToOwned::to_owned);
    opts.tape_overrides = tape_overrides;
    opts.state_override = arguments.and_then(|a| a.get("stateOverride")).cloned();
    opts.actions = actions;
    opts.guided_by_remaining_trace = arguments
        .and_then(|a| a.get("guided"))
        .and_then(Value::as_bool)
        .unwrap_or(false);
    opts.max_steps = arguments
        .and_then(|a| a.get("maxSteps"))
        .and_then(Value::as_u64)
        .unwrap_or(DEFAULT_PROBE_MAX_STEPS)
        .min(DEFAULT_PROBE_MAX_STEPS);
    opts.max_call_fuel = arguments
        .and_then(|a| a.get("maxCallFuel"))
        .and_then(Value::as_u64)
        .unwrap_or(MAX_QUERY_FUEL)
        .min(MAX_QUERY_FUEL);
    opts.host_budget = Some(host_budget);
    opts.cas_store_path = default_user_cas_dir();
    Ok(opts)
}

fn handle_kayo_fork_replay_probe(
    session: &mut DapSession,
    arguments: Option<&Value>,
    parent_id: &str,
    label: Option<String>,
) -> Result<Value, String> {
    let fork_at = arguments
        .and_then(|a| a.get("step").or_else(|| a.get("forkAt")))
        .and_then(Value::as_u64)
        .and_then(|n| usize::try_from(n).ok())
        .unwrap_or_else(|| session.cursor());
    if fork_at >= session.total_steps() {
        return Err(format!(
            "fork step {fork_at} out of range (totalSteps={})",
            session.total_steps()
        ));
    }
    if fork_at > MAX_FORK_PREFIX_STEPS {
        return Err(format!(
            "fork step {fork_at} exceeds MAX_FORK_PREFIX_STEPS ({MAX_FORK_PREFIX_STEPS})"
        ));
    }

    let opts = build_fork_probe_options(fork_at, arguments)?;

    let core = session.ensure_spec_core().map_err(|e| e.to_string())?;
    let hooks_ref = (!session.wasm_hooks.is_empty()).then_some(&session.wasm_hooks);

    let mut prefix = Vec::with_capacity(fork_at);
    for i in 0..fork_at {
        let step = session.universes[session.active_universe]
            .engine
            .read_step(i as u64)
            .map_err(|e| e.to_string())?;
        prefix.push(step);
    }

    let probe = session.universes[session.active_universe]
        .engine
        .replay_probe(&core, &opts, hooks_ref)
        .map_err(|e| e.to_string())?;

    let itf = build_forked_itf_json(&probe.machine, &prefix, &probe.steps, &probe.end_kind);
    let engine = TraceEngine::from_itf_json(itf).map_err(|e| e.to_string())?;
    let total = usize::try_from(engine.total_steps()).unwrap_or(1);
    let new_cursor = total.saturating_sub(1);
    let universe_id = format!("u{}", session.next_universe_seq);
    session.next_universe_seq += 1;

    let univ = DapUniverse::new(
        universe_id.clone(),
        Some(parent_id.to_owned()),
        Some(fork_at),
        label.or_else(|| Some(format!("fork@{fork_at}"))),
        engine,
        new_cursor,
        None,
        false,
        Vec::new(),
    )
    .map_err(|e| e.to_string())?;

    session.universes.push(univ);
    session.active_universe = session.universes.len() - 1;
    session.goto_targets.clear();

    Ok(json!({
        "universeId": universe_id,
        "parentUniverseId": parent_id,
        "forkAt": fork_at,
        "machine": probe.machine,
        "endKind": probe.end_kind,
        "endReason": probe.end_reason,
        "budgetExhausted": probe.budget_exhausted,
        "divergedFromTraceAt": probe.diverged_from_trace_at,
        "totalSteps": total,
        "currentStep": new_cursor,
        "steps": probe.steps,
    }))
}

fn handle_kayo_fork(session: &mut DapSession, arguments: Option<&Value>) -> Result<Value, String> {
    if let Some(target_id) = arguments
        .and_then(|a| a.get("switchUniverse"))
        .and_then(Value::as_str)
    {
        let idx = session
            .universes
            .iter()
            .position(|u| u.id == target_id)
            .ok_or_else(|| format!("unknown universe `{target_id}`"))?;
        session.active_universe = idx;
        session.goto_targets.clear();
        return Ok(json!({
            "universeId": session.active_universe_id(),
            "switched": true,
            "currentStep": session.cursor(),
            "totalSteps": session.total_steps(),
        }));
    }

    if session.universes.len() >= MAX_UNIVERSES {
        return Err(format!(
            "maximum multiverse universe limit ({MAX_UNIVERSES}) reached"
        ));
    }

    let parent_id = session.active_universe_id().to_owned();
    let label = arguments
        .and_then(|a| a.get("label"))
        .and_then(Value::as_str)
        .map(ToOwned::to_owned);

    if let Some(crash_action_val) = arguments.and_then(|a| a.get("crashAction")) {
        return handle_kayo_fork_crash_action(
            session,
            arguments,
            crash_action_val,
            &parent_id,
            label,
        );
    }

    handle_kayo_fork_replay_probe(session, arguments, &parent_id, label)
}

fn handle_kayo_views(
    session: &mut DapSession,
    arguments: Option<&Value>,
    prepared: Option<&CorePreparedHandlers<'_>>,
) -> Result<Value, String> {
    let step_idx = arguments
        .and_then(|a| a.get("step"))
        .and_then(Value::as_u64)
        .and_then(|n| usize::try_from(n).ok())
        .unwrap_or_else(|| session.cursor());
    if step_idx >= session.total_steps() {
        return Err(format!(
            "step index {step_idx} out of range (totalSteps={})",
            session.total_steps()
        ));
    }

    let mut views: Vec<Value> = Vec::new();
    let custom_views = session
        .moldable_views_for_step(step_idx, prepared)
        .map_err(|e| e.to_string())?;
    for v in custom_views {
        let parsed = serde_json::from_str::<Value>(&v.payload_json).ok();
        views.push(json!({
            "id": v.id,
            "title": v.title,
            "kind": v.kind,
            "payloadJson": v.payload_json,
            "payload": parsed,
        }));
    }

    // Built-in structured StateDiff view (always available as fallback or companion).
    let inspection = session
        .current_universe_mut()
        .engine
        .inspect_step(step_idx as u64, true, true)
        .map_err(|e| e.to_string())?;
    let diff_payload = json!({
        "step": inspection.step,
        "incarnation": inspection.incarnation,
        "rule": inspection.rule,
        "diff": inspection.diff,
        "unchangedKeys": inspection.unchanged_keys,
    });
    let diff_payload_json = serde_json::to_string(&diff_payload).map_err(|e| e.to_string())?;
    views.push(json!({
        "id": "builtin::state_diff",
        "title": format!("State Diff (step {step_idx})"),
        "kind": "state_diff",
        "payloadJson": diff_payload_json,
        "payload": diff_payload,
    }));

    Ok(json!({
        "universeId": session.active_universe_id(),
        "step": step_idx,
        "views": views,
    }))
}

/// Runs the Content-Length framed Debug Adapter Protocol 1.6x + `kayo/*` JSON-RPC loop against
/// `session`.
///
/// # Errors
///
/// Returns [`CliError`] on stream I/O or malformed framing errors.
#[expect(
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "DAP 1.6x + custom kayo/* command router dispatches all commands cleanly in one flat match"
)]
pub fn run_dap_stdio<R: BufRead, W: Write>(
    session: &mut DapSession,
    reader: &mut R,
    writer: &mut W,
) -> Result<(), CliError> {
    let pool = CorePreparedPool::from_session(session);
    let prepared = pool.prepare();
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
                        "supportsConfigurationDoneRequest": true,
                        "supportsFunctionBreakpoints": true,
                        "supportsEvaluateForHovers": true,
                        "supportsStepBack": true,
                        "supportsGotoTargetsRequest": true,
                        "supportsRestartRequest": true,
                        "supportsDataBreakpoints": true,
                        "supportsSteppingGranularity": true,
                        "supportsTerminateRequest": true,
                    })),
                )?;
                write_dap_event(writer, &mut seq, "initialized", None)?;
            }
            "launch" | "attach" => {
                if let Some(refinement) = arguments
                    .and_then(|a| a.get("refinement"))
                    .and_then(Value::as_str)
                {
                    session.attach_crash_refinement(refinement);
                }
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
                        "universeId": session.active_universe_id(),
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
            "restart" => {
                let _ = session.goto(0);
                write_dap_response(
                    writer,
                    &mut seq,
                    req_seq,
                    command,
                    true,
                    Ok(json!({
                        "universeId": session.active_universe_id(),
                        "currentStep": 0,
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
                            "name": format!("{} ({})", session.machine_name, session.active_universe_id()),
                        }],
                    })),
                )?;
            }
            "stackTrace" => {
                let res = handle_stack_trace(session, arguments, Some(&prepared));
                write_dap_response(writer, &mut seq, req_seq, command, res.is_ok(), res)?;
            }
            "scopes" => {
                let res = handle_scopes(session, arguments);
                write_dap_response(writer, &mut seq, req_seq, command, res.is_ok(), res)?;
            }
            "variables" => {
                let res = handle_variables(session, arguments, Some(&prepared));
                write_dap_response(writer, &mut seq, req_seq, command, res.is_ok(), res)?;
            }
            "setBreakpoints" => {
                let res = handle_set_breakpoints(session, arguments);
                write_dap_response(writer, &mut seq, req_seq, command, res.is_ok(), res)?;
            }
            "setFunctionBreakpoints" => {
                let res = handle_set_function_breakpoints(session, arguments);
                write_dap_response(writer, &mut seq, req_seq, command, res.is_ok(), res)?;
            }
            "dataBreakpointInfo" => {
                let body = handle_data_breakpoint_info(arguments);
                write_dap_response(writer, &mut seq, req_seq, command, true, Ok(body))?;
            }
            "setDataBreakpoints" => {
                let res = handle_set_data_breakpoints(session, arguments);
                write_dap_response(writer, &mut seq, req_seq, command, res.is_ok(), res)?;
            }
            "next" | "stepIn" | "stepOut" => {
                let granularity = arguments
                    .and_then(|a| a.get("granularity"))
                    .and_then(Value::as_str)
                    .unwrap_or("statement");
                let step_out = command == "stepOut";
                match session.step_with_granularity(true, step_out, granularity, Some(&prepared)) {
                    Ok(moved) => {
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
                                "granularity": granularity,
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
            "stepBack" => {
                let granularity = arguments
                    .and_then(|a| a.get("granularity"))
                    .and_then(Value::as_str)
                    .unwrap_or("statement");
                match session.step_with_granularity(false, false, granularity, Some(&prepared)) {
                    Ok(moved) => {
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
                                "granularity": granularity,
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
            "continue" => match handle_continue_request(session, Some(&prepared)) {
                Ok((body, event_name, event_body)) => {
                    write_dap_response(writer, &mut seq, req_seq, command, true, Ok(body))?;
                    write_dap_event(writer, &mut seq, event_name, event_body)?;
                }
                Err(err) => {
                    write_dap_response(writer, &mut seq, req_seq, command, false, Err(err))?;
                }
            },
            "reverseContinue" => match handle_reverse_continue_request(session, Some(&prepared)) {
                Ok((body, event_body)) => {
                    write_dap_response(writer, &mut seq, req_seq, command, true, Ok(body))?;
                    write_dap_event(writer, &mut seq, "stopped", event_body)?;
                }
                Err(err) => {
                    write_dap_response(writer, &mut seq, req_seq, command, false, Err(err))?;
                }
            },
            "gotoTargets" => {
                let res = handle_goto_targets(session, arguments, Some(&prepared));
                write_dap_response(writer, &mut seq, req_seq, command, res.is_ok(), res)?;
            }
            "goto" => match handle_goto(session, arguments) {
                Ok(body) => {
                    write_dap_response(writer, &mut seq, req_seq, command, true, Ok(body))?;
                    write_dap_event(
                        writer,
                        &mut seq,
                        "stopped",
                        Some(json!({
                            "reason": "goto",
                            "threadId": 1,
                            "allThreadsStopped": true,
                        })),
                    )?;
                }
                Err(err) => {
                    write_dap_response(writer, &mut seq, req_seq, command, false, Err(err))?;
                }
            },
            "evaluate" => {
                let res = handle_evaluate(session, arguments, Some(&prepared));
                write_dap_response(writer, &mut seq, req_seq, command, res.is_ok(), res)?;
            }
            "kayo/timeline" => {
                let res = handle_kayo_timeline(session, arguments);
                write_dap_response(writer, &mut seq, req_seq, command, res.is_ok(), res)?;
            }
            "kayo/choices" => {
                let res = handle_kayo_choices(session, arguments, Some(&prepared));
                write_dap_response(writer, &mut seq, req_seq, command, res.is_ok(), res)?;
            }
            "kayo/fork" => match handle_kayo_fork(session, arguments) {
                Ok(body) => {
                    write_dap_response(writer, &mut seq, req_seq, command, true, Ok(body))?;
                    write_dap_event(
                        writer,
                        &mut seq,
                        "stopped",
                        Some(json!({
                            "reason": "goto",
                            "threadId": 1,
                            "allThreadsStopped": true,
                        })),
                    )?;
                }
                Err(err) => {
                    write_dap_response(writer, &mut seq, req_seq, command, false, Err(err))?;
                }
            },
            "kayo/views" => {
                let res = handle_kayo_views(session, arguments, Some(&prepared));
                write_dap_response(writer, &mut seq, req_seq, command, res.is_ok(), res)?;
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
    use kayo_lang_verify::lang::kayotrc::{KayotrcWriteInput, write_kayotrc_file};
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
import kayo_dap::dap::{
    DebugView,
    DebugResugar,
    DebugMoldableView,
    DebugMultiverse,
    DapFrame,
    DapLocal,
    DapStepInfo,
    DapViewSpec,
    DapChoice,
    StepKind,
};

fn safe_rule(rule_name: Str) -> Str {
    if Str::len(rule_name) == 0 {
        "<unnamed>"
    } else {
        rule_name
    }
}

fn sanitize_span(span: Option<Span>) -> Option<Span> {
    match span {
        Option::Some(sp) => if sp.start <= sp.end {
            Option::Some(sp)
        } else {
            Option::None
        },
        Option::None => Option::None,
    }
}

fn vm_frames(step: DapStepInfo) -> List<DapFrame> {
    let r = safe_rule(step.rule);
    let inner = new DapFrame {
        name: "op:" ++ r,
        uri: step.rule_uri,
        source_digest: Option::Some("blake3:toyvm-v1"),
        span: sanitize_span(step.rule_span),
        locals: [
            new DapLocal {
                name: "rule",
                value: r,
                ty: Option::Some("Str"),
                presentation: Option::None,
            },
            new DapLocal {
                name: "inputs",
                value: step.inputs_json,
                ty: Option::Some("Json"),
                presentation: Option::Some("data"),
            },
        ],
        presentation: Option::Some("normal"),
    };
    let outer = new DapFrame {
        name: "ToyVm::main",
        uri: step.rule_uri,
        source_digest: Option::None,
        span: Option::None,
        locals: [
            new DapLocal {
                name: "state",
                value: step.state_json,
                ty: Option::Some("Json"),
                presentation: Option::None,
            },
        ],
        presentation: Option::Some("subtle"),
    };
    [inner, outer]
}

fn vm_classify(step: DapStepInfo) -> StepKind {
    if step.rule == "mul" {
        StepKind::Internal
    } else if step.rule == "halt" {
        StepKind::Exit
    } else {
        StepKind::Step
    }
}

fn vm_group(step: DapStepInfo) -> Option<Str> {
    if step.rule == "add" || step.rule == "mul" {
        Option::Some("arith")
    } else {
        Option::None
    }
}

fn vm_views(step: DapStepInfo) -> List<DapViewSpec> {
    [
        new DapViewSpec {
            id: "toy_registers",
            title: "ToyVm Registers",
            kind: "table",
            payload_json: "{\"step\":" ++ U64::to_str(step.index) ++ "}",
        },
    ]
}

fn vm_choices(step: DapStepInfo) -> List<DapChoice> {
    [
        new DapChoice {
            id: "double_acc",
            label: "Counterfactual mul(2)",
            kind: "custom",
            payload_json: "{\"step\":" ++ U64::to_str(step.index) ++ "}",
        },
    ]
}

pub machine ToyDap : DebugView {
    rule frames = vm_frames;
}

pub machine ToyResugar : DebugResugar {
    rule classify_step = vm_classify;
    rule group_label = vm_group;
}

pub machine ToyMoldable : DebugMoldableView {
    rule views = vm_views;
}

pub machine ToyMultiverse : DebugMultiverse {
    rule choices = vm_choices;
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
        let (dir, proj, itf_path, _ktrc_path) = write_toy_vm_fixture_both();
        (dir, proj, itf_path)
    }

    fn write_toy_vm_fixture_both() -> (tempfile::TempDir, PathBuf, PathBuf, PathBuf) {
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

        let ktrc_path = dir.path().join("toy_vm.ktrc");
        let ktrc_input = KayotrcWriteInput::from_recorder_and_meta(&trace, &meta);
        write_kayotrc_file(&ktrc_path, &ktrc_input).expect("write ktrc");

        (dir, proj, itf_path, ktrc_path)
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

    fn run_requests(session: &mut DapSession, requests: &[Value]) -> Vec<Value> {
        let mut input = Vec::new();
        for req in requests {
            input.extend(frame_dap(req));
        }
        let mut output = Vec::new();
        run_dap_stdio(session, &mut Cursor::new(input), &mut output).expect("run DAP stdio");
        read_all_dap_messages(&output)
    }

    fn find_resp(messages: &[Value], req_seq: u64) -> &Value {
        messages
            .iter()
            .find(|m| {
                m.get("type").and_then(Value::as_str) == Some("response")
                    && m.get("request_seq").and_then(Value::as_u64) == Some(req_seq)
            })
            .unwrap_or_else(|| panic!("missing response for request_seq {req_seq}: {messages:?}"))
    }

    fn base_dap_args(spec: PathBuf, trace: PathBuf) -> DapArgs {
        DapArgs {
            spec,
            trace,
            tool: Some("dap".to_owned()),
            handler: Some("ToyDap".to_owned()),
            replay: false,
            sandbox: ToolSandboxArg::Core,
            at: None,
            steps: None,
            stdio: true,
            refinement: None,
        }
    }

    #[test]
    fn dap_cli_toy_vm_at_steps_replay_and_staleness() {
        let (_dir, proj, itf_path) = write_toy_vm_fixture();

        let cli = Cli::try_parse_from([
            "kayo",
            "serve",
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
        .expect("parse serve dap --at");
        let Command::Serve(crate::ServeCommand::Dap(args)) = cli.command else {
            panic!("expected Command::Serve(Dap)");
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
        let frames = v["frames"].as_array().expect("frames array");
        assert_eq!(frames.len(), 2);
        assert_eq!(frames[0]["name"], "op:mul");
        assert_eq!(frames[0]["uri"], "src/main.kayo");
        assert_eq!(frames[0]["span"]["line"], 15);
        assert_eq!(frames[0]["span"]["col"], 5);
        assert!(
            frames[0]["span"]["start"].as_u64().expect("start")
                < frames[0]["span"]["end"].as_u64().expect("end")
        );
        assert_eq!(frames[0]["presentation"], "normal");
        let locals0 = frames[0]["locals"].as_array().expect("frame 0 locals");
        assert_eq!(locals0.len(), 2);
        assert_eq!(locals0[0]["name"], "rule");
        assert_eq!(locals0[0]["value"], "mul");
        assert_eq!(locals0[0]["ty"], "Str");
        assert_eq!(locals0[1]["name"], "inputs");
        assert!(
            locals0[1]["value"]
                .as_str()
                .expect("inputs json")
                .contains("\"4\"")
        );
        assert_eq!(frames[1]["name"], "ToyVm::main");
        assert_eq!(frames[1]["presentation"], "subtle");
        let locals1 = frames[1]["locals"].as_array().expect("frame 1 locals");
        assert_eq!(locals1.len(), 1);
        assert_eq!(locals1[0]["name"], "state");
        assert!(
            locals1[0]["value"]
                .as_str()
                .expect("state json")
                .contains("\"12\"")
        );

        let cli_steps = Cli::try_parse_from([
            "kayo",
            "serve",
            "dap",
            "--spec",
            proj.to_str().expect("proj"),
            "--trace",
            itf_path.to_str().expect("itf"),
            "--steps",
            "next,next,back,frames",
            "--json",
        ])
        .expect("parse serve dap --steps");
        let Command::Serve(crate::ServeCommand::Dap(steps_args)) = cli_steps.command else {
            panic!("expected Command::Serve(Dap)");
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
        assert_eq!(trace_steps[0]["frames"][0]["span"]["line"], 11);
        assert_eq!(trace_steps[1]["index"], 2);
        assert_eq!(trace_steps[1]["rule"], "mul");
        assert_eq!(trace_steps[1]["frames"][0]["span"]["line"], 15);
        assert_eq!(trace_steps[2]["index"], 1);
        assert_eq!(trace_steps[2]["rule"], "add");
        assert_eq!(trace_steps[2]["frames"][0]["span"]["line"], 11);
        assert_eq!(trace_steps[3]["command"], "frames");
        assert_eq!(trace_steps[3]["index"], 1);
        assert_eq!(trace_steps[3]["frames"][0]["locals"][0]["value"], "add");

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
        let mut args = base_dap_args(proj, itf_path);
        args.replay = true;
        let mut session = DapSession::open(&args)
            .expect("open session")
            .expect("replay verified");

        let f0_step0 = encode_frame_id(0, 0).expect("frame id (0,0)");
        let f1_step0 = encode_frame_id(0, 1).expect("frame id (0,1)");
        let f0_locals0 = encode_var_ref(0, 0, DapScopeKind::Locals).expect("var ref (0,0,Locals)");
        let f0_state0 = encode_var_ref(0, 0, DapScopeKind::State).expect("var ref (0,0,State)");
        let f1_locals0 = encode_var_ref(0, 1, DapScopeKind::Locals).expect("var ref (0,1,Locals)");
        let f0_locals1 = encode_var_ref(1, 0, DapScopeKind::Locals).expect("var ref (1,0,Locals)");
        let f1_locals1 = encode_var_ref(1, 1, DapScopeKind::Locals).expect("var ref (1,1,Locals)");

        let messages = run_requests(
            &mut session,
            &[
                json!({ "seq": 1, "type": "request", "command": "initialize", "arguments": { "adapterID": "kayo" } }),
                json!({ "seq": 2, "type": "request", "command": "launch", "arguments": {} }),
                json!({ "seq": 3, "type": "request", "command": "threads" }),
                json!({ "seq": 4, "type": "request", "command": "stackTrace", "arguments": { "threadId": 1 } }),
                json!({ "seq": 5, "type": "request", "command": "scopes", "arguments": { "frameId": f0_step0 } }),
                json!({ "seq": 6, "type": "request", "command": "variables", "arguments": { "variablesReference": f0_locals0 } }),
                json!({ "seq": 15, "type": "request", "command": "scopes", "arguments": { "frameId": f1_step0 } }),
                json!({ "seq": 16, "type": "request", "command": "variables", "arguments": { "variablesReference": f1_locals0 } }),
                json!({ "seq": 7, "type": "request", "command": "next", "arguments": { "threadId": 1 } }),
                json!({ "seq": 8, "type": "request", "command": "stackTrace", "arguments": { "threadId": 1 } }),
                json!({ "seq": 9, "type": "request", "command": "variables", "arguments": { "variablesReference": f0_locals1 } }),
                json!({ "seq": 17, "type": "request", "command": "variables", "arguments": { "variablesReference": f1_locals1 } }),
                json!({ "seq": 10, "type": "request", "command": "next", "arguments": { "threadId": 1 } }),
                json!({ "seq": 11, "type": "request", "command": "stackTrace", "arguments": { "threadId": 1 } }),
                json!({ "seq": 12, "type": "request", "command": "stepBack", "arguments": { "threadId": 1 } }),
                json!({ "seq": 13, "type": "request", "command": "stackTrace", "arguments": { "threadId": 1 } }),
                json!({ "seq": 14, "type": "request", "command": "disconnect", "arguments": {} }),
            ],
        );

        assert_eq!(find_resp(&messages, 1)["success"], true);
        assert_eq!(find_resp(&messages, 1)["body"]["supportsStepBack"], true);
        assert_eq!(
            find_resp(&messages, 1)["body"]["supportsFunctionBreakpoints"],
            true
        );
        assert_eq!(
            find_resp(&messages, 1)["body"]["supportsDataBreakpoints"],
            true
        );
        assert_eq!(
            find_resp(&messages, 1)["body"]["supportsSteppingGranularity"],
            true
        );
        assert_eq!(
            find_resp(&messages, 1)["body"]["supportsGotoTargetsRequest"],
            true
        );
        assert_eq!(
            find_resp(&messages, 1)["body"]["supportsEvaluateForHovers"],
            true
        );
        assert!(messages.iter().any(|m| {
            m.get("type").and_then(Value::as_str) == Some("event")
                && m.get("event").and_then(Value::as_str) == Some("initialized")
        }));
        assert_eq!(find_resp(&messages, 2)["success"], true);
        assert_eq!(find_resp(&messages, 3)["body"]["threads"][0]["id"], 1);

        assert_eq!(find_resp(&messages, 4)["body"]["totalFrames"], 2);
        assert_eq!(
            find_resp(&messages, 4)["body"]["stackFrames"][0]["id"],
            f0_step0
        );
        assert_eq!(
            find_resp(&messages, 4)["body"]["stackFrames"][0]["source"]["checksums"][0]["checksum"],
            json!("blake3:toyvm-v1")
        );
        assert_eq!(find_resp(&messages, 4)["body"]["stackFrames"][0]["line"], 0);
        assert_eq!(
            find_resp(&messages, 4)["body"]["stackFrames"][0]["name"],
            "op:kayo::init"
        );
        assert_eq!(
            find_resp(&messages, 4)["body"]["stackFrames"][1]["id"],
            f1_step0
        );
        assert_eq!(
            find_resp(&messages, 4)["body"]["stackFrames"][1]["name"],
            "ToyVm::main"
        );
        assert_eq!(
            find_resp(&messages, 4)["body"]["stackFrames"][1]["presentationHint"],
            "subtle"
        );
        assert_eq!(
            find_resp(&messages, 5)["body"]["scopes"][0]["name"],
            "Locals"
        );
        assert_eq!(
            find_resp(&messages, 5)["body"]["scopes"][0]["variablesReference"],
            f0_locals0
        );
        assert_eq!(
            find_resp(&messages, 5)["body"]["scopes"][1]["variablesReference"],
            f0_state0
        );
        assert_eq!(
            find_resp(&messages, 6)["body"]["variables"][0]["name"],
            "rule"
        );
        assert_eq!(
            find_resp(&messages, 6)["body"]["variables"][0]["value"],
            "kayo::init"
        );
        assert_eq!(
            find_resp(&messages, 15)["body"]["scopes"][0]["variablesReference"],
            f1_locals0
        );
        assert_eq!(
            find_resp(&messages, 16)["body"]["variables"][0]["name"],
            "state"
        );

        assert_eq!(find_resp(&messages, 7)["body"]["index"], 1);
        assert_eq!(find_resp(&messages, 8)["body"]["totalFrames"], 2);
        assert_eq!(find_resp(&messages, 8)["body"]["stackFrames"][0]["line"], 11);
        assert_eq!(
            find_resp(&messages, 8)["body"]["stackFrames"][0]["name"],
            "op:add"
        );
        assert_eq!(
            find_resp(&messages, 9)["body"]["variables"][0]["value"],
            "add"
        );
        assert!(
            find_resp(&messages, 17)["body"]["variables"][0]["value"]
                .as_str()
                .expect("state string")
                .contains("\"3\"")
        );

        assert_eq!(find_resp(&messages, 10)["body"]["index"], 2);
        assert_eq!(
            find_resp(&messages, 11)["body"]["stackFrames"][0]["line"],
            15
        );
        assert_eq!(
            find_resp(&messages, 11)["body"]["stackFrames"][0]["name"],
            "op:mul"
        );

        assert_eq!(find_resp(&messages, 12)["body"]["index"], 1);
        assert_eq!(
            find_resp(&messages, 13)["body"]["stackFrames"][0]["line"],
            11
        );
        assert_eq!(
            find_resp(&messages, 13)["body"]["stackFrames"][0]["name"],
            "op:add"
        );
        assert_eq!(find_resp(&messages, 14)["success"], true);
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
        let args = base_dap_args(proj, itf_path);
        let mut session = DapSession::open(&args)
            .expect("open session")
            .expect("opened");

        let states: Vec<Value> = (0..1105)
            .map(|i| {
                json!({
                    "#meta": { "index": i },
                    "kayo::rule": format!("r{i}"),
                    "kayo::inputs": [],
                    "step_num": i,
                })
            })
            .collect();
        let big_itf = json!({
            "#meta": { "format": "ITF" },
            "vars": ["step_num", "kayo::rule", "kayo::inputs"],
            "states": states,
        });
        let big_engine = TraceEngine::from_itf_json(big_itf).expect("big engine");
        session.universes[0] = DapUniverse::new(
            ROOT_UNIVERSE_ID.to_owned(),
            None,
            None,
            Some("big".to_owned()),
            big_engine,
            1100,
            None,
            false,
            Vec::new(),
        )
        .expect("big universe");

        let frame_id_1100_0 = encode_frame_id(1100, 0).expect("frame id (1100,0)");
        let frame_id_1100_1 = encode_frame_id(1100, 1).expect("frame id (1100,1)");
        let locals_ref_1100_0 =
            encode_var_ref(1100, 0, DapScopeKind::Locals).expect("var ref (1100,0,Locals)");
        let state_ref_1100_0 =
            encode_var_ref(1100, 0, DapScopeKind::State).expect("var ref (1100,0,State)");
        let locals_ref_1100_1 =
            encode_var_ref(1100, 1, DapScopeKind::Locals).expect("var ref (1100,1,Locals)");
        let oob_step_ref =
            encode_var_ref(1500, 0, DapScopeKind::Locals).expect("var ref (1500,0,Locals)");
        let oob_frame_ref =
            encode_var_ref(1100, 99, DapScopeKind::Locals).expect("var ref (1100,99,Locals)");

        let messages = run_requests(
            &mut session,
            &[
                json!({ "seq": 1, "type": "request", "command": "scopes", "arguments": { "frameId": frame_id_1100_0 } }),
                json!({ "seq": 2, "type": "request", "command": "variables", "arguments": { "variablesReference": locals_ref_1100_0 } }),
                json!({ "seq": 3, "type": "request", "command": "variables", "arguments": { "variablesReference": state_ref_1100_0 } }),
                json!({ "seq": 4, "type": "request", "command": "variables", "arguments": { "variablesReference": 0 } }),
                json!({ "seq": 5, "type": "request", "command": "variables", "arguments": { "variablesReference": oob_step_ref } }),
                json!({ "seq": 6, "type": "request", "command": "scopes", "arguments": { "frameId": frame_id_1100_1 } }),
                json!({ "seq": 7, "type": "request", "command": "variables", "arguments": { "variablesReference": locals_ref_1100_1 } }),
                json!({ "seq": 8, "type": "request", "command": "variables", "arguments": { "variablesReference": oob_frame_ref } }),
                json!({ "seq": 9, "type": "request", "command": "variables", "arguments": { "variablesReference": -1 } }),
                json!({ "seq": 10, "type": "request", "command": "variables", "arguments": { "variablesReference": i64::from(i32::MAX) + 1 } }),
                json!({ "seq": 11, "type": "request", "command": "disconnect", "arguments": {} }),
            ],
        );

        assert_eq!(
            find_resp(&messages, 1)["body"]["scopes"][0]["variablesReference"],
            json!(locals_ref_1100_0)
        );
        assert_eq!(
            find_resp(&messages, 1)["body"]["scopes"][1]["variablesReference"],
            json!(state_ref_1100_0)
        );
        assert_eq!(
            find_resp(&messages, 6)["body"]["scopes"][0]["variablesReference"],
            json!(locals_ref_1100_1)
        );
        assert!(locals_ref_1100_0 >= 1 && state_ref_1100_0 >= 1 && locals_ref_1100_1 >= 1);
        assert_ne!(locals_ref_1100_0, state_ref_1100_0);
        assert_ne!(locals_ref_1100_0, locals_ref_1100_1);

        let locals_vars = find_resp(&messages, 2)["body"]["variables"]
            .as_array()
            .expect("locals");
        assert_eq!(locals_vars[0]["name"], json!("rule"));
        assert_eq!(locals_vars[0]["value"], json!("r1100"));

        let state_vars = find_resp(&messages, 3)["body"]["variables"]
            .as_array()
            .expect("state");
        assert!(
            state_vars
                .iter()
                .any(|v| v["name"] == json!("step_num") && v["value"] == json!("1100")),
            "expected step 1100 state: {state_vars:?}"
        );

        let frame1_vars = find_resp(&messages, 7)["body"]["variables"]
            .as_array()
            .expect("frame 1 locals");
        assert_eq!(frame1_vars[0]["name"], json!("state"));
        assert!(
            frame1_vars[0]["value"]
                .as_str()
                .expect("frame 1 state json")
                .contains("1100")
        );

        assert_eq!(find_resp(&messages, 4)["success"], json!(false));
        assert_eq!(find_resp(&messages, 5)["success"], json!(false));
        assert_eq!(find_resp(&messages, 8)["success"], json!(false));
        assert_eq!(find_resp(&messages, 9)["success"], json!(false));
        assert_eq!(find_resp(&messages, 10)["success"], json!(false));
    }

    #[test]
    fn dap_var_ref_and_frame_id_i32_roundtrip_and_bounds() {
        let mut seen_refs = BTreeSet::new();
        let mut seen_frames = BTreeSet::new();
        let sample_steps = [0, 1, 7, 1100, MAX_ENCODABLE_STEPS - 1];
        let sample_frames = [0, 1, 3, MAX_ENCODABLE_FRAMES - 1];

        for &step in &sample_steps {
            for &frame in &sample_frames {
                let fid = encode_frame_id(step, frame).expect("valid frame id");
                assert!(fid >= 1, "frame id must be positive i32: {fid}");
                assert!(seen_frames.insert(fid), "duplicate frame id {fid}");
                assert_eq!(
                    decode_frame_id(i64::from(fid), MAX_ENCODABLE_STEPS),
                    Some((step, frame))
                );

                for scope in [DapScopeKind::Locals, DapScopeKind::State] {
                    let vref = encode_var_ref(step, frame, scope).expect("valid var ref");
                    assert!(vref >= 1, "var ref must be positive i32: {vref}");
                    assert!(seen_refs.insert(vref), "duplicate var ref {vref}");
                    assert_eq!(
                        decode_var_ref(i64::from(vref), MAX_ENCODABLE_STEPS),
                        Some((step, frame, scope))
                    );
                }
            }
        }

        assert_eq!(encode_frame_id(MAX_ENCODABLE_STEPS, 0), None);
        assert_eq!(encode_frame_id(0, MAX_ENCODABLE_FRAMES), None);
        assert_eq!(
            encode_var_ref(MAX_ENCODABLE_STEPS, 0, DapScopeKind::Locals),
            None
        );
        assert_eq!(
            encode_var_ref(0, MAX_ENCODABLE_FRAMES, DapScopeKind::State),
            None
        );

        assert_eq!(decode_var_ref(0, 10), None);
        assert_eq!(decode_var_ref(-5, 10), None);
        assert_eq!(
            decode_var_ref(i64::from(i32::MAX) + 1, MAX_ENCODABLE_STEPS),
            None
        );
        assert_eq!(decode_var_ref(3, 10), None);
        assert_eq!(decode_var_ref(4, 10), None);
        assert_eq!(decode_frame_id(0, 10), None);
        assert_eq!(decode_frame_id(-1, 10), None);
        assert_eq!(
            decode_frame_id(i64::from(i32::MAX) + 1, MAX_ENCODABLE_STEPS),
            None
        );
    }

    #[test]
    fn dap_frames_cached_across_stacktrace_scopes_and_variables() {
        let (_dir, proj, itf_path) = write_toy_vm_fixture();
        std::fs::write(
            proj.join("tools/dap.kayo"),
            r#"
import kayo_dap::dap::{DebugView, DapFrame, DapLocal, DapStepInfo};

pub machine CountingDap : DebugView {
    tapes {
        calls: U64,
    }
    rule frames(step: DapStepInfo) -> List<DapFrame> {
        calls: c => c + 1,
    } where {
        [
            new DapFrame {
                name: "top:" ++ step.rule,
                uri: Option::None,
                source_digest: Option::None,
                span: Option::None,
                locals: [
                    new DapLocal {
                        name: "rule",
                        value: step.rule,
                        ty: Option::Some("Str"),
                        presentation: Option::None,
                    },
                ],
                presentation: Option::Some("normal"),
            },
            new DapFrame {
                name: "caller",
                uri: Option::None,
                source_digest: Option::None,
                span: Option::None,
                locals: [
                    new DapLocal {
                        name: "inputs",
                        value: step.inputs_json,
                        ty: Option::Some("Json"),
                        presentation: Option::None,
                    },
                ],
                presentation: Option::Some("subtle"),
            },
        ]
    }
}
"#,
        )
        .expect("write CountingDap");

        let mut args = base_dap_args(proj, itf_path);
        args.handler = Some("CountingDap".to_owned());
        let mut session = DapSession::open(&args)
            .expect("open session")
            .expect("opened");

        let f0_s0 = encode_frame_id(0, 0).expect("fid 0,0");
        let f1_s0 = encode_frame_id(0, 1).expect("fid 0,1");
        let l0_s0 = encode_var_ref(0, 0, DapScopeKind::Locals).expect("var 0,0,L");
        let l1_s0 = encode_var_ref(0, 1, DapScopeKind::Locals).expect("var 0,1,L");
        let st_s0 = encode_var_ref(0, 0, DapScopeKind::State).expect("var 0,0,S");
        let l0_s1 = encode_var_ref(1, 0, DapScopeKind::Locals).expect("var 1,0,L");

        let _ = run_requests(
            &mut session,
            &[
                json!({ "seq": 1, "type": "request", "command": "stackTrace", "arguments": { "threadId": 1 } }),
                json!({ "seq": 2, "type": "request", "command": "scopes", "arguments": { "frameId": f0_s0 } }),
                json!({ "seq": 3, "type": "request", "command": "scopes", "arguments": { "frameId": f1_s0 } }),
                json!({ "seq": 4, "type": "request", "command": "variables", "arguments": { "variablesReference": l0_s0 } }),
                json!({ "seq": 5, "type": "request", "command": "variables", "arguments": { "variablesReference": l1_s0 } }),
                json!({ "seq": 6, "type": "request", "command": "variables", "arguments": { "variablesReference": st_s0 } }),
                json!({ "seq": 7, "type": "request", "command": "stackTrace", "arguments": { "threadId": 1 } }),
            ],
        );
        assert_eq!(
            session
                .handler_tapes
                .as_ref()
                .and_then(|t| t.get("calls")),
            Some(&json!(1)),
            "DebugView::frames must be invoked exactly once across stackTrace + scopes + variables for step 0"
        );

        let _ = run_requests(
            &mut session,
            &[
                json!({ "seq": 8, "type": "request", "command": "next", "arguments": { "threadId": 1 } }),
                json!({ "seq": 9, "type": "request", "command": "stackTrace", "arguments": { "threadId": 1 } }),
                json!({ "seq": 10, "type": "request", "command": "variables", "arguments": { "variablesReference": l0_s1 } }),
                json!({ "seq": 11, "type": "request", "command": "stepBack", "arguments": { "threadId": 1 } }),
                json!({ "seq": 12, "type": "request", "command": "stackTrace", "arguments": { "threadId": 1 } }),
                json!({ "seq": 13, "type": "request", "command": "variables", "arguments": { "variablesReference": l0_s0 } }),
            ],
        );
        assert_eq!(
            session
                .handler_tapes
                .as_ref()
                .and_then(|t| t.get("calls")),
            Some(&json!(2)),
            "DebugView::frames must be invoked once for step 1 and served from cache after stepBack to step 0"
        );
    }

    #[test]
    fn dap_terminated_continue_reverse_continue_and_malformed_json_recovery() {
        let (_dir, proj, itf_path) = write_toy_vm_fixture();
        let args = base_dap_args(proj, itf_path);
        let mut session = DapSession::open(&args)
            .expect("open session")
            .expect("opened");

        let mut input = Vec::new();
        input.extend(frame_dap(&json!({ "seq": 1, "type": "request", "command": "continue", "arguments": { "threadId": 1 } })));
        input.extend(frame_dap(&json!({ "seq": 2, "type": "request", "command": "next", "arguments": { "threadId": 1 } })));
        input.extend(frame_dap(&json!({ "seq": 3, "type": "request", "command": "reverseContinue", "arguments": { "threadId": 1 } })));
        input.extend_from_slice(b"Content-Length: 5\r\n\r\n{bad!");
        input.extend(frame_dap(&json!({ "seq": 4, "type": "request", "command": "threads" })));
        input.extend(frame_dap(&json!({ "seq": 5, "type": "request", "command": "disconnect", "arguments": {} })));

        let mut output = Vec::new();
        run_dap_stdio(&mut session, &mut Cursor::new(input), &mut output)
            .expect("malformed JSON body must recover instead of exiting with error");
        let messages = read_all_dap_messages(&output);

        assert_eq!(find_resp(&messages, 1)["success"], json!(true));
        assert_eq!(find_resp(&messages, 1)["body"]["index"], json!(4));
        assert_eq!(find_resp(&messages, 2)["success"], json!(true));
        assert_eq!(find_resp(&messages, 2)["body"]["moved"], json!(false));
        assert_eq!(find_resp(&messages, 3)["success"], json!(true));
        assert_eq!(find_resp(&messages, 3)["body"]["index"], json!(0));
        assert!(
            messages.iter().any(|m| {
                m.get("type") == Some(&json!("response"))
                    && m.get("request_seq") == Some(&json!(0))
                    && m.get("success") == Some(&json!(false))
            }),
            "expected error response for malformed JSON body: {messages:?}"
        );
        assert_eq!(find_resp(&messages, 4)["success"], json!(true));
        assert_eq!(find_resp(&messages, 4)["body"]["threads"][0]["id"], json!(1));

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
        let expected_entry = std::fs::canonicalize(spec_dir.join("src/main.kayo"))
            .expect("canonical main.kayo");
        assert!(expected_entry.is_file());

        for spec_arg in [spec_dir.clone(), spec_dir.join("kayo.toml")] {
            let mut args = base_dap_args(spec_arg, trace_path.clone());
            args.tool = None;
            args.handler = None;
            args.at = Some(1);
            let mut session = DapSession::open(&args)
                .expect("open dap")
                .expect("replay ok");
            let msgs = run_requests(
                &mut session,
                &[json!({
                    "seq": 1, "type": "request", "command": "stackTrace", "arguments": { "threadId": 1 }
                })],
            );
            let frame = &msgs[0]["body"]["stackFrames"][0];
            assert_eq!(frame["source"]["name"], json!("main.kayo"), "{frame}");
            assert_eq!(
                frame["source"]["path"],
                json!(expected_entry.display().to_string()),
                "DAP stackTrace source.path must point at the .kayo source, not directory/kayo.toml: {frame}"
            );
        }

        let mut args_missing = base_dap_args(spec_dir, trace_path);
        args_missing.tool = None;
        args_missing.handler = None;
        args_missing.at = Some(1);
        let mut session = DapSession::open(&args_missing)
            .expect("open dap")
            .expect("replay ok");
        session.source_path = None;
        session.spec_root = None;
        let msgs = run_requests(
            &mut session,
            &[json!({
                "seq": 1, "type": "request", "command": "stackTrace", "arguments": { "threadId": 1 }
            })],
        );
        let frame = &msgs[0]["body"]["stackFrames"][0];
        assert!(
            frame.get("source").is_none(),
            "unresolved DAP frame source must be omitted: {frame}"
        );
    }

    #[test]
    fn dap_16x_ktrc_and_itf_breakpoints_granularity_goto_evaluate() {
        let (_dir, proj, itf_path, ktrc_path) = write_toy_vm_fixture_both();
        let source_path = proj.join("src/main.kayo").display().to_string();

        // Exercise both .ktrc and .itf.json traces identically through TraceEngine!
        for trace_path in [&ktrc_path, &itf_path] {
            let args = base_dap_args(proj.clone(), trace_path.clone());
            let mut session = DapSession::open(&args)
                .expect("open trace")
                .expect("opened");
            assert_eq!(session.total_steps(), 5);

            // 1. Line breakpoints + continue / reverseContinue.
            let msgs = run_requests(
                &mut session,
                &[
                    json!({
                        "seq": 1,
                        "type": "request",
                        "command": "setBreakpoints",
                        "arguments": {
                            "source": { "path": source_path, "name": "main.kayo" },
                            "breakpoints": [{ "line": 15 }]
                        }
                    }),
                    json!({ "seq": 2, "type": "request", "command": "continue", "arguments": { "threadId": 1 } }),
                    json!({ "seq": 3, "type": "request", "command": "goto", "arguments": { "threadId": 1, "step": 4 } }),
                    json!({ "seq": 4, "type": "request", "command": "reverseContinue", "arguments": { "threadId": 1 } }),
                    // Clear line breakpoints, test function breakpoints on "halt" and "add".
                    json!({
                        "seq": 5,
                        "type": "request",
                        "command": "setBreakpoints",
                        "arguments": {
                            "source": { "path": source_path, "name": "main.kayo" },
                            "breakpoints": []
                        }
                    }),
                    json!({
                        "seq": 6,
                        "type": "request",
                        "command": "setFunctionBreakpoints",
                        "arguments": { "breakpoints": [{ "name": "halt" }] }
                    }),
                    json!({ "seq": 7, "type": "request", "command": "continue", "arguments": { "threadId": 1 } }),
                    json!({
                        "seq": 8,
                        "type": "request",
                        "command": "setFunctionBreakpoints",
                        "arguments": { "breakpoints": [{ "name": "add" }] }
                    }),
                    json!({ "seq": 9, "type": "request", "command": "reverseContinue", "arguments": { "threadId": 1 } }),
                    // Clear function breakpoints, test dataBreakpointInfo + setDataBreakpoints on "acc".
                    json!({
                        "seq": 10,
                        "type": "request",
                        "command": "setFunctionBreakpoints",
                        "arguments": { "breakpoints": [] }
                    }),
                    json!({
                        "seq": 11,
                        "type": "request",
                        "command": "dataBreakpointInfo",
                        "arguments": { "name": "state.acc" }
                    }),
                    json!({
                        "seq": 12,
                        "type": "request",
                        "command": "setDataBreakpoints",
                        "arguments": { "breakpoints": [{ "dataId": "acc", "accessType": "write" }] }
                    }),
                    json!({ "seq": 13, "type": "request", "command": "restart" }),
                    json!({ "seq": 14, "type": "request", "command": "continue", "arguments": { "threadId": 1 } }),
                    json!({ "seq": 15, "type": "request", "command": "continue", "arguments": { "threadId": 1 } }),
                    json!({ "seq": 16, "type": "request", "command": "reverseContinue", "arguments": { "threadId": 1 } }),
                ],
            );

            assert_eq!(find_resp(&msgs, 1)["body"]["breakpoints"][0]["verified"], true);
            assert_eq!(find_resp(&msgs, 2)["body"]["index"], 2, "line bp stopped at mul (line 2)");
            assert_eq!(find_resp(&msgs, 3)["body"]["index"], 4);
            assert_eq!(find_resp(&msgs, 4)["body"]["index"], 2, "reverseContinue stopped at mul (line 2)");
            assert_eq!(find_resp(&msgs, 7)["body"]["index"], 4, "function bp stopped at halt");
            assert_eq!(find_resp(&msgs, 9)["body"]["index"], 3, "reverseContinue function bp stopped at step 3 (add)");
            assert_eq!(find_resp(&msgs, 11)["body"]["dataId"], json!("acc"));
            assert_eq!(find_resp(&msgs, 13)["body"]["currentStep"], 0);
            assert_eq!(find_resp(&msgs, 14)["body"]["index"], 1, "data bp on acc stopped at step 1");
            assert_eq!(find_resp(&msgs, 15)["body"]["index"], 2, "data bp on acc stopped at step 2");
            assert_eq!(find_resp(&msgs, 16)["body"]["index"], 1, "reverseContinue data bp stopped at step 1");

            // 2. Stepping granularity using DebugResugar (`mul` is Internal -> skipped at `"line"`).
            let step_msgs = run_requests(
                &mut session,
                &[
                    json!({ "seq": 20, "type": "request", "command": "restart" }),
                    json!({ "seq": 21, "type": "request", "command": "next", "arguments": { "threadId": 1, "granularity": "statement" } }),
                    // At step 1 (`add`); stepping with `"line"` skips step 2 (`mul`, classified Internal) and lands on step 3 (`add`)!
                    json!({ "seq": 22, "type": "request", "command": "next", "arguments": { "threadId": 1, "granularity": "line" } }),
                    // Stepping back with `"line"` skips step 2 (`mul`) back to step 1!
                    json!({ "seq": 23, "type": "request", "command": "stepBack", "arguments": { "threadId": 1, "granularity": "line" } }),
                    // gotoTargets + goto by source line 19 (`halt` at step 4).
                    json!({ "seq": 24, "type": "request", "command": "gotoTargets", "arguments": { "line": 19 } }),
                ],
            );
            assert_eq!(find_resp(&step_msgs, 21)["body"]["index"], 1);
            assert_eq!(find_resp(&step_msgs, 22)["body"]["index"], 3, "line granularity skips DebugResugar Internal step 2");
            assert_eq!(find_resp(&step_msgs, 23)["body"]["index"], 1, "stepBack line granularity skips Internal step 2");
            let target_id = find_resp(&step_msgs, 24)["body"]["targets"][0]["id"]
                .as_i64()
                .expect("goto target id");

            // 3. goto + evaluate (dim path, TracePredicate JSON, and fuel-capped KayoQuery).
            let eval_msgs = run_requests(
                &mut session,
                &[
                    json!({ "seq": 30, "type": "request", "command": "goto", "arguments": { "threadId": 1, "targetId": target_id } }),
                    json!({ "seq": 31, "type": "request", "command": "evaluate", "arguments": { "expression": "acc" } }),
                    json!({ "seq": 32, "type": "request", "command": "evaluate", "arguments": { "expression": "state.pc" } }),
                    json!({
                        "seq": 33,
                        "type": "request",
                        "command": "evaluate",
                        "arguments": { "expression": "{\"op\":\"ge\",\"path\":\"acc\",\"value\":10}" }
                    }),
                    json!({
                        "seq": 34,
                        "type": "request",
                        "command": "evaluate",
                        "arguments": { "expression": "acc == 14 && pc == 4" }
                    }),
                ],
            );
            assert_eq!(find_resp(&eval_msgs, 30)["body"]["index"], 4);
            assert!(eval_msgs.iter().any(|m| {
                m["type"] == "event" && m["event"] == "stopped" && m["body"]["reason"] == "goto"
            }));
            assert_eq!(find_resp(&eval_msgs, 31)["body"]["result"], json!("14"));
            assert_eq!(find_resp(&eval_msgs, 32)["body"]["result"], json!("4"));
            assert_eq!(find_resp(&eval_msgs, 33)["body"]["result"], json!("true"));
            assert_eq!(find_resp(&eval_msgs, 34)["body"]["result"], json!("true"));
        }
    }

    #[test]
    fn dap_kayo_custom_requests_timeline_choices_fork_and_views() {
        let (_dir, proj, _itf_path, ktrc_path) = write_toy_vm_fixture_both();
        let args = base_dap_args(proj, ktrc_path);
        let mut session = DapSession::open(&args)
            .expect("open ktrc session")
            .expect("opened");

        let msgs = run_requests(
            &mut session,
            &[
                json!({ "seq": 1, "type": "request", "command": "goto", "arguments": { "threadId": 1, "step": 2 } }),
                json!({ "seq": 2, "type": "request", "command": "kayo/timeline", "arguments": {} }),
                json!({ "seq": 3, "type": "request", "command": "kayo/choices", "arguments": {} }),
                json!({ "seq": 4, "type": "request", "command": "kayo/views", "arguments": {} }),
                json!({
                    "seq": 5,
                    "type": "request",
                    "command": "kayo/fork",
                    "arguments": {
                        "step": 2,
                        "label": "add-100",
                        "actions": [{ "kind": "invoke", "rule": "add", "args": [{ "#bigint": "100" }] }]
                    }
                }),
                json!({ "seq": 6, "type": "request", "command": "evaluate", "arguments": { "expression": "acc" } }),
                json!({ "seq": 7, "type": "request", "command": "kayo/timeline", "arguments": {} }),
                json!({ "seq": 8, "type": "request", "command": "kayo/fork", "arguments": { "switchUniverse": "default" } }),
                json!({ "seq": 9, "type": "request", "command": "evaluate", "arguments": { "expression": "acc" } }),
            ],
        );

        let tl = &find_resp(&msgs, 2)["body"];
        assert_eq!(tl["sourceKind"], json!("ktrc"));
        assert_eq!(tl["currentStep"], json!(2));
        assert_eq!(tl["totalSteps"], json!(5));
        assert_eq!(tl["ruleHistogram"]["add"], json!(2));
        assert_eq!(tl["ruleHistogram"]["mul"], json!(1));
        assert_eq!(tl["universes"].as_array().map(Vec::len), Some(1));

        let choices = find_resp(&msgs, 3)["body"]["choices"]
            .as_array()
            .expect("choices array");
        assert!(
            choices.iter().any(|c| c["id"] == json!("double_acc")),
            "DebugMultiverse choice must be returned: {choices:?}"
        );
        assert!(
            choices.iter().any(|c| c["kind"] == json!("rule_fork")),
            "machine rule_fork choices must be returned: {choices:?}"
        );

        let views = find_resp(&msgs, 4)["body"]["views"]
            .as_array()
            .expect("views array");
        assert!(
            views.iter().any(|v| v["id"] == json!("toy_registers")),
            "DebugMoldableView view must be returned: {views:?}"
        );
        assert!(
            views.iter().any(|v| v["id"] == json!("builtin::state_diff")),
            "built-in StateDiff view must be returned: {views:?}"
        );

        let fork = &find_resp(&msgs, 5)["body"];
        assert_eq!(fork["universeId"], json!("u1"));
        assert_eq!(fork["parentUniverseId"], json!("default"));
        assert_eq!(fork["forkAt"], json!(2));
        assert_eq!(fork["totalSteps"], json!(4));
        assert_eq!(find_resp(&msgs, 6)["body"]["result"], json!("112"), "12 + 100 = 112 in forked universe");
        assert_eq!(
            find_resp(&msgs, 7)["body"]["universes"].as_array().map(Vec::len),
            Some(2)
        );
        assert_eq!(find_resp(&msgs, 8)["body"]["universeId"], json!("default"));
        assert_eq!(find_resp(&msgs, 9)["body"]["result"], json!("12"), "root universe preserved");
    }

    #[test]
    fn dap_storage_moldable_view_and_crash_session_multiverse_fork() {
        let storage_spec = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../semantics/kayo-storage");
        let dir = tempfile::tempdir().expect("tempdir");
        let trace_path = dir.path().join("kv_disk.itf.json");

        // Create a real KvDisk trace with durable + pending writes.
        let itf = json!({
            "#meta": {
                "format": "ITF",
                "kayo": {
                    "end": { "kind": "ok" },
                    "replay": { "machine": "KvDisk" }
                }
            },
            "vars": ["durable", "pending", "next_id", "kayo::rule", "kayo::inputs"],
            "states": [
                {
                    "#meta": { "index": 0 },
                    "kayo::rule": "kayo::init",
                    "kayo::inputs": [],
                    "durable": { "#map": [] },
                    "pending": [],
                    "next_id": { "#bigint": "0" }
                },
                {
                    "#meta": { "index": 1 },
                    "kayo::rule": "put",
                    "kayo::inputs": ["wal", [1]],
                    "durable": { "#map": [["old", [9]]] },
                    "pending": [
                        { "id": { "#bigint": "0" }, "key": "wal", "op": { "tag": "Some", "value": [1] } }
                    ],
                    "next_id": { "#bigint": "1" }
                }
            ]
        });
        std::fs::write(&trace_path, serde_json::to_string_pretty(&itf).expect("json"))
            .expect("write kv_disk itf");

        let args = DapArgs {
            spec: storage_spec.clone(),
            trace: trace_path,
            tool: Some("dap".to_owned()),
            handler: Some("StorageDebugView".to_owned()),
            replay: false,
            sandbox: ToolSandboxArg::Core,
            at: Some(1),
            steps: None,
            stdio: true,
            refinement: None,
        };
        let mut session = DapSession::open(&args)
            .expect("open storage dap")
            .expect("opened");

        let msgs = run_requests(
            &mut session,
            &[
                json!({ "seq": 1, "type": "request", "command": "kayo/views", "arguments": {} }),
                json!({ "seq": 2, "type": "request", "command": "stackTrace", "arguments": { "threadId": 1 } }),
            ],
        );

        let views = find_resp(&msgs, 1)["body"]["views"]
            .as_array()
            .expect("storage views");
        let kv_view = views
            .iter()
            .find(|v| v["id"] == json!("kv_disk_table"))
            .expect("StorageMoldableView kv_disk_table present");
        assert_eq!(kv_view["kind"], json!("table"));
        assert_eq!(kv_view["payload"]["durable_count"], json!(1));
        assert_eq!(kv_view["payload"]["pending_count"], json!(1));
        let rows = kv_view["payload"]["rows"].as_array().expect("rows");
        assert_eq!(rows.len(), 2);
        assert!(rows.iter().any(|r| r["key"] == "old" && r["status"] == "durable"));
        assert!(rows.iter().any(|r| r["key"] == "wal" && r["status"] == "unflushed"));

        // Verify path confinement resolves semantics/kayo-storage/spec/kv_disk.kayo inside spec_root.
        let frame0 = &find_resp(&msgs, 2)["body"]["stackFrames"][0];
        assert_eq!(frame0["source"]["name"], json!("kv_disk.kayo"));

        // Verify path confinement rejects escaping URIs (e.g., /etc/passwd or ../../Cargo.toml).
        let confined = resolve_frame_source_path(
            Some("../../Cargo.toml"),
            session.source_path.as_deref(),
            session.spec_root.as_deref(),
        );
        assert_eq!(confined, session.source_path);

        // Attach a live CrashSession from wal_examples.kayo and verify crash choices + crash fork!
        let wal_spec = storage_spec.join("spec/wal_examples.kayo");
        let wal_core = elaborate_project_or_path(&wal_spec).expect("elaborate wal_examples");
        session.spec_core = Some(Arc::new(wal_core));
        session.attach_crash_refinement("FixedWalRefinesKv");

        let crash_msgs = run_requests(
            &mut session,
            &[
                json!({ "seq": 10, "type": "request", "command": "kayo/choices", "arguments": {} }),
                json!({
                    "seq": 11,
                    "type": "request",
                    "command": "kayo/fork",
                    "arguments": {
                        "crashAction": { "kind": "power_loss", "faultIndex": 0, "autoRecover": true }
                    }
                }),
            ],
        );
        let crash_choices = find_resp(&crash_msgs, 10)["body"]["choices"]
            .as_array()
            .expect("crash choices");
        assert!(
            crash_choices.iter().any(|c| c["kind"] == json!("crash_fault")),
            "CrashSession crash_fault choices expected: {crash_choices:?}"
        );
        assert!(
            crash_choices.iter().any(|c| c["kind"] == json!("barrier")),
            "CrashSession barrier choices expected: {crash_choices:?}"
        );
        let crash_fork = &find_resp(&crash_msgs, 11)["body"];
        assert_eq!(crash_fork["universeId"], json!("u1"));
        assert_eq!(crash_fork["incarnation"], json!(1));
        assert_eq!(crash_fork["crashPhase"], json!("up"));
        assert_eq!(crash_fork["refinementCheck"]["status"], json!("agrees"));
    }

    #[test]
    fn dap_dos_bounds_universe_cap_eval_limit_and_line_granularity_without_resugar() {
        let (_dir, proj, itf_path) = write_toy_vm_fixture();
        let args = base_dap_args(proj, itf_path);
        let mut session = DapSession::open(&args)
            .expect("open session")
            .expect("opened");

        // 1. Oversized evaluate expression must be rejected cleanly.
        let huge_expr = "a".repeat(MAX_EVAL_EXPR_BYTES + 1);
        let msgs = run_requests(
            &mut session,
            &[json!({ "seq": 1, "type": "request", "command": "evaluate", "arguments": { "expression": huge_expr } })],
        );
        assert_eq!(find_resp(&msgs, 1)["success"], json!(false));

        // 2. Universe count capped at MAX_UNIVERSES (16).
        for idx in 1..MAX_UNIVERSES {
            let fork_msgs = run_requests(
                &mut session,
                &[json!({
                    "seq": idx as u64,
                    "type": "request",
                    "command": "kayo/fork",
                    "arguments": { "step": 0 }
                })],
            );
            assert_eq!(find_resp(&fork_msgs, idx as u64)["success"], json!(true));
        }
        assert_eq!(session.universes.len(), MAX_UNIVERSES);
        let overflow_msgs = run_requests(
            &mut session,
            &[json!({ "seq": 99, "type": "request", "command": "kayo/fork", "arguments": { "step": 0 } })],
        );
        assert_eq!(find_resp(&overflow_msgs, 99)["success"], json!(false));

        // 3. Without DebugResugar, `"line"` granularity collapses consecutive same-line steps.
        let _ = run_requests(
            &mut session,
            &[json!({ "seq": 100, "type": "request", "command": "kayo/fork", "arguments": { "switchUniverse": "default" } })],
        );
        session.resugar_handler = None;
        let same_line_itf = json!({
            "#meta": { "format": "ITF" },
            "vars": ["kayo::rule", "kayo::inputs"],
            "states": [
                { "#meta": { "index": 0 }, "kayo::rule": "add", "kayo::inputs": [] },
                { "#meta": { "index": 1 }, "kayo::rule": "add", "kayo::inputs": [] },
                { "#meta": { "index": 2 }, "kayo::rule": "mul", "kayo::inputs": [] }
            ]
        });
        session.universes[0] = DapUniverse::new(
            ROOT_UNIVERSE_ID.to_owned(),
            None,
            None,
            None,
            TraceEngine::from_itf_json(same_line_itf).expect("same_line"),
            0,
            None,
            false,
            Vec::new(),
        )
        .expect("universe");
        let gran_msgs = run_requests(
            &mut session,
            &[json!({ "seq": 101, "type": "request", "command": "next", "arguments": { "threadId": 1, "granularity": "line" } })],
        );
        assert_eq!(find_resp(&gran_msgs, 101)["body"]["index"], json!(2));
    }

    #[test]
    fn review_b1_ktrc_replay_verification_fails_closed_on_stale_digest() {
        let (_dir, proj, _itf_path, ktrc_path) = write_toy_vm_fixture_both();

        // Valid .ktrc passes --replay.
        let mut ok_args = base_dap_args(proj.clone(), ktrc_path.clone());
        ok_args.replay = true;
        let opened = DapSession::open(&ok_args)
            .expect("open valid ktrc")
            .expect("valid ktrc replay must succeed");
        assert_eq!(opened.replay_verified, Some(true));

        // Mutating the spec causes .ktrc --replay to fail closed with StaleDigest!
        let mutated = TOY_VM_SRC.replace("acc: a => a + k", "acc: a => a + k + 99");
        std::fs::write(proj.join("src/main.kayo"), mutated).expect("mutate ToyVm");
        let stale = DapSession::open(&ok_args).expect("open returns ReplayError cleanly");
        let err = stale.expect_err("stale .ktrc must fail closed under --replay");
        assert_eq!(err.kind(), "stale-digest", "got: {err}");
    }

    #[test]
    fn review_h3_path_confinement_fails_closed_for_bare_relative_and_missing_root() {
        // Bare relative filename resolves spec_root to canonical cwd (not None).
        let bare_root = resolve_spec_root(Path::new("spec.kayo"));
        assert!(
            bare_root.is_some(),
            "bare relative spec path must resolve spec_root to current directory"
        );

        // Even with a valid spec_root, /etc/passwd must be rejected.
        let etc_with_root =
            resolve_frame_source_path(Some("file:///etc/passwd"), None, bare_root.as_deref());
        assert!(
            etc_with_root.is_none(),
            "file:///etc/passwd must be rejected with spec_root: {etc_with_root:?}"
        );

        // Even when spec_root is None, confinement must fail closed (never allow /etc/passwd).
        let etc_no_root = resolve_frame_source_path(Some("file:///etc/passwd"), None, None);
        assert!(
            etc_no_root.is_none(),
            "file:///etc/passwd must be rejected when spec_root is None: {etc_no_root:?}"
        );
    }

    #[test]
    fn review_h4_bounded_caches_and_bp_scan_limit() {
        let (_dir, proj, itf_path) = write_toy_vm_fixture();
        let args = base_dap_args(proj, itf_path);
        let mut session = DapSession::open(&args)
            .expect("open session")
            .expect("opened");

        let total = MAX_BP_SCAN + 200;
        let states: Vec<Value> = (0..total)
            .map(|i| {
                json!({
                    "#meta": { "index": i },
                    "kayo::rule": "noop",
                    "kayo::inputs": [],
                    "x": i,
                })
            })
            .collect();
        let big_itf = json!({
            "#meta": { "format": "ITF" },
            "vars": ["x", "kayo::rule", "kayo::inputs"],
            "states": states,
        });
        session.universes[0] = DapUniverse::new(
            ROOT_UNIVERSE_ID.to_owned(),
            None,
            None,
            None,
            TraceEngine::from_itf_json(big_itf).expect("big engine"),
            0,
            None,
            false,
            Vec::new(),
        )
        .expect("big universe");

        // Function breakpoint that never matches must stop at MAX_BP_SCAN with scanLimitReached.
        let msgs = run_requests(
            &mut session,
            &[
                json!({
                    "seq": 1,
                    "type": "request",
                    "command": "setFunctionBreakpoints",
                    "arguments": { "breakpoints": [{ "name": "never_fires" }] }
                }),
                json!({ "seq": 2, "type": "request", "command": "continue", "arguments": { "threadId": 1 } }),
            ],
        );
        assert_eq!(find_resp(&msgs, 2)["body"]["index"], json!(MAX_BP_SCAN));
        assert_eq!(
            find_resp(&msgs, 2)["body"]["scanLimitReached"],
            json!(true)
        );
        assert!(
            session.current_universe().step_cache.len() <= MAX_CACHED_STEPS,
            "step_cache must remain bounded"
        );

        // Accessing > MAX_CACHED_STEPS distinct steps evicts oldest entries cleanly.
        for i in 0..(MAX_CACHED_STEPS + 50) {
            let _ = session.current_universe_mut().get_step(i).expect("step");
        }
        assert!(
            session.current_universe().step_cache.len() <= MAX_CACHED_STEPS,
            "step_cache exceeded MAX_CACHED_STEPS"
        );
    }

    #[test]
    fn review_h5_m1_m2_m3_per_universe_crash_prefix_cap_nested_query_stepout_window() {
        let (_dir, proj, _itf_path, ktrc_path) = write_toy_vm_fixture_both();
        let args = base_dap_args(proj, ktrc_path);
        let mut session = DapSession::open(&args)
            .expect("open session")
            .expect("opened");

        // [M1] Nested KayoQuery inside `And` / `Not` loads spec_core automatically.
        let nested_pred = json!({
            "op": "and",
            "preds": [
                { "op": "ge", "path": "acc", "value": 10 },
                { "op": "kayo_query", "expr": "acc == 12 && pc == 2" }
            ]
        })
        .to_string();
        let m1_msgs = run_requests(
            &mut session,
            &[
                json!({ "seq": 1, "type": "request", "command": "goto", "arguments": { "threadId": 1, "step": 2 } }),
                json!({ "seq": 2, "type": "request", "command": "evaluate", "arguments": { "expression": nested_pred } }),
            ],
        );
        assert_eq!(find_resp(&m1_msgs, 2)["body"]["result"], json!("true"));

        // [M2] stepOut with default granularity uses DebugResugar (exits "arith" group -> lands on step 4 `halt`).
        let m2_msgs = run_requests(
            &mut session,
            &[
                json!({ "seq": 3, "type": "request", "command": "goto", "arguments": { "threadId": 1, "step": 1 } }),
                json!({ "seq": 4, "type": "request", "command": "stepOut", "arguments": { "threadId": 1 } }),
            ],
        );
        assert_eq!(
            find_resp(&m2_msgs, 4)["body"]["index"],
            json!(4),
            "stepOut must advance to Exit/group-change step 4 even with default granularity"
        );

        // [H5] Replay-probe forked universe is NOT crash-backed and rejects crashAction; also clears goto_targets [M3].
        let h5_msgs = run_requests(
            &mut session,
            &[
                json!({ "seq": 5, "type": "request", "command": "gotoTargets", "arguments": { "step": 2 } }),
                json!({
                    "seq": 6,
                    "type": "request",
                    "command": "kayo/fork",
                    "arguments": {
                        "step": 2,
                        "actions": [{ "kind": "invoke", "rule": "add", "args": [{ "#bigint": "5" }] }]
                    }
                }),
                json!({
                    "seq": 7,
                    "type": "request",
                    "command": "kayo/fork",
                    "arguments": {
                        "crashAction": { "kind": "power_loss", "faultIndex": 0 },
                        "refinement": "FixedWalRefinesKv"
                    }
                }),
                // [M3] Timeline window width is clamped to MAX_TIMELINE_WINDOW_STEPS.
                json!({
                    "seq": 8,
                    "type": "request",
                    "command": "kayo/timeline",
                    "arguments": { "mode": "window", "start": 0, "end": 999_999 }
                }),
            ],
        );
        assert_eq!(find_resp(&h5_msgs, 6)["success"], json!(true));
        assert!(session.goto_targets.is_empty(), "fork must clear stale goto_targets");
        assert_eq!(
            find_resp(&h5_msgs, 7)["success"],
            json!(false),
            "crashAction must be rejected on replay_probe universe"
        );
        assert_eq!(find_resp(&h5_msgs, 8)["success"], json!(true));
    }

    #[test]
    fn review_h5_crash_non_tip_and_prefix_cap_and_h6_non_string_kv_keys() {
        let storage_spec = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../semantics/kayo-storage");
        let dir = tempfile::tempdir().expect("tempdir");
        let trace_path = dir.path().join("kv_non_string.itf.json");

        // [H6] Non-string keys ({"#bigint": "42"}) in durable.#map and pending must produce valid JSON!
        let itf = json!({
            "#meta": {
                "format": "ITF",
                "kayo": { "end": { "kind": "ok" }, "replay": { "machine": "KvDisk" } }
            },
            "vars": ["durable", "pending", "next_id", "kayo::rule", "kayo::inputs"],
            "states": [
                {
                    "#meta": { "index": 0 },
                    "kayo::rule": "put",
                    "kayo::inputs": [],
                    "durable": { "#map": [[{ "#bigint": "42" }, [7]]] },
                    "pending": [
                        { "id": { "#bigint": "1" }, "key": { "#bigint": "42" }, "op": { "tag": "Some", "value": [8] } }
                    ],
                    "next_id": { "#bigint": "2" }
                }
            ]
        });
        std::fs::write(&trace_path, serde_json::to_string_pretty(&itf).expect("json"))
            .expect("write kv itf");

        let args = DapArgs {
            spec: storage_spec.clone(),
            trace: trace_path,
            tool: Some("dap".to_owned()),
            handler: Some("StorageDebugView".to_owned()),
            replay: false,
            sandbox: ToolSandboxArg::Core,
            at: Some(0),
            steps: None,
            stdio: true,
            refinement: None,
        };
        let mut session = DapSession::open(&args)
            .expect("open storage dap")
            .expect("opened");

        let view_msgs = run_requests(
            &mut session,
            &[json!({ "seq": 1, "type": "request", "command": "kayo/views", "arguments": {} })],
        );
        let views = find_resp(&view_msgs, 1)["body"]["views"]
            .as_array()
            .expect("views");
        let kv_view = views
            .iter()
            .find(|v| v["id"] == json!("kv_disk_table"))
            .expect("kv_disk_table");
        assert!(
            !kv_view["payload"].is_null(),
            "non-string keys must still yield valid parseable JSON payload: {}",
            kv_view["payloadJson"]
        );
        assert_eq!(kv_view["payload"]["durable_count"], json!(1));
        assert_eq!(kv_view["payload"]["pending_count"], json!(1));
        assert_eq!(kv_view["payload"]["rows"][0]["key"], json!({ "#bigint": "42" }));
        assert_eq!(kv_view["payload"]["rows"][0]["status"], json!("dirty"));

        // [H5] CrashSession non-tip cursor & refinement mismatch must be rejected.
        let wal_spec = storage_spec.join("spec/wal_examples.kayo");
        let wal_core = elaborate_project_or_path(&wal_spec).expect("elaborate wal_examples");
        session.spec_core = Some(Arc::new(wal_core));
        session.attach_crash_refinement("FixedWalRefinesKv");

        let crash_msgs = run_requests(
            &mut session,
            &[
                json!({
                    "seq": 2,
                    "type": "request",
                    "command": "kayo/fork",
                    "arguments": {
                        "crashAction": { "kind": "power_loss", "faultIndex": 0, "autoRecover": true }
                    }
                }),
                // Move cursor back off the tip (step 0 of multi-step crash trace).
                json!({ "seq": 3, "type": "request", "command": "goto", "arguments": { "threadId": 1, "step": 0 } }),
                json!({
                    "seq": 4,
                    "type": "request",
                    "command": "kayo/fork",
                    "arguments": {
                        "crashAction": { "kind": "power_loss", "faultIndex": 0, "autoRecover": true }
                    }
                }),
            ],
        );
        assert_eq!(find_resp(&crash_msgs, 2)["success"], json!(true));
        assert_eq!(
            find_resp(&crash_msgs, 4)["success"],
            json!(false),
            "crashAction must fail when cursor is not at tip of crash-backed universe"
        );
    }

    #[test]
    fn final_review_ktrc_replay_rejects_empty_actions_supports_init_state_and_bounds_fork() {
        use kayo_dsl::lang::core_ir::IntWidth;
        use kayo_lang_verify::lang::itf_replay::{
            ReplayCrashEpoch, ReplayItfMeta, prepare_core_for_init_state,
        };

        let dir = tempfile::tempdir().expect("tempdir");
        let spec_path = dir.path().join("spec.kayo");
        let spec_src = r"
machine Counter {
    states { Init, Second, Done }
    tapes { n: U64, }
    rule finish: Second -> Done {
        n: v => v + 1,
    }
}
";
        std::fs::write(&spec_path, spec_src).expect("write spec");
        let core = elaborate_project_or_path(&spec_path).expect("elaborate");
        let machine = core.resolve_machine("Counter").expect("Counter machine");
        let resealed =
            prepare_core_for_init_state(&core, machine, Some("Second")).expect("reseal");
        let init_tapes = BTreeMap::from([("n".to_owned(), Val::Int(IntWidth::U64, 0))]);
        let trace_actions = [TraceAction::Resume { handle_arms: &[] }];
        let rec = MachineTraceRecorder::record(
            &resealed,
            "Counter",
            init_tapes.clone(),
            &trace_actions,
            &WasmHooks::new(),
            NormativeLimits::DEFAULT,
        );
        assert_eq!(rec.steps().len(), 2);

        let meta = ReplayItfMeta::from_run(
            &core,
            "Counter",
            init_tapes,
            Some("Second".to_owned()),
            NormativeLimits::DEFAULT,
            vec![ReplayAction::Resume],
            BTreeMap::new(),
        )
        .expect("meta")
        .with_crash_epochs(vec![ReplayCrashEpoch {
            incarnation: 0,
            start_step: 0,
            faults: Vec::new(),
        }]);

        // 1) Forged .ktrc with actions: [] and non-empty incarnations must fail closed.
        let mut forged_input = KayotrcWriteInput::from_recorder_and_meta(&rec, &meta);
        forged_input.actions.clear();
        let forged_path = dir.path().join("forged.ktrc");
        write_kayotrc_file(&forged_path, &forged_input).expect("write forged");
        let mut forged_reader = KayotrcReader::open(&forged_path).expect("open forged");
        let forged_err =
            verify_ktrc_replay(&mut forged_reader, &core, &WasmHooks::new(), None)
                .expect_err("empty actions with total_steps > 1 must fail closed even with incarnations");
        assert!(matches!(forged_err, ReplayError::StateCountMismatch { .. } | ReplayError::Malformed(_)));

        // 2) Valid .ktrc with non-default init_state ("Second") must pass replay verification.
        let valid_input = KayotrcWriteInput::from_recorder_and_meta(&rec, &meta);
        let valid_path = dir.path().join("valid_init_state.ktrc");
        write_kayotrc_file(&valid_path, &valid_input).expect("write valid");
        let mut valid_reader = KayotrcReader::open(&valid_path).expect("open valid");
        verify_ktrc_replay(&mut valid_reader, &core, &WasmHooks::new(), None)
            .expect("valid non-default init_state ktrc must verify cleanly");

        // 3) kayo/fork must reject oversized actions & overrides arrays/maps.
        std::fs::write(dir.path().join("dap.kayo"), TOY_DAP_TOOL_SRC).expect("write dap.kayo");
        std::fs::write(
            dir.path().join("kayo.toml"),
            "[package]\nname = \"counter\"\nversion = \"0.1.0\"\nentry = \"spec.kayo\"\n\n[tools]\ndap = \"dap.kayo\"\n",
        )
        .expect("write kayo.toml");
        let mut session = DapSession::open(&DapArgs {
            spec: dir.path().to_path_buf(),
            trace: valid_path,
            tool: None,
            handler: None,
            replay: false,
            sandbox: ToolSandboxArg::Core,
            at: Some(0),
            steps: None,
            stdio: true,
            refinement: None,
        })
        .expect("open")
        .expect("session");
        let too_many_actions = vec![json!({"kind": "resume"}); MAX_FORK_PROBE_ACTIONS + 1];
        let mut too_many_overrides = Map::new();
        for i in 0..=MAX_FORK_TAPE_OVERRIDES {
            too_many_overrides.insert(format!("k{i}"), json!(0));
        }
        let msgs = run_requests(
            &mut session,
            &[
                json!({
                    "seq": 1,
                    "type": "request",
                    "command": "kayo/fork",
                    "arguments": { "actions": too_many_actions }
                }),
                json!({
                    "seq": 2,
                    "type": "request",
                    "command": "kayo/fork",
                    "arguments": { "overrides": too_many_overrides }
                }),
            ],
        );
        assert_eq!(find_resp(&msgs, 1)["success"], json!(false));
        assert_eq!(find_resp(&msgs, 2)["success"], json!(false));
    }

    #[test]
    fn dap_propagates_real_spec_rule_spans_to_debug_view_frames() {
        let storage_spec = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../semantics/kayo-storage");
        let kv_disk_src =
            std::fs::read_to_string(storage_spec.join("spec/kv_disk.kayo")).expect("read kv_disk.kayo");
        let expected_put_line = kv_disk_src
            .lines()
            .enumerate()
            .find_map(|(i, line)| line.trim_start().starts_with("rule put(").then_some((i + 1) as u64))
            .expect("rule put in kv_disk.kayo");

        let dir = tempfile::tempdir().expect("tempdir");
        let trace_path = dir.path().join("kv_disk_spans.itf.json");
        let itf = json!({
            "#meta": {
                "format": "ITF",
                "kayo": {
                    "end": { "kind": "ok" },
                    "replay": { "machine": "KvDisk" }
                }
            },
            "vars": ["durable", "pending", "next_id", "kayo::rule", "kayo::inputs"],
            "states": [
                {
                    "#meta": { "index": 0 },
                    "kayo::rule": "kayo::init",
                    "kayo::inputs": [],
                    "durable": { "#map": [] },
                    "pending": [],
                    "next_id": { "#bigint": "0" }
                },
                {
                    "#meta": { "index": 1 },
                    "kayo::rule": "put",
                    "kayo::inputs": ["k1", [1]],
                    "durable": { "#map": [] },
                    "pending": [],
                    "next_id": { "#bigint": "1" }
                }
            ]
        });
        std::fs::write(&trace_path, serde_json::to_string_pretty(&itf).expect("json"))
            .expect("write itf");

        let args = DapArgs {
            spec: storage_spec,
            trace: trace_path,
            tool: Some("dap".to_owned()),
            handler: Some("StorageDebugView".to_owned()),
            replay: false,
            sandbox: ToolSandboxArg::Core,
            at: Some(1),
            steps: None,
            stdio: true,
            refinement: None,
        };
        let mut session = DapSession::open(&args)
            .expect("open storage dap")
            .expect("opened");

        let step = session.current_universe_mut().get_step(1).expect("step 1");
        assert!(
            step.state_json.get().is_none() && step.inputs_json.get().is_none(),
            "TraceStep JSON caches must stay lazy until requested"
        );

        let frames = session.frames_for_step(1).expect("frames for step 1");
        assert_eq!(frames.len(), 2);
        assert_eq!(frames[0].name, "kv_disk::put");
        assert_eq!(frames[0].uri.as_deref(), Some("spec/kv_disk.kayo"));
        let span = frames[0]
            .span
            .as_ref()
            .expect("StorageDebugView must forward real spec rule_span for KvDisk::put");
        assert_eq!(span.line, expected_put_line);
        assert!(span.start < span.end, "real AST span must be non-empty: {span:?}");
        assert!(span.col >= 1);
    }

    #[test]
    fn review_h1_rule_uri_indexing_confines_to_spec_root_and_blocks_symlink_escape() {
        let dir = tempfile::tempdir().expect("tempdir");
        let outside_dir = dir.path().join("outside");
        let proj_dir = dir.path().join("proj");
        std::fs::create_dir_all(&outside_dir).expect("mkdir outside");
        std::fs::create_dir_all(proj_dir.join("src")).expect("mkdir proj/src");

        let secret_src = outside_dir.join("secret.kayo");
        std::fs::write(
            &secret_src,
            "pub machine Escaped {\n    tapes { x: U64, }\n    rule leak(k: U64) { x: v => v + k, }\n}\n",
        )
        .expect("write secret.kayo");

        let main_kayo = proj_dir.join("src/main.kayo");
        std::fs::write(&main_kayo, TOY_VM_SRC).expect("write main.kayo");
        let canon_root = std::fs::canonicalize(&proj_dir).expect("canonical proj_dir");

        // 1. Missing spec_root must fail closed and emit zero URIs (never leak host paths).
        let (no_root_mr, no_root_by_name) = index_spec_rule_locations(Some(&main_kayo), None);
        assert!(no_root_mr.is_empty() && no_root_by_name.is_empty());

        // 2. Out-of-root entry file must never index or leak host path.
        let (out_mr, out_by_name) =
            index_spec_rule_locations(Some(&secret_src), Some(&canon_root));
        assert!(out_mr.is_empty() && out_by_name.is_empty());

        // 3. Symlinked module escaping spec_root must never leak into rule_uri.
        #[cfg(unix)]
        {
            let link_path = proj_dir.join("src/escaped.kayo");
            std::os::unix::fs::symlink(&secret_src, &link_path).expect("symlink secret.kayo");
            let importing_entry = proj_dir.join("src/import_escape.kayo");
            std::fs::write(
                &importing_entry,
                "import escaped::{Escaped};\npub fn ok() -> U64 { 1 }\n",
            )
            .expect("write import_escape.kayo");
            let (sym_mr, sym_by_name) =
                index_spec_rule_locations(Some(&importing_entry), Some(&canon_root));
            assert!(
                sym_mr.is_empty() && sym_by_name.is_empty(),
                "symlinked module escaping spec_root must not leak rule locations: {sym_mr:?}"
            );
        }

        // 4. Confined in-root spec indexes strictly relative URIs.
        let (ok_mr, ok_by_name) =
            index_spec_rule_locations(Some(&main_kayo), Some(&canon_root));
        let add_loc = ok_mr
            .get(&("ToyVm".to_owned(), "add".to_owned()))
            .or_else(|| ok_by_name.get("add"))
            .expect("confined rule must be indexed");
        assert_eq!(add_loc.uri, "src/main.kayo");
        assert!(!Path::new(&add_loc.uri).is_absolute());
    }
}
