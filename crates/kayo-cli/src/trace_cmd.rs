#![forbid(unsafe_code)]
//! `kayo trace`: time-travel trace inspection, summarization, bisection, watchpoints, slicing,
//! Whyline (`--why-not` / `--why-value`), counterfactual replay (`--fork-at`), CAS pinning, and
//! deterministic replay over ADR-015 `.itf.json` (including >32 MiB indexed) and Tier-2 `.ktrc`
//! traces.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs::File;
use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use clap::{Args, ValueEnum};
use kayo_cas_core::{ArtifactKind, CAS_BLOB_SCHEMA_VERSION, ContentDigest, store::CasStore};
use kayo_dsl::lang::core_eval::{
    MachineTraceRecorder, NormativeLimits, StepTraceEntry, TraceAction, TraceEnd,
};
use kayo_dsl::lang::core_ir::{CoreMachine, CoreProgram, TypeExpr, VariantKind};
use kayo_dsl::lang::elaborate_project_or_path;
use kayo_dsl::lang::project::{WasmHooks, check_hook_replay, load_project};
use kayo_dsl::lang::val::{CtorStructVal, CtorVal, StepVal, StructVal, Val};
use kayo_hooks::tape::HookCassette;
use kayo_lang_verify::lang::itf_export::export_trace_to_itf_json;
use kayo_lang_verify::lang::itf_replay::{
    REPLAY_SCHEMA_V1, REPLAY_SCHEMA_V2, ReplayAction, ReplayError, ReplaySpecSnapshot,
    decode_itf_value, decode_itf_variant, elaborate_from_snapshot, machine_exec_digest,
    replay_itf_trace,
};
use kayo_lang_verify::lang::kayotrc::{
    KAYOTRC_MAGIC, KayotrcIncarnation, KayotrcReader, KayotrcWriteInput, WireBigInt, WireTraceEnd,
    WireVal, build_replaying_hooks_at, pin_trace_in_cas, write_kayotrc_bytes,
};
use kayo_lang_verify::lang::slicing::{
    ThinSliceOptions, WhyNotRuleVerdict, thin_slice, why_not_rule, why_value,
};
use kayo_lang_verify::lang::trace_engine::{
    BisectMode, DEFAULT_PROBE_MAX_STEPS, LARGE_ITF_THRESHOLD_BYTES, NormalizedStep, ProbeAction,
    ReplayProbeOptions, SummaryMode, TraceEngine, TracePredicate, WatchDirection,
};
use serde::Serialize;
use serde_json::{Value, json};

use crate::CliError;
use crate::cache_adapter::default_user_cas_dir;
use crate::inspect_cmd::read_bounded_utf8;

const RULE_VAR: &str = "kayo::rule";
const INPUTS_VAR: &str = "kayo::inputs";
const EVENTS_VAR: &str = "kayo::events";
const STATE_VAR: &str = "kayo::state";

/// Summary mode selector for `kayo trace --summary`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum SummaryModeArg {
    /// High-level overview (steps, rules, incarnations, phases, changed dims, end verdict).
    Overview,
    /// Incarnation/crash epoch boundaries and hardware faults.
    Incarnations,
    /// Contiguous machine typestate phases across the trace.
    Phases,
    /// Rule firing frequency histogram.
    Rules,
    /// Step-by-step compact digest within `[--window-start, --window-end]`.
    Window,
}

/// Bisection strategy selector for `kayo trace --bisect-mode`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, ValueEnum)]
pub enum BisectModeArg {
    /// O(log N) binary search assuming predicate is monotone (`false* true+`).
    #[default]
    Monotone,
    /// Linear scan returning the earliest matching step in range.
    First,
    /// Reverse linear scan returning the latest matching step in range.
    Last,
}

impl From<BisectModeArg> for BisectMode {
    fn from(value: BisectModeArg) -> Self {
        match value {
            BisectModeArg::Monotone => Self::MonotoneBisect,
            BisectModeArg::First => Self::FirstMatch,
            BisectModeArg::Last => Self::LastMatch,
        }
    }
}

/// Watchpoint search direction for `kayo trace --direction`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, ValueEnum)]
pub enum WatchDirectionArg {
    /// Search backward (`<= step`) for the most recent mutation.
    #[default]
    Backward,
    /// Search forward (`> step`) for the next mutation.
    Forward,
}

impl From<WatchDirectionArg> for WatchDirection {
    fn from(value: WatchDirectionArg) -> Self {
        match value {
            WatchDirectionArg::Backward => Self::Backward,
            WatchDirectionArg::Forward => Self::Forward,
        }
    }
}

/// Command-line arguments for `kayo inspect trace`.
#[derive(Debug, Clone, Args)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "direct CLI flag mapping for `kayo inspect trace`"
)]
pub struct TraceArgs {
    /// Path to an `.itf.json` or `.ktrc` trace file.
    pub file: PathBuf,
    /// Inspect 0-based step index `N` (also used as query step for `--watch`, `--why-not`,
    /// `--why-value`, and `--slice`).
    #[arg(long)]
    pub at: Option<usize>,
    /// Replay `#meta.kayo.replay` (or `.ktrc` actions) against `--spec` and verify equivalence.
    #[arg(long, requires = "spec")]
    pub replay: bool,
    /// Specification path (`.kayo` file, `kayo.toml`, or project directory).
    #[arg(long)]
    pub spec: Option<PathBuf>,
    /// Target machine name override when `--spec` declares multiple machines.
    #[arg(long)]
    pub machine: Option<String>,
    /// Summarize the trace (`overview`, `incarnations`, `phases`, `rules`, or `window`).
    #[arg(long, num_args = 0..=1, default_missing_value = "overview", value_enum)]
    pub summary: Option<SummaryModeArg>,
    /// Inclusive start step for `--summary window`.
    #[arg(long)]
    pub window_start: Option<u64>,
    /// Inclusive end step for `--summary window`.
    #[arg(long)]
    pub window_end: Option<u64>,
    /// Bisect or scan for a typed JSON `TracePredicate`.
    #[arg(long, value_name = "PREDICATE_JSON")]
    pub bisect: Option<String>,
    /// Search mode for `--bisect` (`monotone`, `first`, or `last`).
    #[arg(long, value_enum, default_value_t = BisectModeArg::Monotone)]
    pub bisect_mode: BisectModeArg,
    /// Inclusive start step for `--bisect`.
    #[arg(long)]
    pub from: Option<u64>,
    /// Inclusive end step for `--bisect`.
    #[arg(long)]
    pub to: Option<u64>,
    /// Watch for the nearest mutation of dotted dimension path `DIM_PATH`.
    #[arg(long, value_name = "DIM_PATH")]
    pub watch: Option<String>,
    /// Search direction for `--watch` (`backward` or `forward`).
    #[arg(long, value_enum, default_value_t = WatchDirectionArg::Backward)]
    pub direction: WatchDirectionArg,
    /// Inspect step `N` via `TraceEngine::inspect_step`.
    #[arg(long, value_name = "N")]
    pub step: Option<u64>,
    /// With `--step`, emit only the state diff relative to `step - 1`.
    #[arg(long)]
    pub diff_only: bool,
    /// With `--step --diff-only`, also list unchanged variable keys.
    #[arg(long)]
    pub unchanged_keys: bool,
    /// Fork counterfactual replay from step `N` (`TraceEngine::replay_probe`).
    #[arg(long, value_name = "STEP")]
    pub fork_at: Option<u64>,
    /// Override a tape (or `kayo::state`) at `--fork-at` using `KEY=JSON_VALUE` (repeatable).
    #[arg(long = "override", value_name = "KEY=JSON")]
    pub overrides: Vec<String>,
    /// Guide counterfactual replay from remaining trace actions or another trace file path.
    #[arg(long, value_name = "TRACE_OR_REMAINING")]
    pub guided_by: Option<String>,
    /// Guide counterfactual replay using the remaining actions of the input trace.
    #[arg(long)]
    pub guided: bool,
    /// Maximum counterfactual steps for `--fork-at`.
    #[arg(long, default_value_t = DEFAULT_PROBE_MAX_STEPS)]
    pub max_steps: u64,
    /// Explain why `RULE` was disabled (or enabled) at `--at` / `--step`.
    #[arg(long, value_name = "RULE")]
    pub why_not: Option<String>,
    /// Explain why `DIM_PATH` holds its value at `--at` / `--step`.
    #[arg(long, value_name = "DIM_PATH")]
    pub why_value: Option<String>,
    /// Compute backward thin slice for `DIM_PATH` at `--at` / `--step`.
    #[arg(long, value_name = "DIM_PATH")]
    pub slice: Option<String>,
    /// Include explanatory/control dependencies (`ExplDeps`) in `--slice`.
    #[arg(long)]
    pub include_explanatory: bool,
    /// Maximum backward traversal depth for `--slice`.
    #[arg(long, default_value_t = 16)]
    pub max_depth: usize,
    /// Maximum slice nodes returned by `--slice`.
    #[arg(long, default_value_t = 64)]
    pub max_nodes: usize,
    /// Pin this trace (converting `.itf.json` to `.ktrc` if needed) under CAS GC root `ROOT_NAME`.
    #[arg(long, value_name = "ROOT_NAME")]
    pub pin: Option<String>,
    /// CAS directory override for `--pin` or CAS snapshot loading (defaults to per-user cache).
    #[arg(long)]
    pub cache_dir: Option<PathBuf>,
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

#[derive(Debug, Serialize)]
struct TracePinReport {
    file: String,
    root_name: String,
    cache_dir: PathBuf,
    trace_digest: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    spec_snapshot_digest: Option<String>,
    pinned_blobs: usize,
    ktrc_bytes: usize,
    converted_from_itf: bool,
}

#[derive(Debug, Serialize)]
struct TraceOnlyWhyValueReport {
    queried_step: usize,
    dim_path: String,
    defining_step: usize,
    rule: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    old_value: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    new_value: Option<Value>,
    note: &'static str,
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

fn is_ktrc_file(path: &Path) -> Result<bool, CliError> {
    let mut f = File::open(path)?;
    let mut probe = [0_u8; 8];
    let n = f.read(&mut probe)?;
    Ok((n == 8 && probe == KAYOTRC_MAGIC)
        || path.extension().and_then(|e| e.to_str()) == Some("ktrc"))
}

fn resolve_cas_dir(explicit: Option<&Path>) -> Result<PathBuf, CliError> {
    explicit
        .map(Path::to_path_buf)
        .or_else(default_user_cas_dir)
        .ok_or_else(|| {
            CliError::InvalidArgument(
                "no cache directory: pass --cache-dir or set an absolute XDG_CACHE_HOME or HOME"
                    .to_owned(),
            )
        })
}

fn load_optional_core_for_engine(
    args: &TraceArgs,
    engine: &TraceEngine,
) -> Result<Option<(CoreProgram, WasmHooks)>, CliError> {
    if let Some(spec_path) = args.spec.as_deref() {
        return Ok(Some(load_spec_with_hooks(spec_path)?));
    }
    if let Some(snap_hex) = engine.spec_snapshot_digest()
        && let Ok(cas_dir) = resolve_cas_dir(args.cache_dir.as_deref())
        && cas_dir.is_dir()
        && let Ok(store) = CasStore::open(&cas_dir)
        && let Ok(digest) = kayo_cas_core::store::parse_digest_hex(&snap_hex)
        && let Ok(Some(snap)) = ReplaySpecSnapshot::load_from_cas(&store, &digest)
    {
        let core = elaborate_from_snapshot(&snap)
            .map_err(|e| CliError::InvalidArgument(format!("CAS snapshot elaboration failed: {e}")))?;
        return Ok(Some((core, BTreeMap::new())));
    }
    Ok(None)
}

fn resolve_machine_name<'a>(
    engine: &TraceEngine,
    core: &'a CoreProgram,
    machine_override: Option<&str>,
) -> Result<&'a CoreMachine, CliError> {
    if let Ok(m) = engine.resolve_target_machine(core, machine_override) {
        return Ok(m);
    }
    if machine_override.is_none() && core.machines.len() == 1 {
        return Ok(&core.machines[0]);
    }
    engine
        .resolve_target_machine(core, machine_override)
        .map_err(|e| CliError::InvalidArgument(e.to_string()))
}

fn query_step_index(args: &TraceArgs, total_steps: u64) -> Result<usize, CliError> {
    let raw = if let Some(at) = args.at {
        at as u64
    } else if let Some(step) = args.step {
        step
    } else {
        total_steps.saturating_sub(1)
    };
    if total_steps == 0 || raw >= total_steps {
        return Err(CliError::InvalidArgument(format!(
            "step index {raw} out of range (trace has {total_steps} state(s))"
        )));
    }
    usize::try_from(raw)
        .map_err(|_| CliError::InvalidArgument(format!("step index {raw} exceeds platform usize")))
}

fn step_view_from_normalized(norm: NormalizedStep) -> Result<StepView, CliError> {
    let step_index = usize::try_from(norm.step).map_err(|_| {
        CliError::InvalidArgument(format!("step index {} exceeds usize", norm.step))
    })?;
    let inputs = if norm.inputs.is_empty() && norm.rule == "kayo::init" {
        None
    } else {
        Some(Value::Array(norm.inputs))
    };
    let events = (!norm.events.is_empty()).then_some(Value::Array(norm.events));
    Ok(StepView {
        step_index,
        rule: Some(norm.rule),
        inputs,
        events,
        variables: norm.state_vars,
    })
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
    let mut val = serde_json::to_value(value)?;
    if let Value::Object(ref mut map) = val {
        map.entry("schema".to_owned())
            .or_insert_with(|| Value::String("kayo-trace/1".to_owned()));
    }
    let mut text = serde_json::to_string_pretty(&val)?;
    text.push('\n');
    Ok(text)
}

fn run_inspect(args: &TraceArgs, json_output: bool) -> Result<(bool, String), CliError> {
    let is_ktrc = is_ktrc_file(&args.file)?;
    let file_len = std::fs::metadata(&args.file)?.len();

    if !is_ktrc && file_len < LARGE_ITF_THRESHOLD_BYTES {
        let text = read_bounded_utf8(&args.file)?;
        let itf: Value = serde_json::from_str(&text)?;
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
        return render_inspect_report(
            &TraceInspectReport {
                file: args.file.display().to_string(),
                total_steps: states.len(),
                vars,
                kayo,
                step,
            },
            json_output,
        );
    }

    let mut engine = TraceEngine::open(&args.file)
        .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
    let total_steps = usize::try_from(engine.total_steps()).unwrap_or(usize::MAX);
    let step = match args.at {
        Some(n) => {
            let norm = engine
                .read_step(n as u64)
                .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
            Some(step_view_from_normalized(norm)?)
        }
        None => None,
    };
    let kayo = json!({
        "format": if is_ktrc { "ktrc" } else { "itf-indexed" },
        "machine": engine.recorded_machine(),
        "end": engine.end_summary(),
        "incarnations": engine.incarnations().len(),
    });
    render_inspect_report(
        &TraceInspectReport {
            file: args.file.display().to_string(),
            total_steps,
            vars: engine.vars(),
            kayo,
            step,
        },
        json_output,
    )
}

fn render_inspect_report(
    report: &TraceInspectReport,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    if json_output {
        return Ok((true, render_json(report)?));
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

fn run_replay(args: &TraceArgs, json_output: bool) -> Result<(bool, String), CliError> {
    let spec_path = args.spec.as_deref().ok_or_else(|| {
        CliError::InvalidArgument("`--replay` requires `--spec <path>`".to_owned())
    })?;
    let (core, wasm_hooks) = load_spec_with_hooks(spec_path)?;

    if is_ktrc_file(&args.file)? {
        return run_ktrc_replay(args, spec_path, &core, &wasm_hooks, json_output);
    }

    let text = read_bounded_utf8(&args.file)?;
    let itf: Value = serde_json::from_str(&text)?;
    let hooks_ref = (!wasm_hooks.is_empty()).then_some(&wasm_hooks);

    match replay_itf_trace(&core, &itf, hooks_ref) {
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
            render_replay_ok(&report, json_output)
        }
        Err(err) => render_replay_failure(args, spec_path, &err, json_output),
    }
}

struct KtrcFailureCtx<'a> {
    args: &'a TraceArgs,
    spec_path: &'a Path,
    machine: Option<&'a str>,
    machine_digest: Option<&'a str>,
    total_steps: usize,
    json_output: bool,
}

fn render_ktrc_replay_failure(
    ctx: &KtrcFailureCtx<'_>,
    error_kind: &str,
    error: String,
) -> Result<(bool, String), CliError> {
    if ctx.json_output {
        let report = TraceReplayReport {
            verified: false,
            file: ctx.args.file.display().to_string(),
            spec: ctx.spec_path.display().to_string(),
            machine: ctx.machine.map(str::to_owned),
            machine_digest: ctx.machine_digest.map(str::to_owned),
            total_steps: Some(ctx.total_steps),
            end: None,
            kayo: None,
            step: None,
            error_kind: Some(error_kind.to_owned()),
            error: Some(error),
        };
        return Ok((false, render_json(&report)?));
    }
    Ok((false, format!("replay failed ({error_kind}): {error}\n")))
}

fn prepare_core_for_ktrc_init_state<'a>(
    core: &'a CoreProgram,
    machine_name: &str,
    init_state: Option<&str>,
) -> Result<std::borrow::Cow<'a, CoreProgram>, CliError> {
    let Some(state_name) = init_state else {
        return Ok(std::borrow::Cow::Borrowed(core));
    };
    let machine = core
        .machines
        .iter()
        .find(|m| m.name == machine_name)
        .ok_or_else(|| CliError::InvalidArgument(format!("unknown machine `{machine_name}`")))?;
    let idx = machine
        .states
        .iter()
        .position(|v| v.name == state_name)
        .ok_or_else(|| {
            CliError::InvalidArgument(format!(
                "ktrc init_state `{state_name}` not found on machine `{machine_name}`"
            ))
        })?;
    if !matches!(machine.states[idx].kind, VariantKind::Unit) {
        return Err(CliError::InvalidArgument(format!(
            "ktrc init_state `{state_name}` on `{machine_name}` must be a unit variant"
        )));
    }
    if idx == 0 {
        return Ok(std::borrow::Cow::Borrowed(core));
    }
    let target = machine_name.to_owned();
    let resealed = core.try_reseal(|d| {
        for m in d.machines.iter_mut().filter(|m| m.name == target) {
            m.states.swap(0, idx);
        }
    })?;
    Ok(std::borrow::Cow::Owned(resealed))
}

fn load_ktrc_hook_cassettes(
    cas_dir: Option<&Path>,
    hook_tape_digests: &BTreeMap<String, String>,
) -> Result<BTreeMap<String, HookCassette>, CliError> {
    if hook_tape_digests.is_empty() {
        return Ok(BTreeMap::new());
    }
    let dir = resolve_cas_dir(cas_dir)?;
    let store = CasStore::open(&dir)?;
    let mut out = BTreeMap::new();
    for (hook, hex) in hook_tape_digests {
        let digest = kayo_cas_core::store::parse_digest_hex(hex).map_err(|e| {
            CliError::InvalidArgument(format!(
                "invalid CAS HookTape digest `{hex}` for hook `{hook}`: {e}"
            ))
        })?;
        let Some((kind, payload)) = store.get_blob(&digest)? else {
            return Err(CliError::InvalidArgument(format!(
                "missing CAS HookTape blob {digest} for hook `{hook}` in {}",
                dir.display()
            )));
        };
        if kind != ArtifactKind::HookTape {
            return Err(CliError::InvalidArgument(format!(
                "CAS blob {digest} for hook `{hook}` has kind {kind:?}, expected HookTape"
            )));
        }
        let cassette = HookCassette::decode(&payload).map_err(|e| {
            CliError::InvalidArgument(format!("failed to decode HookTape `{hook}`: {e}"))
        })?;
        out.insert(hook.clone(), cassette);
    }
    Ok(out)
}

fn verify_ktrc_replayed_steps(
    reader: &mut KayotrcReader,
    replayed: &MachineTraceRecorder,
    expected_steps: u64,
    expected_end: &WireTraceEnd,
) -> Result<Option<(&'static str, String)>, CliError> {
    let replayed_steps = replayed.steps();
    if replayed_steps.len() as u64 != expected_steps {
        return Ok(Some((
            "step-count-mismatch",
            format!(
                "replayed {} step(s), but ktrc trace recorded {expected_steps} step(s)",
                replayed_steps.len(),
            ),
        )));
    }

    for (idx, rep) in replayed_steps.iter().enumerate() {
        let rec = reader
            .read_step(idx as u64)
            .map_err(|e| CliError::InvalidArgument(format!("ktrc read step {idx}: {e}")))?;
        let mut recorded_tapes = BTreeMap::new();
        for (k, wv) in rec.tapes {
            let val = wv.into_val().map_err(|e| {
                CliError::InvalidArgument(format!("ktrc step {idx} tape `{k}` decode: {e}"))
            })?;
            recorded_tapes.insert(k, val);
        }
        let recorded_state = rec.state.into_val().map_err(|e| {
            CliError::InvalidArgument(format!("ktrc step {idx} state decode: {e}"))
        })?;
        let (replayed_tapes, replayed_state) = match &rep.state_after {
            Val::Step(sv) => (&sv.tapes, &sv.state),
            other => {
                return Ok(Some((
                    "state-divergence",
                    format!("step {idx}: unexpected non-Step replayed value {other:?}"),
                )));
            }
        };
        if rec.rule_name != rep.rule_name
            || &recorded_tapes != replayed_tapes
            || &recorded_state != replayed_state
        {
            return Ok(Some((
                "state-divergence",
                format!(
                    "divergence at step {idx}: recorded rule `{}` vs replayed `{}` (tapes_match={}, state_match={})",
                    rec.rule_name,
                    rep.rule_name,
                    &recorded_tapes == replayed_tapes,
                    &recorded_state == replayed_state
                ),
            )));
        }
    }

    let replayed_end = WireTraceEnd::from(replayed.end());
    if &replayed_end != expected_end {
        return Ok(Some((
            "end-mismatch",
            format!("terminal end mismatch: recorded {expected_end:?}, replayed {replayed_end:?}"),
        )));
    }

    Ok(None)
}

fn run_ktrc_replay(
    args: &TraceArgs,
    spec_path: &Path,
    core: &CoreProgram,
    wasm_hooks: &WasmHooks,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let mut reader = Box::new(
        KayotrcReader::open(&args.file).map_err(|e| CliError::InvalidArgument(e.to_string()))?,
    );
    let header = reader.header().clone();
    let total_steps_usize = usize::try_from(header.total_steps).unwrap_or(usize::MAX);
    let current_digest = machine_exec_digest(core, &header.machine)?;
    let fail_ctx = KtrcFailureCtx {
        args,
        spec_path,
        machine: Some(&header.machine),
        machine_digest: Some(&current_digest),
        total_steps: total_steps_usize,
        json_output,
    };
    if current_digest != header.spec_digest {
        return render_ktrc_replay_failure(
            &fail_ctx,
            "stale-digest",
            format!(
                "machine digest mismatch: recorded {}, current {current_digest}",
                header.spec_digest
            ),
        );
    }

    let mut init_tapes = BTreeMap::new();
    for (k, wv) in header.init_tapes {
        init_tapes.insert(
            k,
            wv.into_val()
                .map_err(|e| CliError::InvalidArgument(format!("ktrc init tape decode: {e}")))?,
        );
    }
    let actions = reader
        .read_all_actions()
        .map_err(|e| CliError::InvalidArgument(format!("ktrc action decode: {e}")))?;
    if header.total_steps > 1 && actions.is_empty() {
        return render_ktrc_replay_failure(
            &fail_ctx,
            "empty-actions",
            format!(
                "ktrc trace records {} step(s) but contains zero replay actions",
                header.total_steps
            ),
        );
    }

    let limits = NormativeLimits::try_from(header.limits)
        .map_err(|e| CliError::InvalidArgument(format!("ktrc limits decode: {e}")))?;
    let cassettes = load_ktrc_hook_cassettes(args.cache_dir.as_deref(), &header.hook_tape_digests)?;
    let effective_hooks = if cassettes.is_empty() {
        wasm_hooks.clone()
    } else {
        build_replaying_hooks_at(wasm_hooks, &cassettes, &BTreeMap::new())
            .map_err(|e| CliError::InvalidArgument(format!("ktrc hook replay setup: {e}")))?
    };
    let effective_core =
        prepare_core_for_ktrc_init_state(core, &header.machine, header.init_state.as_deref())?;
    let trace_actions: Vec<TraceAction<'_>> =
        actions.iter().map(ReplayAction::to_trace_action).collect();
    let replayed = MachineTraceRecorder::record(
        &effective_core,
        &header.machine,
        init_tapes,
        &trace_actions,
        &effective_hooks,
        limits,
    );

    if !cassettes.is_empty()
        && let Err(err) = check_hook_replay(&effective_hooks)
    {
        return render_ktrc_replay_failure(&fail_ctx, "hook-replay-mismatch", err.to_string());
    }

    if let Some((kind, detail)) =
        verify_ktrc_replayed_steps(&mut reader, &replayed, header.total_steps, &header.end)?
    {
        return render_ktrc_replay_failure(&fail_ctx, kind, detail);
    }

    let mut engine = Box::new(
        TraceEngine::open(&args.file).map_err(|e| CliError::InvalidArgument(e.to_string()))?,
    );
    let step = match args.at {
        Some(n) => {
            let norm = engine
                .read_step(n as u64)
                .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
            Some(step_view_from_normalized(norm)?)
        }
        None => None,
    };
    let report = TraceReplayReport {
        verified: true,
        file: args.file.display().to_string(),
        spec: spec_path.display().to_string(),
        machine: Some(header.machine),
        machine_digest: Some(current_digest),
        total_steps: Some(total_steps_usize),
        end: Some(engine.end_summary()),
        kayo: Some(json!({ "format": "ktrc", "schema": header.schema })),
        step,
        error_kind: None,
        error: None,
    };
    render_replay_ok(&report, json_output)
}

fn render_replay_ok(
    report: &TraceReplayReport,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    if json_output {
        return Ok((true, render_json(report)?));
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

fn run_summary(
    args: &TraceArgs,
    mode_arg: SummaryModeArg,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let mut engine = TraceEngine::open(&args.file)
        .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
    let mode = match mode_arg {
        SummaryModeArg::Overview => SummaryMode::Overview,
        SummaryModeArg::Incarnations => SummaryMode::Incarnations,
        SummaryModeArg::Phases => SummaryMode::Phases,
        SummaryModeArg::Rules => SummaryMode::Rules,
        SummaryModeArg::Window => SummaryMode::Window {
            start: args.window_start.unwrap_or(0),
            end: args
                .window_end
                .unwrap_or_else(|| engine.total_steps().saturating_sub(1)),
        },
    };
    let summary = engine
        .summarize(mode)
        .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
    if json_output {
        return Ok((true, render_json(&summary)?));
    }
    let mut out = String::new();
    let _ = writeln!(
        out,
        "trace summary ({}, {} step(s), machine: {})",
        summary.source_kind,
        summary.total_steps,
        summary.machine.as_deref().unwrap_or("<unknown>")
    );
    if let Some(crash) = &summary.crash_meta {
        let _ = writeln!(
            out,
            "crash: refinement={} depth={:?} diagnosis={:?}",
            crash.refinement.as_deref().unwrap_or("<none>"),
            crash.depth,
            crash.diagnosis
        );
    }
    if !summary.incarnations.is_empty() {
        let _ = writeln!(out, "incarnations: {}", summary.incarnations.len());
        for inc in &summary.incarnations {
            let _ = writeln!(
                out,
                "  inc {}: steps {}..={} ({} step(s), {} fault(s))",
                inc.incarnation,
                inc.start_step,
                inc.end_step,
                inc.step_count,
                inc.crash_faults.len()
            );
        }
    }
    if !summary.phases.is_empty() {
        let _ = writeln!(out, "phases: {}", summary.phases.len());
        for p in &summary.phases {
            let _ = writeln!(
                out,
                "  inc {} {} [{}..={}] ({})",
                p.incarnation, p.state_tag, p.start_step, p.end_step, p.step_count
            );
        }
    }
    if !summary.rule_histogram.is_empty() {
        let _ = writeln!(out, "rules:");
        for (rule, count) in &summary.rule_histogram {
            let _ = writeln!(out, "  {rule}: {count}");
        }
    }
    if let Some(steps) = &summary.window_steps {
        let _ = writeln!(out, "window ({} step(s)):", steps.len());
        for s in steps {
            let _ = writeln!(
                out,
                "  step {} [inc {}] {} changed=[{}]",
                s.step,
                s.incarnation,
                s.rule,
                s.changed_dims.join(", ")
            );
        }
    }
    Ok((true, out))
}

fn run_bisect(
    args: &TraceArgs,
    predicate_json: &str,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let predicate: TracePredicate = serde_json::from_str(predicate_json).map_err(|e| {
        CliError::InvalidArgument(format!("invalid --bisect predicate JSON: {e}"))
    })?;
    let mut engine = TraceEngine::open(&args.file)
        .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
    let loaded = load_optional_core_for_engine(args, &engine)?;
    let core_ref = loaded.as_ref().map(|(c, _)| c);
    let range = match (args.from, args.to) {
        (Some(s), Some(e)) => Some((s, e)),
        (Some(s), None) => Some((s, engine.total_steps().saturating_sub(1))),
        (None, Some(e)) => Some((0, e)),
        (None, None) => None,
    };
    let result = engine
        .bisect_with_program(args.bisect_mode.into(), &predicate, range, core_ref)
        .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
    if json_output {
        return Ok((true, render_json(&result)?));
    }
    let mut out = String::new();
    if result.found {
        let _ = writeln!(
            out,
            "bisect matched step {} (before: {:?}, evaluated {} step(s))",
            result.match_step.unwrap_or(0),
            result.before_step,
            result.steps_evaluated
        );
        if let Some(diff) = &result.diff {
            for (k, ch) in &diff.changed {
                let _ = writeln!(out, "  ~ {k}: {} -> {}", ch.before, ch.after);
            }
            for (k, v) in &diff.added {
                let _ = writeln!(out, "  + {k}: {v}");
            }
            for (k, v) in &diff.removed {
                let _ = writeln!(out, "  - {k}: {v}");
            }
        }
    } else {
        let _ = writeln!(
            out,
            "bisect: no matching step in [{}..={}] (evaluated {} step(s))",
            result.range_start, result.range_end, result.steps_evaluated
        );
    }
    Ok((true, out))
}

fn run_watch(
    args: &TraceArgs,
    dim_path: &str,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let mut engine = TraceEngine::open(&args.file)
        .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
    let direction: WatchDirection = args.direction.into();
    let from_step = if let Some(at) = args.at {
        at as u64
    } else if let Some(step) = args.step {
        step
    } else {
        match direction {
            WatchDirection::Backward => engine.total_steps().saturating_sub(1),
            WatchDirection::Forward => 0,
        }
    };
    let result = engine
        .watch(dim_path, from_step, direction)
        .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
    if json_output {
        return Ok((true, render_json(&result)?));
    }
    let mut out = String::new();
    if result.found {
        let _ = writeln!(
            out,
            "watch `{}` ({:?} from {}): matched step {} ({})",
            result.dim_path,
            result.direction,
            result.from_step,
            result.match_step.unwrap_or(0),
            result.rule.as_deref().unwrap_or("<unknown>")
        );
        if let Some(before) = &result.before_value {
            let _ = writeln!(out, "  before: {before}");
        }
        if let Some(after) = &result.after_value {
            let _ = writeln!(out, "  after:  {after}");
        }
    } else {
        let _ = writeln!(
            out,
            "watch `{}` ({:?} from {}): no mutation found",
            result.dim_path, result.direction, result.from_step
        );
    }
    Ok((true, out))
}

fn run_step_inspect(
    args: &TraceArgs,
    step: u64,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let mut engine = TraceEngine::open(&args.file)
        .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
    let info = engine
        .inspect_step(step, args.diff_only, args.unchanged_keys)
        .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
    if json_output {
        return Ok((true, render_json(&info)?));
    }
    let mut out = String::new();
    let _ = writeln!(
        out,
        "step {} [inc {}] rule={}",
        info.step, info.incarnation, info.rule
    );
    if !info.inputs.is_empty() {
        let _ = writeln!(out, "  inputs: {}", Value::Array(info.inputs.clone()));
    }
    if !info.events.is_empty() {
        let _ = writeln!(out, "  events: {}", Value::Array(info.events.clone()));
    }
    if let Some(diff) = &info.diff {
        for (k, ch) in &diff.changed {
            let _ = writeln!(out, "  ~ {k}: {} -> {}", ch.before, ch.after);
        }
        for (k, v) in &diff.added {
            let _ = writeln!(out, "  + {k}: {v}");
        }
        for (k, v) in &diff.removed {
            let _ = writeln!(out, "  - {k}: {v}");
        }
        if let Some(unchanged) = &info.unchanged_keys {
            let _ = writeln!(out, "  unchanged: {}", unchanged.join(", "));
        }
    } else if let Some(state) = &info.state {
        for (k, v) in state {
            let _ = writeln!(out, "  {k}: {v}");
        }
    }
    Ok((true, out))
}

fn parse_overrides(
    raw_overrides: &[String],
) -> Result<(BTreeMap<String, Value>, Option<Value>), CliError> {
    let mut tape_overrides = BTreeMap::new();
    let mut state_override = None;
    for item in raw_overrides {
        let (key, val_str) = item.split_once('=').ok_or_else(|| {
            CliError::InvalidArgument(format!(
                "invalid `--override` `{item}`: expected `KEY=JSON_VALUE`"
            ))
        })?;
        let key = key.trim();
        if key.is_empty() {
            return Err(CliError::InvalidArgument(format!(
                "invalid `--override` `{item}`: key must be non-empty"
            )));
        }
        let val: Value = serde_json::from_str(val_str).map_err(|e| {
            CliError::InvalidArgument(format!(
                "invalid JSON in `--override {key}=...`: {e}"
            ))
        })?;
        if key == STATE_VAR {
            state_override = Some(val);
        } else {
            tape_overrides.insert(key.to_owned(), val);
        }
    }
    Ok((tape_overrides, state_override))
}

fn extract_guide_actions_from_file(
    guide_path: &Path,
    machine: &CoreMachine,
    fork_at: u64,
) -> Result<Vec<ProbeAction>, CliError> {
    let mut guide = TraceEngine::open(guide_path)
        .map_err(|e| CliError::InvalidArgument(format!("--guided-by `{}`: {e}", guide_path.display())))?;
    let input_rules: BTreeSet<&str> = machine
        .rules
        .iter()
        .filter(|r| r.has_input_parens || r.input.is_some())
        .map(|r| r.name.as_str())
        .collect();
    let mut actions = Vec::new();
    let next_step = fork_at.saturating_add(1);
    let start = if next_step < guide.total_steps() {
        next_step
    } else {
        1
    };
    for s in start..guide.total_steps() {
        let step = guide
            .read_step(s)
            .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
        if step.rule == "kayo::init" || step.rule == "kayo::crash" {
            continue;
        }
        if input_rules.contains(step.rule.as_str()) {
            actions.push(ProbeAction::Invoke {
                rule: step.rule,
                args: step.inputs,
            });
        } else if !matches!(actions.last(), Some(ProbeAction::Resume)) {
            actions.push(ProbeAction::Resume);
        }
    }
    Ok(actions)
}

fn run_fork(
    args: &TraceArgs,
    fork_at: u64,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let mut engine = TraceEngine::open(&args.file)
        .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
    if fork_at >= engine.total_steps() {
        return Err(CliError::InvalidArgument(format!(
            "fork step {fork_at} out of range (trace has {} state(s))",
            engine.total_steps()
        )));
    }
    let (core, wasm_hooks) = load_optional_core_for_engine(args, &engine)?.ok_or_else(|| {
        CliError::InvalidArgument(
            "`--fork-at` requires `--spec <path>` (or a trace with a pinned CAS spec snapshot)"
                .to_owned(),
        )
    })?;
    let machine = resolve_machine_name(&engine, &core, args.machine.as_deref())?;
    let (tape_overrides, state_override) = parse_overrides(&args.overrides)?;

    let mut guided_by_remaining_trace = args.guided;
    let mut actions = Vec::new();
    if let Some(guide) = args.guided_by.as_deref() {
        if guide == "remaining" {
            guided_by_remaining_trace = true;
        } else {
            actions = extract_guide_actions_from_file(Path::new(guide), machine, fork_at)?;
        }
    }

    let opts = ReplayProbeOptions {
        fork_at,
        machine: Some(machine.name.clone()),
        tape_overrides,
        state_override,
        actions,
        guided_by_remaining_trace,
        max_steps: args.max_steps,
        cas_store_path: args.cache_dir.clone().or_else(default_user_cas_dir),
        ..ReplayProbeOptions::default()
    };
    let hooks_ref = (!wasm_hooks.is_empty()).then_some(&wasm_hooks);
    let result = engine
        .replay_probe(&core, &opts, hooks_ref)
        .map_err(|e| CliError::InvalidArgument(e.to_string()))?;

    if json_output {
        return Ok((true, render_json(&result)?));
    }
    let mut out = String::new();
    let _ = writeln!(
        out,
        "fork-at {} on machine `{}`: {} step(s), end={}",
        result.fork_at,
        result.machine,
        result.steps.len(),
        result.end_kind
    );
    if let Some(reason) = &result.end_reason {
        let _ = writeln!(out, "  reason: {reason}");
    }
    if let Some(div) = result.diverged_from_trace_at {
        let _ = writeln!(out, "  diverged from trace at step {div}");
    }
    for s in &result.steps {
        let _ = writeln!(out, "  step {}: {} state={:?}", s.step, s.rule, s.state);
    }
    Ok((true, out))
}

fn run_why_not(
    args: &TraceArgs,
    rule_name: &str,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let mut engine = TraceEngine::open(&args.file)
        .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
    let step = query_step_index(args, engine.total_steps())?;
    let (core, _) = load_optional_core_for_engine(args, &engine)?.ok_or_else(|| {
        CliError::InvalidArgument(
            "`--why-not` requires `--spec <path>` (or a trace with a pinned CAS spec snapshot)"
                .to_owned(),
        )
    })?;
    let machine = resolve_machine_name(&engine, &core, args.machine.as_deref())?;
    let result = why_not_rule(&mut engine, &core, &machine.name, step, rule_name)
        .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
    if json_output {
        return Ok((true, render_json(&result)?));
    }
    let mut out = String::new();
    let verdict_str = match &result.verdict {
        WhyNotRuleVerdict::RuleNotFound => "rule not found".to_owned(),
        WhyNotRuleVerdict::StateMismatch {
            expected_state,
            actual_state,
        } => format!("state mismatch: expected {expected_state}, actual {actual_state}"),
        WhyNotRuleVerdict::TapePatternMismatch {
            tape,
            expected_pattern,
            actual_value,
        } => format!("tape `{tape}` mismatch: expected {expected_pattern}, actual {actual_value}"),
        WhyNotRuleVerdict::LetPatternMismatch {
            pattern,
            expr,
            detail,
            ..
        } => format!("let `{pattern} = {expr}` failed ({detail:?})"),
        WhyNotRuleVerdict::GuardFalse {
            conjunct_index,
            expr,
            ..
        } => format!("guard conjunct #{conjunct_index} false: {expr}"),
        WhyNotRuleVerdict::NeedsInputArgs { required_params } => {
            format!("needs input args: {}", required_params.join(", "))
        }
        WhyNotRuleVerdict::RuleEnabled => "rule enabled".to_owned(),
    };
    let _ = writeln!(
        out,
        "why-not `{}` at step {} (machine `{}`): {verdict_str}",
        result.rule_name, result.step, result.machine
    );
    Ok((true, out))
}

fn run_why_value(
    args: &TraceArgs,
    dim_path: &str,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let mut engine = TraceEngine::open(&args.file)
        .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
    let step = query_step_index(args, engine.total_steps())?;
    if let Some((core, _)) = load_optional_core_for_engine(args, &engine)? {
        let machine = resolve_machine_name(&engine, &core, args.machine.as_deref())?;
        let result = why_value(&mut engine, &core, &machine.name, step, dim_path)
            .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
        if json_output {
            return Ok((true, render_json(&result)?));
        }
        let mut out = String::new();
        let _ = writeln!(
            out,
            "why-value `{}` at step {} -> defined at step {} by `{}`",
            result.dim_path, result.queried_step, result.defining_step, result.rule
        );
        if let Some(old) = &result.old_value {
            let _ = writeln!(out, "  old: {old}");
        }
        if let Some(new) = &result.new_value {
            let _ = writeln!(out, "  new: {new}");
        }
        for dep in &result.prod_dep_values {
            let _ = writeln!(
                out,
                "  prod dep `{}` (defined @{:?}): {:?}",
                dep.dim, dep.defined_at_step, dep.value
            );
        }
        return Ok((true, out));
    }

    let watch = engine
        .watch(dim_path, step as u64, WatchDirection::Backward)
        .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
    let report = if watch.found
        && let Some(match_step) = watch.match_step
    {
        TraceOnlyWhyValueReport {
            queried_step: step,
            dim_path: dim_path.to_owned(),
            defining_step: usize::try_from(match_step).unwrap_or(0),
            rule: watch.rule.unwrap_or_default(),
            old_value: watch.before_value,
            new_value: watch.after_value,
            note: "pass --spec <path> for static ProdDeps/ExplDeps provenance",
        }
    } else {
        let step0 = engine
            .read_step(0)
            .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
        TraceOnlyWhyValueReport {
            queried_step: step,
            dim_path: dim_path.to_owned(),
            defining_step: 0,
            rule: step0.rule,
            old_value: None,
            new_value: step0.state_vars.get(dim_path).cloned(),
            note: "pass --spec <path> for static ProdDeps/ExplDeps provenance",
        }
    };
    if json_output {
        return Ok((true, render_json(&report)?));
    }
    Ok((
        true,
        format!(
            "why-value `{}` at step {} -> defined at step {} by `{}`\n",
            report.dim_path, report.queried_step, report.defining_step, report.rule
        ),
    ))
}

fn run_slice(
    args: &TraceArgs,
    dim_path: &str,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let mut engine = TraceEngine::open(&args.file)
        .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
    let step = query_step_index(args, engine.total_steps())?;
    let (core, _) = load_optional_core_for_engine(args, &engine)?.ok_or_else(|| {
        CliError::InvalidArgument(
            "`--slice` requires `--spec <path>` (or a trace with a pinned CAS spec snapshot)"
                .to_owned(),
        )
    })?;
    let machine = resolve_machine_name(&engine, &core, args.machine.as_deref())?;
    let opts = ThinSliceOptions {
        max_depth: args.max_depth,
        max_nodes: args.max_nodes,
        include_explanatory: args.include_explanatory,
    };
    let result = thin_slice(&mut engine, &core, &machine.name, step, dim_path, &opts)
        .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
    if json_output {
        return Ok((true, render_json(&result)?));
    }
    let mut out = String::new();
    let _ = writeln!(
        out,
        "slice `{}` at step {} (machine `{}`, {} node(s), {} edge(s), truncated={})",
        result.seed_dim,
        result.seed_step,
        result.machine,
        result.nodes.len(),
        result.edges.len(),
        result.truncated
    );
    for node in &result.nodes {
        let _ = writeln!(
            out,
            "  depth {} step {} `{}` via `{}`",
            node.depth, node.step, node.dim, node.rule
        );
    }
    Ok((true, out))
}

fn generic_itf_to_val(v: &Value) -> Val {
    match v {
        Value::Null => Val::Unit,
        Value::Bool(b) => Val::Bool(*b),
        Value::Number(n) => {
            if let Some(i) = n.as_i64() {
                WireVal::Z(WireBigInt::Small(i128::from(i)))
                    .into_val()
                    .unwrap_or(Val::Int(kayo_dsl::lang::core_ir::IntWidth::I64, i128::from(i)))
            } else if let Some(u) = n.as_u64() {
                WireVal::Z(WireBigInt::Small(i128::from(u)))
                    .into_val()
                    .unwrap_or(Val::Int(kayo_dsl::lang::core_ir::IntWidth::U64, i128::from(u)))
            } else {
                Val::Str(Arc::new(n.to_string()))
            }
        }
        Value::String(s) => Val::Str(Arc::new(s.clone())),
        Value::Array(items) => Val::List(items.iter().map(generic_itf_to_val).collect::<Vec<_>>().into()),
        Value::Object(map) => {
            if let Some(raw) = map.get("#bigint").and_then(Value::as_str)
                && let Ok(val) = WireVal::Z(WireBigInt::Decimal(raw.to_owned())).into_val()
            {
                return val;
            }
            if let Some(arr) = map.get("#tup").and_then(Value::as_array) {
                if arr.is_empty() {
                    return Val::Unit;
                }
                let mut iter = arr.iter().rev().map(generic_itf_to_val);
                let mut acc = iter.next().unwrap_or(Val::Unit);
                for elem in iter {
                    acc = Val::Tuple(Box::new(elem), Box::new(acc));
                }
                return acc;
            }
            if let Some(arr) = map.get("#set").and_then(Value::as_array) {
                let set: BTreeSet<Val> = arr.iter().map(generic_itf_to_val).collect();
                return Val::Set(Arc::new(set));
            }
            if let Some(arr) = map.get("#map").and_then(Value::as_array) {
                let mut m = BTreeMap::new();
                for pair in arr {
                    if let Some([k, val]) = pair.as_array().map(Vec::as_slice) {
                        m.insert(generic_itf_to_val(k), generic_itf_to_val(val));
                    }
                }
                return Val::Map(Arc::new(m));
            }
            if let (Some(tag), Some(val)) = (map.get("tag").and_then(Value::as_str), map.get("value"))
                && map.len() == 2
            {
                return match tag {
                    "None" => Val::None,
                    "Some" => Val::Some(Box::new(generic_itf_to_val(val))),
                    "Ok" => Val::Ok(Box::new(generic_itf_to_val(val))),
                    "Err" => Val::Err(Box::new(generic_itf_to_val(val))),
                    other => {
                        if let Value::Object(fields) = val {
                            let converted = fields
                                .iter()
                                .map(|(fk, fv)| (fk.clone(), generic_itf_to_val(fv)))
                                .collect();
                            Val::CtorStruct(Arc::new(CtorStructVal {
                                enum_name: "ITF".to_owned(),
                                variant: other.to_owned(),
                                fields: converted,
                            }))
                        } else if val.get("#tup").and_then(Value::as_array).is_some_and(Vec::is_empty) {
                            Val::Ctor(Arc::new(CtorVal {
                                enum_name: "ITF".to_owned(),
                                variant: other.to_owned(),
                                args: Vec::new(),
                            }))
                        } else {
                            Val::Ctor(Arc::new(CtorVal {
                                enum_name: "ITF".to_owned(),
                                variant: other.to_owned(),
                                args: vec![generic_itf_to_val(val)],
                            }))
                        }
                    }
                };
            }
            let fields = map
                .iter()
                .map(|(k, fv)| (k.clone(), generic_itf_to_val(fv)))
                .collect();
            Val::Struct(Arc::new(StructVal {
                name: "Record".to_owned(),
                fields,
            }))
        }
    }
}

struct ExtractedItfReplayMeta {
    init_state: Option<String>,
    limits: NormativeLimits,
    actions: Vec<ReplayAction>,
    hook_tape_digests: BTreeMap<String, String>,
    hook_tape_refs: Vec<ContentDigest>,
}

fn decode_itf_replay_actions_for_pin(
    raw_actions: &[Value],
    core: Option<&CoreProgram>,
    machine: Option<&CoreMachine>,
) -> Vec<ReplayAction> {
    let mut actions = Vec::with_capacity(raw_actions.len());
    for item in raw_actions {
        let Some(obj) = item.as_object() else {
            continue;
        };
        let kind = match obj.get("kind").and_then(Value::as_str) {
            Some(k) => k,
            None if obj.contains_key("rule") => "invoke",
            None => continue,
        };
        match kind {
            "resume" => match obj.get("max_steps").and_then(Value::as_u64) {
                None => actions.push(ReplayAction::Resume),
                Some(max_steps) => actions.push(ReplayAction::ResumeSteps { max_steps }),
            },
            "invoke" => {
                let Some(rule_name) = obj.get("rule").and_then(Value::as_str) else {
                    continue;
                };
                let raw_args = obj
                    .get("args")
                    .and_then(Value::as_array)
                    .map(Vec::as_slice)
                    .unwrap_or_default();
                let param_tys: Vec<&TypeExpr> = machine
                    .and_then(|m| {
                        m.rules.iter().find(|r| {
                            r.name == rule_name && (r.has_input_parens || r.input.is_some())
                        })
                    })
                    .map(|r| {
                        r.input
                            .iter()
                            .chain(&r.extra_inputs)
                            .map(|(_, ty)| ty)
                            .collect()
                    })
                    .unwrap_or_default();
                let mut decoded_args = Vec::with_capacity(raw_args.len());
                for (idx, raw) in raw_args.iter().enumerate() {
                    let val = match (core, param_tys.get(idx)) {
                        (Some(c), Some(ty)) => {
                            decode_itf_value(c, ty, raw).unwrap_or_else(|_| generic_itf_to_val(raw))
                        }
                        _ => generic_itf_to_val(raw),
                    };
                    decoded_args.push(val);
                }
                actions.push(ReplayAction::Invoke {
                    rule: rule_name.to_owned(),
                    args: decoded_args,
                });
            }
            _ => {}
        }
    }
    actions
}

fn extract_itf_replay_meta_for_pin(
    file: &Path,
    store: &CasStore,
    core: Option<&CoreProgram>,
    machine: Option<&CoreMachine>,
) -> ExtractedItfReplayMeta {
    let default = ExtractedItfReplayMeta {
        init_state: None,
        limits: NormativeLimits::DEFAULT,
        actions: Vec::new(),
        hook_tape_digests: BTreeMap::new(),
        hook_tape_refs: Vec::new(),
    };
    let Ok(meta) = std::fs::metadata(file) else {
        return default;
    };
    if meta.len() >= LARGE_ITF_THRESHOLD_BYTES {
        return default;
    }
    let Ok(text) = read_bounded_utf8(file) else {
        return default;
    };
    let Ok(itf) = serde_json::from_str::<Value>(&text) else {
        return default;
    };
    let Some(replay) = itf["#meta"]["kayo"]["replay"].as_object() else {
        return default;
    };

    let init_state = replay
        .get("init_state")
        .and_then(Value::as_str)
        .map(str::to_owned);

    let limits = replay
        .get("limits")
        .and_then(Value::as_object)
        .map_or(NormativeLimits::DEFAULT, |lim| NormativeLimits {
            machine_steps: lim
                .get("machine_steps")
                .and_then(Value::as_u64)
                .unwrap_or(NormativeLimits::DEFAULT_MACHINE_STEPS),
            call_depth: lim
                .get("call_depth")
                .and_then(Value::as_u64)
                .and_then(|v| usize::try_from(v).ok())
                .unwrap_or(NormativeLimits::DEFAULT_CALL_DEPTH),
            call_fuel: lim
                .get("call_fuel")
                .and_then(Value::as_u64)
                .unwrap_or(NormativeLimits::DEFAULT_CALL_FUEL),
        });

    let actions = replay
        .get("actions")
        .and_then(Value::as_array)
        .map_or_else(Vec::new, |raw| {
            decode_itf_replay_actions_for_pin(raw, core, machine)
        });

    let mut hook_tape_digests = BTreeMap::new();
    let mut hook_tape_refs = Vec::new();
    if let Some(cassettes_obj) = replay.get("hooks_cassette").and_then(Value::as_object) {
        for (hook, val) in cassettes_obj {
            if let Some(hex_str) = val.as_str()
                && let Some(bytes) = decode_hex_bytes_opt(hex_str)
                && let Ok(cassette) = HookCassette::decode(&bytes)
            {
                let encoded = cassette.encode();
                if let Ok(digest) = store.put_blob_durable_with_refs(
                    ArtifactKind::HookTape,
                    CAS_BLOB_SCHEMA_VERSION,
                    &[],
                    &encoded,
                ) {
                    hook_tape_digests.insert(hook.clone(), digest.to_string());
                    hook_tape_refs.push(digest);
                }
            }
        }
    }

    ExtractedItfReplayMeta {
        init_state,
        limits,
        actions,
        hook_tape_digests,
        hook_tape_refs,
    }
}

fn decode_hex_bytes_opt(hex: &str) -> Option<Vec<u8>> {
    let (pairs, rem) = hex.as_bytes().as_chunks::<2>();
    if !rem.is_empty() {
        return None;
    }
    let mut out = Vec::with_capacity(pairs.len());
    for pair in pairs {
        let s = std::str::from_utf8(pair).ok()?;
        out.push(u8::from_str_radix(s, 16).ok()?);
    }
    Some(out)
}

#[expect(
    clippy::too_many_lines,
    reason = "linearly converts normalized TraceEngine steps and metadata into a KayotrcWriteInput archive"
)]
fn convert_engine_to_ktrc_bytes(
    engine: &mut TraceEngine,
    core: Option<&CoreProgram>,
    machine: Option<&CoreMachine>,
    spec_snapshot_digest: Option<String>,
    replay_meta: ExtractedItfReplayMeta,
) -> Result<Vec<u8>, CliError> {
    let machine_name = machine
        .map(|m| m.name.clone())
        .or_else(|| engine.recorded_machine())
        .unwrap_or_else(|| "Unknown".to_owned());
    let spec_digest = match (core, machine) {
        (Some(c), Some(m)) => machine_exec_digest(c, &m.name).unwrap_or_else(|_| c.semantic_digest.clone()),
        (Some(c), None) => c.semantic_digest.clone(),
        _ => String::new(),
    };
    let tape_types: BTreeMap<&str, &TypeExpr> = machine
        .map(|m| m.tapes.iter().map(|t| (t.name.as_str(), &t.ty)).collect())
        .unwrap_or_default();

    let total = engine.total_steps();
    let mut steps = Vec::with_capacity(usize::try_from(total).unwrap_or(0));
    let mut step_incarnations = Vec::with_capacity(usize::try_from(total).unwrap_or(0));
    let mut init_tapes = BTreeMap::new();

    for idx in 0..total {
        let norm = engine
            .read_step(idx)
            .map_err(|e| CliError::InvalidArgument(e.to_string()))?;
        let mut tapes = BTreeMap::new();
        let mut state_val = Val::Unit;
        for (k, v) in &norm.state_vars {
            if k == STATE_VAR {
                state_val = match (core, machine) {
                    (Some(c), Some(m)) if !m.states.is_empty() => {
                        decode_itf_variant(c, &m.name, &m.states, (&[], &[]), v)
                            .unwrap_or_else(|_| generic_itf_to_val(v))
                    }
                    _ => generic_itf_to_val(v),
                };
            } else {
                let decoded = match (core, tape_types.get(k.as_str())) {
                    (Some(c), Some(ty)) => {
                        decode_itf_value(c, ty, v).unwrap_or_else(|_| generic_itf_to_val(v))
                    }
                    _ => generic_itf_to_val(v),
                };
                tapes.insert(k.clone(), decoded);
            }
        }
        if idx == 0 {
            init_tapes.clone_from(&tapes);
        }
        let inputs: Vec<Val> = norm.inputs.iter().map(generic_itf_to_val).collect();
        let events: Vec<Val> = norm.events.iter().map(generic_itf_to_val).collect();
        let event_val = events.first().cloned().map_or(Val::None, |e| Val::Some(Box::new(e)));
        let state_after = Val::Step(Arc::new(StepVal {
            machine: machine_name.clone(),
            tapes,
            state: state_val,
            event: event_val,
        }));
        steps.push(StepTraceEntry {
            step_index: usize::try_from(idx).unwrap_or(0),
            rule_name: norm.rule,
            inputs,
            emitted_events: events,
            state_after,
        });
        step_incarnations.push(norm.incarnation);
    }

    let incarnations: Vec<KayotrcIncarnation> = engine
        .incarnations()
        .iter()
        .map(|inc| KayotrcIncarnation {
            incarnation: inc.incarnation,
            start_step: inc.start_step,
            end_step: inc.end_step,
            crash_faults: Vec::new(),
        })
        .collect();

    let end = match engine.end_summary().get("kind").and_then(Value::as_str) {
        Some("refused") => TraceEnd::Refused(
            engine
                .end_summary()
                .get("reason")
                .and_then(Value::as_str)
                .unwrap_or("refused")
                .to_owned(),
        ),
        Some("timeout") => TraceEnd::Timeout,
        Some("incomplete") => TraceEnd::Incomplete(
            engine
                .end_summary()
                .get("reason")
                .and_then(Value::as_str)
                .unwrap_or("incomplete")
                .to_owned(),
        ),
        Some("soundness-fault") => TraceEnd::SoundnessFault(
            engine
                .end_summary()
                .get("reason")
                .and_then(Value::as_str)
                .unwrap_or("soundness-fault")
                .to_owned(),
        ),
        _ => TraceEnd::Ok,
    };

    let schema = if replay_meta
        .actions
        .iter()
        .any(|a| matches!(a, ReplayAction::ResumeSteps { .. }))
    {
        REPLAY_SCHEMA_V2.to_owned()
    } else {
        REPLAY_SCHEMA_V1.to_owned()
    };

    let input = KayotrcWriteInput {
        machine: machine_name,
        spec_digest,
        schema,
        source_digest: None,
        def_digests: BTreeMap::new(),
        spec_snapshot_digest,
        hook_tape_digests: replay_meta.hook_tape_digests,
        inline_hook_cassettes: BTreeMap::new(),
        init_tapes,
        init_state: replay_meta.init_state,
        limits: replay_meta.limits,
        actions: replay_meta.actions,
        steps,
        step_incarnations,
        incarnations,
        end,
        checkpoints: Vec::new(),
        extensions: None,
    };
    write_kayotrc_bytes(&input).map_err(|e| CliError::InvalidArgument(e.to_string()))
}

fn run_pin(
    args: &TraceArgs,
    root_name: &str,
    json_output: bool,
) -> Result<(bool, String), CliError> {
    let cas_dir = resolve_cas_dir(args.cache_dir.as_deref())?;
    let store = CasStore::open(&cas_dir)?;
    let mut engine = Box::new(
        TraceEngine::open(&args.file).map_err(|e| CliError::InvalidArgument(e.to_string()))?,
    );

    let mut ref_set: BTreeSet<ContentDigest> = BTreeSet::new();
    let mut spec_snapshot_digest: Option<String> = None;
    let loaded_spec = if let Some(spec_path) = args.spec.as_deref() {
        let (core, _) = load_spec_with_hooks(spec_path)?;
        let machine_name = resolve_machine_name(&engine, &core, args.machine.as_deref())?
            .name
            .clone();
        let snap = ReplaySpecSnapshot::from_path(spec_path, &core, &machine_name)?;
        let digest = snap
            .store_in_cas(&store)
            .map_err(|e| CliError::InvalidArgument(format!("CAS snapshot store failed: {e}")))?;
        ref_set.insert(digest);
        spec_snapshot_digest = Some(digest.to_string());
        Some((Box::new(core), machine_name))
    } else {
        if let Some(existing_snap) = engine.spec_snapshot_digest()
            && let Ok(digest) = kayo_cas_core::store::parse_digest_hex(&existing_snap)
            && store.get_blob(&digest)?.is_some()
        {
            ref_set.insert(digest);
            spec_snapshot_digest = Some(existing_snap);
        }
        None
    };

    let already_ktrc = is_ktrc_file(&args.file)?;
    let ktrc_bytes = if already_ktrc {
        let reader = Box::new(
            KayotrcReader::open(&args.file)
                .map_err(|e| CliError::InvalidArgument(e.to_string()))?,
        );
        for (hook, hex) in &reader.header().hook_tape_digests {
            let digest = kayo_cas_core::store::parse_digest_hex(hex).map_err(|e| {
                CliError::InvalidArgument(format!(
                    "invalid HookTape digest `{hex}` for hook `{hook}` in ktrc header: {e}"
                ))
            })?;
            ref_set.insert(digest);
        }
        std::fs::read(&args.file)?
    } else {
        let core_ref = loaded_spec.as_ref().map(|(c, _)| c.as_ref());
        let machine_ref = loaded_spec
            .as_ref()
            .and_then(|(c, mname)| c.machines.iter().find(|m| m.name == *mname));
        let replay_meta =
            extract_itf_replay_meta_for_pin(&args.file, &store, core_ref, machine_ref);
        ref_set.extend(replay_meta.hook_tape_refs.iter().copied());
        convert_engine_to_ktrc_bytes(
            &mut engine,
            core_ref,
            machine_ref,
            spec_snapshot_digest.clone(),
            replay_meta,
        )?
    };

    let refs: Vec<ContentDigest> = ref_set.into_iter().collect();
    let (trace_digest, pinned_blobs) = pin_trace_in_cas(&store, root_name, &ktrc_bytes, &refs)
        .map_err(|e| CliError::InvalidArgument(e.to_string()))?;

    let report = TracePinReport {
        file: args.file.display().to_string(),
        root_name: root_name.to_owned(),
        cache_dir: cas_dir,
        trace_digest: trace_digest.to_string(),
        spec_snapshot_digest,
        pinned_blobs,
        ktrc_bytes: ktrc_bytes.len(),
        converted_from_itf: !already_ktrc,
    };
    if json_output {
        return Ok((true, render_json(&report)?));
    }
    let mut out = String::new();
    let _ = writeln!(
        out,
        "pinned trace `{}` under root `{}` -> {} ({} blob(s), {} bytes)",
        report.file, report.root_name, report.trace_digest, report.pinned_blobs, report.ktrc_bytes
    );
    if let Some(snap) = &report.spec_snapshot_digest {
        let _ = writeln!(out, "spec_snapshot_digest: {snap}");
    }
    Ok((true, out))
}

/// Runs `kayo trace` and returns `(clean_exit, rendered_output)`.
///
/// # Errors
///
/// Returns [`CliError`] on I/O, JSON parsing, specification loading, or invalid argument failure.
pub fn run(args: &TraceArgs, json_output: bool) -> Result<(bool, String), CliError> {
    if let Some(root_name) = args.pin.as_deref() {
        return run_pin(args, root_name, json_output);
    }
    if let Some(mode) = args.summary {
        return run_summary(args, mode, json_output);
    }
    if let Some(pred) = args.bisect.as_deref() {
        return run_bisect(args, pred, json_output);
    }
    if let Some(dim_path) = args.watch.as_deref() {
        return run_watch(args, dim_path, json_output);
    }
    if let Some(fork_at) = args.fork_at {
        return run_fork(args, fork_at, json_output);
    }
    if let Some(rule_name) = args.why_not.as_deref() {
        return run_why_not(args, rule_name, json_output);
    }
    if let Some(dim_path) = args.why_value.as_deref() {
        return run_why_value(args, dim_path, json_output);
    }
    if let Some(dim_path) = args.slice.as_deref() {
        return run_slice(args, dim_path, json_output);
    }
    if let Some(step) = args.step {
        return run_step_inspect(args, step, json_output);
    }
    if args.replay {
        return run_replay(args, json_output);
    }
    run_inspect(args, json_output)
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
    use kayo_lang_verify::lang::kayotrc::{
        KayotrcWriteInput, load_trace_from_cas, write_kayotrc_file,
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

    const GUARDED_SPEC: &str = "
        machine Bank {
            tapes { bal: U8, locked: Bool, }
            states { Open, Closed, }
            rule deposit(k: U8): Open -> Open { bal: b => b + k, }
            rule withdraw(k: U8): Open -> Open { bal: b => b - k, locked: l, } where { requires !l; requires b >= k; }
            rule lock(): Open -> Open { locked: _ => true, }
            rule close(): Open -> Closed { bal: b, } where { requires b == 0; }
        }
    ";

    fn write_fixture_dir(spec: &str) -> (tempfile::TempDir, PathBuf, PathBuf, PathBuf) {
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

        let ktrc_path = dir.path().join("counter.ktrc");
        let write_input = KayotrcWriteInput::from_recorder_and_meta(&trace, &meta);
        write_kayotrc_file(&ktrc_path, &write_input).expect("write ktrc");

        (dir, spec_dir, itf_path, ktrc_path)
    }

    fn parse_and_run(cli_argv: &[&str]) -> (bool, String) {
        let mut full = Vec::with_capacity(cli_argv.len() + 1);
        if let Some((first, rest)) = cli_argv.split_first() {
            full.push(*first);
            if rest.first() == Some(&"trace") {
                full.push("inspect");
            }
            full.extend_from_slice(rest);
        }
        let cli = Cli::try_parse_from(&full).expect("parse cli");
        let Command::Inspect(inspect_args) = cli.command else {
            panic!("expected Command::Inspect");
        };
        let Some(crate::inspect_cmd::InspectSubcommand::Trace(args)) = inspect_args.subcommand
        else {
            panic!("expected InspectSubcommand::Trace");
        };
        run(&args, cli.json).expect("run trace")
    }

    #[test]
    fn trace_cli_inspect_at_step_json_and_text() {
        let (_dir, _spec_dir, itf_path, ktrc_path) = write_fixture_dir(SPEC);
        let cli = Cli::try_parse_from([
            "kayo",
            "inspect",
            "trace",
            itf_path.to_str().expect("path"),
            "--at",
            "1",
            "--json",
        ])
        .expect("parse cli");
        assert!(cli.json);
        let Command::Inspect(inspect_args) = cli.command else {
            panic!("expected Command::Inspect");
        };
        let Some(crate::inspect_cmd::InspectSubcommand::Trace(args)) = inspect_args.subcommand
        else {
            panic!("expected InspectSubcommand::Trace");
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

        // Same inspect on .ktrc file!
        let (ok_k, rendered_k) = parse_and_run(&[
            "kayo",
            "trace",
            ktrc_path.to_str().expect("ktrc"),
            "--at",
            "1",
            "--json",
        ]);
        assert!(ok_k);
        let vk: Value = serde_json::from_str(&rendered_k).expect("ktrc json");
        assert_eq!(vk["total_steps"], 3);
        assert_eq!(vk["step"]["rule"], "add");
        assert_eq!(vk["step"]["variables"]["x"], json!({ "#bigint": "3" }));
    }

    #[test]
    fn trace_cli_replay_against_spec_dir_and_detects_staleness() {
        let (_dir, spec_dir, itf_path, ktrc_path) = write_fixture_dir(SPEC);
        let cli = Cli::try_parse_from([
            "kayo",
            "inspect",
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
        let Command::Inspect(inspect_args) = cli.command else {
            panic!("expected Command::Inspect");
        };
        let Some(crate::inspect_cmd::InspectSubcommand::Trace(args)) = inspect_args.subcommand
        else {
            panic!("expected InspectSubcommand::Trace");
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

        // Also replay .ktrc cleanly.
        let (ok_ktrc, rendered_ktrc) = parse_and_run(&[
            "kayo",
            "trace",
            ktrc_path.to_str().expect("ktrc"),
            "--replay",
            "--spec",
            spec_dir.to_str().expect("spec"),
            "--at",
            "2",
            "--json",
        ]);
        assert!(ok_ktrc, "{rendered_ktrc}");
        let vk: Value = serde_json::from_str(&rendered_ktrc).expect("ktrc replay json");
        assert_eq!(vk["verified"], true);
        assert_eq!(vk["step"]["rule"], "finish");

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

    #[test]
    fn trace_cli_summary_bisect_watch_and_step_diff_on_itf_and_ktrc() {
        let (_dir, _spec_dir, itf_path, ktrc_path) = write_fixture_dir(SPEC);
        for trace_path in [&itf_path, &ktrc_path] {
            let p = trace_path.to_str().expect("path");

            // --summary overview + window
            let (ok, sum_json) = parse_and_run(&["kayo", "trace", p, "--summary", "--json"]);
            assert!(ok);
            let sv: Value = serde_json::from_str(&sum_json).expect("summary json");
            assert_eq!(sv["total_steps"], 3);
            assert_eq!(sv["rule_histogram"]["add"], 1);
            assert_eq!(sv["rule_histogram"]["finish"], 1);

            let (ok_w, win_json) = parse_and_run(&[
                "kayo",
                "trace",
                p,
                "--summary",
                "window",
                "--window-start",
                "0",
                "--window-end",
                "1",
                "--json",
            ]);
            assert!(ok_w);
            let wv: Value = serde_json::from_str(&win_json).expect("window json");
            assert_eq!(wv["window_steps"].as_array().map(Vec::len), Some(2));

            // --bisect
            let (bisect_ok, bisect_json) = parse_and_run(&[
                "kayo",
                "trace",
                p,
                "--bisect",
                r#"{"op":"ge","path":"x","value":3}"#,
                "--bisect-mode",
                "monotone",
                "--json",
            ]);
            assert!(bisect_ok);
            let bv: Value = serde_json::from_str(&bisect_json).expect("bisect json");
            assert_eq!(bv["found"], true);
            assert_eq!(bv["match_step"], 1);

            // --watch backward & forward
            let (back_ok, back_json) = parse_and_run(&[
                "kayo",
                "trace",
                p,
                "--watch",
                "x",
                "--at",
                "2",
                "--direction",
                "backward",
                "--json",
            ]);
            assert!(back_ok);
            let back_val: Value = serde_json::from_str(&back_json).expect("watch backward json");
            assert_eq!(back_val["found"], true);
            assert_eq!(back_val["match_step"], 1);
            assert_eq!(back_val["rule"], "add");

            let (fwd_ok, fwd_json) = parse_and_run(&[
                "kayo",
                "trace",
                p,
                "--watch",
                "kayo::state",
                "--at",
                "0",
                "--direction",
                "forward",
                "--json",
            ]);
            assert!(fwd_ok);
            let fwd_val: Value = serde_json::from_str(&fwd_json).expect("watch forward json");
            assert_eq!(fwd_val["found"], true);
            assert_eq!(fwd_val["match_step"], 1);

            // --step --diff-only --unchanged-keys
            let (ok_s, st_json) = parse_and_run(&[
                "kayo",
                "trace",
                p,
                "--step",
                "2",
                "--diff-only",
                "--unchanged-keys",
                "--json",
            ]);
            assert!(ok_s);
            let stv: Value = serde_json::from_str(&st_json).expect("step diff json");
            assert_eq!(stv["rule"], "finish");
            assert!(stv["diff"]["changed"].get("kayo::state").is_some());
            assert_eq!(stv["unchanged_keys"], json!(["x"]));
        }
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "end-to-end CLI test covering fork/override, why-not, why-value, slice, and CAS pin"
    )]
    fn trace_cli_fork_override_why_not_why_value_slice_and_pin() {
        let dir = tempfile::tempdir().expect("tempdir");
        let spec_path = dir.path().join("bank.kayo");
        std::fs::write(&spec_path, GUARDED_SPEC).expect("write bank.kayo");
        let core = elaborate_spec(GUARDED_SPEC).expect("elaborate bank");
        let init_tapes = BTreeMap::from([
            ("bal".to_owned(), Val::Int(IntWidth::U8, 10)),
            ("locked".to_owned(), Val::Bool(false)),
        ]);
        let actions = vec![
            ReplayAction::invoke("deposit", vec![Val::Int(IntWidth::U8, 5)]),
            ReplayAction::invoke("lock", vec![]),
        ];
        let trace_actions: Vec<TraceAction<'_>> =
            actions.iter().map(ReplayAction::to_trace_action).collect();
        let trace = MachineTraceRecorder::record(
            &core,
            "Bank",
            init_tapes.clone(),
            &trace_actions,
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        );
        let meta = ReplayItfMeta::from_run(
            &core,
            "Bank",
            init_tapes,
            None,
            NormativeLimits::DEFAULT,
            actions,
            BTreeMap::new(),
        )
        .expect("meta");
        let itf_path = dir.path().join("bank.itf.json");
        std::fs::write(
            &itf_path,
            export_replay_itf_string(&trace, &meta).expect("itf string"),
        )
        .expect("write itf");

        let itf_s = itf_path.to_str().expect("itf");
        let spec_s = spec_path.to_str().expect("spec");

        // --fork-at with --override + --guided
        let (ok_f, fork_json) = parse_and_run(&[
            "kayo",
            "trace",
            itf_s,
            "--fork-at",
            "0",
            "--spec",
            spec_s,
            "--override",
            r##"bal={"#bigint":"50"}"##,
            "--guided",
            "--json",
        ]);
        assert!(ok_f, "{fork_json}");
        let fv: Value = serde_json::from_str(&fork_json).expect("fork json");
        assert_eq!(fv["machine"], "Bank");
        assert_eq!(fv["end_kind"], "ok");
        assert_eq!(fv["steps"][1]["state"]["bal"], json!({ "#bigint": "55" }));

        // --why-not close at step 2 (bal == 15 != 0 -> guard_false)
        let (not_ok, not_json) = parse_and_run(&[
            "kayo",
            "trace",
            itf_s,
            "--why-not",
            "close",
            "--at",
            "2",
            "--spec",
            spec_s,
            "--json",
        ]);
        assert!(not_ok, "{not_json}");
        let not_val: Value = serde_json::from_str(&not_json).expect("why-not json");
        assert_eq!(not_val["verdict"]["kind"], "guard_false");

        // --why-value bal at step 2 -> defined at step 1 by deposit
        let (val_ok, val_json) = parse_and_run(&[
            "kayo",
            "trace",
            itf_s,
            "--why-value",
            "bal",
            "--at",
            "2",
            "--spec",
            spec_s,
            "--json",
        ]);
        assert!(val_ok, "{val_json}");
        let val_out: Value = serde_json::from_str(&val_json).expect("why-value json");
        assert_eq!(val_out["defining_step"], 1);
        assert_eq!(val_out["rule"], "deposit");

        // --slice bal at step 2
        let (ok_sl, sl_json) = parse_and_run(&[
            "kayo",
            "trace",
            itf_s,
            "--slice",
            "bal",
            "--at",
            "2",
            "--spec",
            spec_s,
            "--include-explanatory",
            "--json",
        ]);
        assert!(ok_sl, "{sl_json}");
        let slv: Value = serde_json::from_str(&sl_json).expect("slice json");
        assert_eq!(slv["machine"], "Bank");
        assert!(
            slv["nodes"]
                .as_array()
                .is_some_and(|nodes| nodes.iter().any(|n| n["step"] == 1 && n["rule"] == "deposit")),
            "{slv}"
        );

        // --pin (converts .itf.json -> .ktrc + pins CAS snapshot + trace graph!)
        let cas_dir = dir.path().join("cas");
        let cas_s = cas_dir.to_str().expect("cas");
        let (ok_p, pin_json) = parse_and_run(&[
            "kayo",
            "trace",
            itf_s,
            "--pin",
            "bank-pin-1",
            "--spec",
            spec_s,
            "--cache-dir",
            cas_s,
            "--json",
        ]);
        assert!(ok_p, "{pin_json}");
        let pv: Value = serde_json::from_str(&pin_json).expect("pin json");
        assert_eq!(pv["root_name"], "bank-pin-1");
        assert_eq!(pv["converted_from_itf"], true);
        assert_eq!(pv["pinned_blobs"], 2);
        let trace_hex = pv["trace_digest"].as_str().expect("trace_digest");
        let store = CasStore::open(&cas_dir).expect("open cas");
        let digest = kayo_cas_core::store::parse_digest_hex(trace_hex).expect("parse digest");
        let ktrc_bytes = load_trace_from_cas(&store, &digest)
            .expect("load from cas")
            .expect("trace blob exists");
        let reloaded = TraceEngine::from_ktrc_bytes(ktrc_bytes.clone()).expect("valid pinned ktrc");
        assert_eq!(reloaded.total_steps(), 3);

        // [M1] Verify pinned .ktrc converted from .itf.json preserved ReplayActions & replays cleanly!
        let extracted_ktrc = dir.path().join("extracted_bank.ktrc");
        std::fs::write(&extracted_ktrc, &ktrc_bytes).expect("write extracted ktrc");
        let (rep_ok, rep_json) = parse_and_run(&[
            "kayo",
            "trace",
            extracted_ktrc.to_str().expect("extracted"),
            "--replay",
            "--spec",
            spec_s,
            "--json",
        ]);
        assert!(rep_ok, "pinned .itf.json -> .ktrc must remain replayable: {rep_json}");
        let rep_val: Value = serde_json::from_str(&rep_json).expect("replay json");
        assert_eq!(rep_val["verified"], true);
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "regression tests for H4 (ktrc replay tampering/empty-actions), H5 (fork-at u64::MAX), and M1 (hook_tape_digests GC pinning)"
    )]
    fn trace_cli_hardening_ktrc_replay_verification_fork_overflow_and_pin_hook_refs() {
        let (dir, spec_dir, itf_path, _ktrc_path) = write_fixture_dir(SPEC);
        let core = elaborate_spec(SPEC).expect("elaborate");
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

        // [H4a] Tampered .ktrc state must fail --replay with state-divergence (even with --at 0!).
        let mut tampered_input = KayotrcWriteInput::from_recorder_and_meta(&trace, &meta);
        if let Val::Step(sv) = &mut tampered_input.steps[1].state_after {
            let mut mutated = (**sv).clone();
            mutated
                .tapes
                .insert("x".to_owned(), Val::Int(IntWidth::U8, 99));
            tampered_input.steps[1].state_after = Val::Step(Arc::new(mutated));
        }
        let tampered_path = dir.path().join("tampered.ktrc");
        write_kayotrc_file(&tampered_path, &tampered_input).expect("write tampered ktrc");
        let (ok_tampered, tampered_json) = parse_and_run(&[
            "kayo",
            "trace",
            tampered_path.to_str().expect("tampered"),
            "--replay",
            "--spec",
            spec_dir.to_str().expect("spec"),
            "--at",
            "0",
            "--json",
        ]);
        assert!(!ok_tampered, "tampered ktrc must fail replay: {tampered_json}");
        let tv: Value = serde_json::from_str(&tampered_json).expect("tampered json");
        assert_eq!(tv["verified"], false);
        assert_eq!(tv["error_kind"], "state-divergence");

        // [H4b] Empty-actions .ktrc with total_steps > 1 must fail --replay with empty-actions.
        let mut empty_actions_input = KayotrcWriteInput::from_recorder_and_meta(&trace, &meta);
        empty_actions_input.actions.clear();
        let empty_act_path = dir.path().join("empty_actions.ktrc");
        write_kayotrc_file(&empty_act_path, &empty_actions_input).expect("write empty actions");
        let (ok_empty, empty_json) = parse_and_run(&[
            "kayo",
            "trace",
            empty_act_path.to_str().expect("empty"),
            "--replay",
            "--spec",
            spec_dir.to_str().expect("spec"),
            "--json",
        ]);
        assert!(!ok_empty, "empty-actions ktrc must fail replay: {empty_json}");
        let ev: Value = serde_json::from_str(&empty_json).expect("empty json");
        assert_eq!(ev["verified"], false);
        assert_eq!(ev["error_kind"], "empty-actions");

        // [H5] --fork-at u64::MAX --guided-by must return InvalidArgument without overflow panic.
        let max_u64 = u64::MAX.to_string();
        let cli_overflow = Cli::try_parse_from([
            "kayo",
            "inspect",
            "trace",
            itf_path.to_str().expect("itf"),
            "--fork-at",
            &max_u64,
            "--spec",
            spec_dir.to_str().expect("spec"),
            "--guided-by",
            itf_path.to_str().expect("guide"),
            "--json",
        ])
        .expect("parse overflow cli");
        let Command::Inspect(overflow_inspect) = cli_overflow.command else {
            panic!("expected Command::Inspect");
        };
        let Some(crate::inspect_cmd::InspectSubcommand::Trace(overflow_args)) =
            overflow_inspect.subcommand
        else {
            panic!("expected InspectSubcommand::Trace");
        };
        let overflow_err = run(&overflow_args, true).expect_err("must reject u64::MAX fork_at");
        assert!(
            matches!(overflow_err, CliError::InvalidArgument(_)),
            "{overflow_err:?}"
        );

        // [M1] Pinning a .ktrc with hook_tape_digests pins those HookTape blobs so GC keeps them!
        let cas_dir = dir.path().join("cas_hooks");
        let store = CasStore::open(&cas_dir).expect("open cas");
        let hook_cassette = HookCassette { calls: Vec::new() };
        let hook_bytes = hook_cassette.encode();
        let hook_digest = store
            .put_blob_durable_with_refs(
                ArtifactKind::HookTape,
                CAS_BLOB_SCHEMA_VERSION,
                &[],
                &hook_bytes,
            )
            .expect("store hook tape");
        let mut with_hook = KayotrcWriteInput::from_recorder_and_meta(&trace, &meta);
        with_hook
            .hook_tape_digests
            .insert("Sensor".to_owned(), hook_digest.to_string());
        let hook_ktrc = dir.path().join("with_hook.ktrc");
        write_kayotrc_file(&hook_ktrc, &with_hook).expect("write hook ktrc");

        let (ok_pin, pin_json) = parse_and_run(&[
            "kayo",
            "trace",
            hook_ktrc.to_str().expect("hook ktrc"),
            "--pin",
            "hook-trace-root",
            "--cache-dir",
            cas_dir.to_str().expect("cas"),
            "--json",
        ]);
        assert!(ok_pin, "{pin_json}");
        let pv: Value = serde_json::from_str(&pin_json).expect("pin json");
        assert_eq!(pv["pinned_blobs"], 2, "must pin both trace + HookTape: {pv}");

        let gc = store.gc(&[]).expect("gc keeps trace + HookTape");
        assert_eq!(gc.kept_entries, 2);
        assert_eq!(gc.swept_entries, 0);
        assert!(
            store.get_blob(&hook_digest).expect("get hook").is_some(),
            "HookTape blob must survive GC via pinned trace ref"
        );
    }
}
