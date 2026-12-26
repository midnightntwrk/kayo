#![forbid(unsafe_code)]
//! Type-directed ADR-015 ITF value decoding, executable-only machine replay digests, and
//! deterministic `#meta.kayo.replay` export & replay.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use kayo_cas_core::v2::EdgeSet;
use kayo_hooks::tape::{HookCassette, TapeMismatch};
use kayo_hooks::{SharedHookTape, WasmHookRuntime};
use serde_json::{Map, Value, json};
use thiserror::Error;

use super::builtin::BuiltinOp;
use super::core_eval::{
    MachineTraceRecorder, NormativeLimits, TraceAction, check_runtime_state_set,
};
use super::core_hash::CANON_CORE_VERSION;
use super::core_ir::{
    CoreMachine, CoreProgram, DeclKey, DeclNamespace, FloatWidth, IntWidth, RuleDecl, TypeExpr,
    VariantDecl, VariantKind,
};
use super::hash::{CanonEncode as _, CanonSink};
use super::itf_export::{export_trace_to_itf_json, itf_value, itf_values, lowercase_hex};
use super::project::{HookReplayError, WasmHooks, check_hook_replay};
use super::resolve::member_type;
use super::span::{LangError, Span};
use super::stdlib_pure::eval_float_qual;
use super::u256::KayoU256;
use super::val::{EvalFlow, Val};

/// Schema identifier embedded in `#meta.kayo.replay.schema` for unbounded-resume replays.
pub const REPLAY_SCHEMA_V1: &str = "kayo-replay/1";

/// Schema identifier embedded in `#meta.kayo.replay.schema` when any `resume` action carries
/// an explicit `max_steps` bound.
pub const REPLAY_SCHEMA_V2: &str = "kayo-replay/2";

const DOMAIN_MACHINE_EXEC_DIGEST: &[u8] = b"kayo-dsl:v1:machine-exec-digest\0";

/// One owned action replayed against a machine trace.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReplayAction {
    /// Fires the input rule `rule` with typed `args`.
    Invoke {
        /// Input rule name.
        rule: String,
        /// Typed arguments passed to the rule.
        args: Vec<Val>,
    },
    /// Runs automatic rules to quiescence (`TraceAction::Resume { handle_arms: &[] }`).
    Resume,
    /// Runs at most `max_steps` automatic rules (`TraceAction::ResumeSteps`).
    ResumeSteps {
        /// Maximum number of automatic steps to take in this resume segment.
        max_steps: u64,
    },
}

impl ReplayAction {
    /// Constructs an input-rule invocation action.
    #[must_use]
    pub fn invoke(rule: impl Into<String>, args: Vec<Val>) -> Self {
        Self::Invoke {
            rule: rule.into(),
            args,
        }
    }

    /// Borrows this action as a [`TraceAction`] for [`MachineTraceRecorder::record`].
    #[must_use]
    pub fn to_trace_action(&self) -> TraceAction<'_> {
        match self {
            Self::Invoke { rule, args } => TraceAction::Invoke {
                rule: rule.as_str(),
                args: args.clone(),
            },
            Self::Resume => TraceAction::Resume { handle_arms: &[] },
            Self::ResumeSteps { max_steps } => TraceAction::ResumeSteps {
                handle_arms: &[],
                max_steps: *max_steps,
            },
        }
    }
}

/// Replay metadata embedded under `#meta.kayo.replay` in an ADR-015 ITF trace.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplayItfMeta {
    /// Machine name (instance name or unique generic machine source name).
    pub machine: String,
    /// Executable-only BLAKE3 hex digest from [`machine_exec_digest`].
    pub machine_digest: String,
    /// Initial tape values passed to [`MachineTraceRecorder::record`].
    pub init_tapes: BTreeMap<String, Val>,
    /// Optional initial typestate variant name (`None` for stateless machines or default start).
    pub init_state: Option<String>,
    /// Normative execution limits governing the recorded run.
    pub limits: NormativeLimits,
    /// Ordered sequence of actions replayed against the machine.
    pub actions: Vec<ReplayAction>,
    /// Optional recorded Wasm hook cassettes keyed by hook name.
    pub hooks_cassette: BTreeMap<String, HookCassette>,
}

impl ReplayItfMeta {
    /// Constructs [`ReplayItfMeta`] for a run of `machine`, computing [`machine_exec_digest`] and
    /// defaulting `init_state` to the machine's first typestate when `init_state` is `None`.
    ///
    /// # Errors
    ///
    /// Returns [`LangError`] if `machine` is not declared in `core`.
    pub fn from_run(
        core: &CoreProgram,
        machine: &str,
        init_tapes: BTreeMap<String, Val>,
        init_state: Option<String>,
        limits: NormativeLimits,
        actions: Vec<ReplayAction>,
        hooks_cassette: BTreeMap<String, HookCassette>,
    ) -> Result<Self, LangError> {
        let m = resolve_machine(core, machine)?;
        let machine_digest = machine_exec_digest(core, &m.name)?;
        let init_state = init_state.or_else(|| m.states.first().map(|v| v.name.clone()));
        Ok(Self {
            machine: m.name.clone(),
            machine_digest,
            init_tapes,
            init_state,
            limits,
            actions,
            hooks_cassette,
        })
    }

    /// Extracts every recorded [`HookCassette`] from `hooks` (for hooks recorded under
    /// [`kayo_hooks::TapeMode::FullCassette`]).
    #[must_use]
    pub fn extract_hook_cassettes(hooks: &WasmHooks) -> BTreeMap<String, HookCassette> {
        let mut out = BTreeMap::new();
        for (name, runtime) in hooks {
            if let Some(cassette) = runtime
                .hook_tape()
                .and_then(SharedHookTape::cassette)
            {
                out.insert(name.clone(), cassette);
            }
        }
        out
    }
}

/// Failure while validating or replaying `#meta.kayo.replay` from an ITF trace.
#[derive(Debug, Error)]
pub enum ReplayError {
    /// The JSON document is not a valid ADR-015 ITF trace with `#meta.kayo.replay`.
    #[error("malformed replay ITF: {0}")]
    Malformed(String),
    /// `#meta.kayo.replay.schema` is not [`REPLAY_SCHEMA_V1`] or [`REPLAY_SCHEMA_V2`].
    #[error(
        "unsupported replay schema `{found}` (expected `{REPLAY_SCHEMA_V1}` or `{REPLAY_SCHEMA_V2}`)"
    )]
    UnsupportedSchema {
        /// Schema string found in the trace.
        found: String,
    },
    /// The recorded machine does not exist in the target specification.
    #[error("unknown machine `{machine}`")]
    UnknownMachine {
        /// Machine name recorded in `#meta.kayo.replay`.
        machine: String,
    },
    /// Executable-only machine digest differs from the current specification.
    #[error(
        "stale replay digest for machine `{machine}`: recorded `{recorded}`, current `{current}`"
    )]
    StaleDigest {
        /// Machine name.
        machine: String,
        /// Digest recorded in `#meta.kayo.replay.machine_digest`.
        recorded: String,
        /// Executable-only digest computed for the current specification.
        current: String,
    },
    /// Recorded `init_state` is invalid for the target machine.
    #[error("invalid init_state `{state}` for machine `{machine}`: {detail}")]
    InvalidInitState {
        /// Machine name.
        machine: String,
        /// State variant name recorded in `#meta.kayo.replay.init_state`.
        state: String,
        /// Explanation of why `state` cannot initialize `machine`.
        detail: String,
    },
    /// A recorded ITF value failed type-directed decoding.
    #[error("failed to decode `{context}`: {detail}")]
    DecodeValue {
        /// Tape name or rule argument location.
        context: String,
        /// Decoder error message.
        detail: String,
    },
    /// A recorded hook cassette could not be decoded.
    #[error("failed to decode cassette for hook `{hook}`: {detail}")]
    CassetteDecode {
        /// Hook name.
        hook: String,
        /// Decoding failure description.
        detail: String,
    },
    /// A hook named in `hooks_cassette` was not supplied via `wasm_hooks`.
    #[error("missing Wasm hook runtime for recorded cassette `{hook}`")]
    MissingHook {
        /// Hook name.
        hook: String,
    },
    /// Rebuilding a Wasm hook runtime to attach a replay cassette failed.
    #[error("failed to initialize replay runtime for hook `{hook}`: {detail}")]
    HookRuntime {
        /// Hook name.
        hook: String,
        /// Runtime error message.
        detail: String,
    },
    /// Replayed hook calls diverged from the recorded cassette.
    #[error("hook `{hook}` cassette replay mismatch: {mismatch}")]
    HookReplayMismatch {
        /// Hook name.
        hook: String,
        /// First recorded mismatch.
        #[source]
        mismatch: Box<TapeMismatch>,
    },
    /// Specification elaboration or resealing failed.
    #[error("language error: {0}")]
    Lang(#[source] Box<LangError>),
    /// Replayed trace produced a different number of states than recorded.
    #[error("state count mismatch: recorded {recorded} state(s), replayed {replayed} state(s)")]
    StateCountMismatch {
        /// Number of states in the recorded ITF file.
        recorded: usize,
        /// Number of states produced by replay.
        replayed: usize,
    },
    /// Replayed state at `step` differed from the recorded ITF state.
    #[error("state mismatch at step {step}")]
    StateMismatch {
        /// Zero-based step index of the first diverging state.
        step: usize,
        /// Recorded ITF state object.
        recorded: Box<Value>,
        /// Replayed ITF state object.
        replayed: Box<Value>,
    },
    /// Replayed trace termination reason differed from `#meta.kayo.end`.
    #[error("trace end mismatch: recorded {recorded}, replayed {replayed}")]
    EndMismatch {
        /// Recorded `#meta.kayo.end` object.
        recorded: Box<Value>,
        /// Replayed `#meta.kayo.end` object.
        replayed: Box<Value>,
    },
}

impl ReplayError {
    /// Stable kebab-case classification of this replay failure for JSON output.
    #[must_use]
    pub const fn kind(&self) -> &'static str {
        match self {
            Self::Malformed(_) => "malformed",
            Self::UnsupportedSchema { .. } => "unsupported-schema",
            Self::UnknownMachine { .. } => "unknown-machine",
            Self::StaleDigest { .. } => "stale-digest",
            Self::InvalidInitState { .. } => "invalid-init-state",
            Self::DecodeValue { .. } => "decode-value",
            Self::CassetteDecode { .. } => "cassette-decode",
            Self::MissingHook { .. } => "missing-hook",
            Self::HookRuntime { .. } => "hook-runtime",
            Self::HookReplayMismatch { .. } => "hook-replay-mismatch",
            Self::Lang(_) => "lang-error",
            Self::StateCountMismatch { .. } => "state-count-mismatch",
            Self::StateMismatch { .. } => "state-mismatch",
            Self::EndMismatch { .. } => "end-mismatch",
        }
    }
}

impl From<LangError> for ReplayError {
    fn from(err: LangError) -> Self {
        Self::Lang(Box::new(err))
    }
}

fn float_from_bits(width: FloatWidth, bits: u64) -> Result<Val, String> {
    let args = [Val::Int(IntWidth::U64, bits.into())];
    match eval_float_qual(BuiltinOp::FloatFromBits(width), &args) {
        Some(EvalFlow::Ok(val)) => Ok(val),
        _ => Err(format!("{bits:#x} is not a float")),
    }
}

fn is_hex(text: &str) -> bool {
    text.bytes().all(|b| b.is_ascii_hexdigit())
}

fn decode_hex_bytes(digits: &str) -> Result<Vec<u8>, String> {
    if !is_hex(digits) || !digits.len().is_multiple_of(2) {
        return Err(format!("invalid hex byte string `{digits}`"));
    }
    (0..digits.len())
        .step_by(2)
        .map(|i| {
            u8::from_str_radix(&digits[i..i + 2], 16)
                .map_err(|_| format!("invalid hex byte `{}`", &digits[i..i + 2]))
        })
        .collect()
}

/// Decodes a value of type `ty` from the canonical ADR-015 ITF encoding produced by
/// [`itf_value`] / [`itf_values`].
///
/// # Errors
///
/// Returns a human-readable mismatch description if `value` does not conform to `ty`.
#[expect(clippy::too_many_lines, reason = "one arm per Core-IR TypeExpr")]
pub fn decode_itf_value(core: &CoreProgram, ty: &TypeExpr, value: &Value) -> Result<Val, String> {
    let mismatch = || format!("{value} is not a value of {ty:?}");
    let array = |v: &Value| v.as_array().cloned().ok_or_else(mismatch);
    let payload = || (value["tag"].as_str().unwrap_or(""), &value["value"]);
    let bits = |expected_tag: &str| {
        if value["tag"].as_str() != Some(expected_tag) {
            return Err(mismatch());
        }
        let digits = value["bits"].as_str().and_then(|b| b.strip_prefix("0x"));
        digits
            .filter(|b| is_hex(b))
            .and_then(|b| u64::from_str_radix(b, 16).ok())
            .ok_or_else(mismatch)
    };
    let decimal = || value["#bigint"].as_str().ok_or_else(mismatch);
    Ok(match ty {
        TypeExpr::MachineStates(machine, _) => {
            let val = decode_itf_value(core, machine, value)?;
            check_runtime_state_set(&val, ty, core)?;
            val
        }
        TypeExpr::Unit if *value == json!({ "#tup": [] }) => Val::Unit,
        TypeExpr::Bool => Val::Bool(value.as_bool().ok_or_else(mismatch)?),
        TypeExpr::Int => Val::Z(decimal()?.parse().map_err(|()| mismatch())?),
        TypeExpr::U256 => Val::U256(KayoU256::from_str_radix(decimal()?, 10).ok_or_else(mismatch)?),
        TypeExpr::U8 | TypeExpr::U16 | TypeExpr::U32 | TypeExpr::U64 | TypeExpr::I64 => {
            let n: i128 = decimal()?.parse().map_err(|_| mismatch())?;
            let in_range = match ty {
                TypeExpr::U8 => u8::try_from(n).is_ok(),
                TypeExpr::U16 => u16::try_from(n).is_ok(),
                TypeExpr::U32 => u32::try_from(n).is_ok(),
                TypeExpr::I64 => i64::try_from(n).is_ok(),
                _ => u64::try_from(n).is_ok(),
            };
            if !in_range {
                return Err(mismatch());
            }
            Val::Int(IntWidth::from_type(ty), n)
        }
        TypeExpr::F32 => {
            let bits = u32::try_from(bits("F32")?).map_err(|_| mismatch())?;
            float_from_bits(FloatWidth::F32, bits.into())?
        }
        TypeExpr::F64 => float_from_bits(FloatWidth::F64, bits("F64")?)?,
        TypeExpr::Str => Val::str(value.as_str().ok_or_else(mismatch)?.to_owned()),
        TypeExpr::Bytes => {
            if value["tag"].as_str() != Some("Bytes") {
                return Err(mismatch());
            }
            let digits = value["value"].as_str().ok_or_else(mismatch)?;
            let bytes = decode_hex_bytes(digits).map_err(|_| mismatch())?;
            Val::Bytes(bytes.into())
        }
        TypeExpr::Option(t) => match payload() {
            ("Some", v) => Val::Some(Box::new(decode_itf_value(core, t, v)?)),
            ("None", _) => Val::None,
            _ => return Err(mismatch()),
        },
        TypeExpr::Result(t, e) => match payload() {
            ("Ok", v) => Val::Ok(Box::new(decode_itf_value(core, t, v)?)),
            ("Err", v) => Val::Err(Box::new(decode_itf_value(core, e, v)?)),
            _ => return Err(mismatch()),
        },
        TypeExpr::Tuple(a, b, _) => match &array(&value["#tup"])?[..] {
            [x, y] => Val::Tuple(
                Box::new(decode_itf_value(core, a, x)?),
                Box::new(decode_itf_value(core, b, y)?),
            ),
            _ => return Err(mismatch()),
        },
        TypeExpr::List(t) => {
            let items = array(value)?;
            let items = items.iter().map(|v| decode_itf_value(core, t, v));
            Val::List(items.collect::<Result<Vec<_>, _>>()?.into())
        }
        TypeExpr::Set(t) => {
            let items = array(&value["#set"])?;
            Val::set(
                items
                    .iter()
                    .map(|v| decode_itf_value(core, t, v))
                    .collect::<Result<_, _>>()?,
            )
        }
        TypeExpr::Map(k, v) => {
            let entries = array(&value["#map"])?;
            let entry = |entry: &Value| match entry.as_array().map(Vec::as_slice) {
                Some([ek, ev]) => Ok((
                    decode_itf_value(core, k, ek)?,
                    decode_itf_value(core, v, ev)?,
                )),
                _ => Err(mismatch()),
            };
            let entries = entries.iter().map(entry);
            Val::Map(entries.collect::<Result<BTreeMap<_, _>, String>>()?.into())
        }
        TypeExpr::Named(name, args) => {
            if let Some(s) = core.structs.iter().find(|s| s.name == *name) {
                let params = s.generic_param_names();
                let field = |f: &str, ty: &TypeExpr| {
                    decode_itf_value(core, &member_type(ty, &params, args), &value[f])
                };
                let fields = s
                    .fields
                    .iter()
                    .map(|f| Ok((f.name.clone(), field(&f.name, &f.ty)?)));
                return Ok(Val::structure(
                    name.clone(),
                    fields.collect::<Result<_, String>>()?,
                ));
            }
            let e = core
                .enums
                .iter()
                .find(|e| e.name == *name)
                .ok_or_else(mismatch)?;
            decode_itf_variant(core, name, &e.variants, (&e.generic_param_names(), args), value)?
        }
        _ => return Err(mismatch()),
    })
}

/// Decodes a tagged enum or machine typestate variant from the canonical ADR-015 ITF encoding.
///
/// # Errors
///
/// Returns a human-readable mismatch description if `value` does not match any variant in
/// `variants`.
pub fn decode_itf_variant(
    core: &CoreProgram,
    owner: &str,
    variants: &[VariantDecl],
    (params, args): (&[String], &[TypeExpr]),
    value: &Value,
) -> Result<Val, String> {
    let mismatch = || format!("{value} is not a variant of {owner}");
    let variant = variants
        .iter()
        .find(|v| value["tag"].as_str() == Some(&v.name))
        .ok_or_else(mismatch)?;
    let member = |ty: &TypeExpr, v: &Value| decode_itf_value(core, &member_type(ty, params, args), v);
    let (owner, name, payload) = (owner.to_owned(), variant.name.clone(), &value["value"]);
    Ok(match &variant.kind {
        VariantKind::Unit => Val::ctor(owner, name, Vec::new()),
        VariantKind::Tuple(tys) => {
            let items = match (&tys[..], payload["#tup"].as_array()) {
                ([ty], _) => vec![member(ty, payload)?],
                (tys, Some(items)) if items.len() == tys.len() => tys
                    .iter()
                    .zip(items)
                    .map(|(ty, v)| member(ty, v))
                    .collect::<Result<_, _>>()?,
                _ => return Err(mismatch()),
            };
            Val::ctor(owner, name, items)
        }
        VariantKind::Struct(fields) => {
            let fields = fields
                .iter()
                .map(|f| Ok((f.name.clone(), member(&f.ty, &payload[&f.name])?)));
            Val::ctor_struct(owner, name, fields.collect::<Result<_, String>>()?)
        }
    })
}

fn resolve_machine<'a>(core: &'a CoreProgram, machine: &str) -> Result<&'a CoreMachine, LangError> {
    if let Some(exact) = core.machines.iter().find(|m| m.name == machine) {
        return Ok(exact);
    }
    let mut instances = core.machines.iter().filter(|m| m.source_name() == machine);
    if let (Some(only), None) = (instances.next(), instances.next()) {
        return Ok(only);
    }
    Err(LangError::refusal(
        "unknown-machine",
        Span::default(),
        format!("unknown machine `{machine}`"),
    ))
}

const fn is_non_exec_namespace(ns: DeclNamespace) -> bool {
    matches!(
        ns,
        DeclNamespace::Law
            | DeclNamespace::LawGroup
            | DeclNamespace::Refinement
            | DeclNamespace::Relation
            | DeclNamespace::Query
            | DeclNamespace::Tapes
            | DeclNamespace::Tokens
    )
}

const fn is_interface_only_namespace(ns: DeclNamespace) -> bool {
    matches!(ns, DeclNamespace::Effect | DeclNamespace::Abi)
}

/// Computes the canonical executable-only BLAKE3 hex digest of `machine` in `core`.
///
/// Covers `machine` itself plus every transitively reachable executable declaration (`fn`s,
/// `struct`s, `enum`s, `const`s, `grammar`s, `mapping`s, nested `machine`s, and `effect`/`abi`
/// *signatures*), while explicitly excluding `effect` `law`s, `abi` `law`s, and top-level `law`s.
/// Editing an `effect` law therefore preserves this digest, whereas editing the machine, any
/// helper function, type, constant, grammar, or `effect` signature changes it.
///
/// # Errors
///
/// Returns [`LangError`] if `machine` is not declared in `core`.
pub fn machine_exec_digest(core: &CoreProgram, machine: &str) -> Result<String, LangError> {
    let resolved = resolve_machine(core, machine)?;
    let table = core.digest_table();
    let root: DeclKey = (DeclNamespace::Machine, resolved.name.clone());
    if !table.defs.contains_key(&root) {
        return Err(LangError::refusal(
            "unknown-machine",
            Span::default(),
            format!("machine `{}` missing from digest table", resolved.name),
        ));
    }

    let exec_edges = EdgeSet::IFACE
        | EdgeSet::SEM
        | EdgeSet::CONFORM
        | EdgeSet::EFFECT
        | EdgeSet::HOOK_IFACE
        | EdgeSet::HOOK_EXEC
        | EdgeSet::INST_TEMPLATE
        | EdgeSet::INST_ARG;
    let iface_edges = EdgeSet::IFACE
        | EdgeSet::SEM
        | EdgeSet::CONFORM
        | EdgeSet::INST_TEMPLATE
        | EdgeSet::INST_ARG;

    let mut visited: BTreeSet<DeclKey> = BTreeSet::new();
    let mut stack: Vec<DeclKey> = vec![root.clone()];
    visited.insert(root.clone());

    while let Some(key) = stack.pop() {
        let mask = if is_interface_only_namespace(key.0) {
            iface_edges
        } else {
            exec_edges
        };
        let Some(deps) = table.typed_deps.get(&key) else {
            continue;
        };
        for (dep, edges) in deps {
            if is_non_exec_namespace(dep.0) || !edges.intersects(mask) {
                continue;
            }
            if table.defs.contains_key(dep) && visited.insert(dep.clone()) {
                stack.push(dep.clone());
            }
        }
    }

    let mut sink = CanonSink::with_version(DOMAIN_MACHINE_EXEC_DIGEST, CANON_CORE_VERSION);
    root.canon_encode(&mut sink);
    sink.write_usize(visited.len());
    for key in &visited {
        key.canon_encode(&mut sink);
        if let Some(def) = table.defs.get(key) {
            if is_interface_only_namespace(key.0) {
                sink.write_tag(0);
                sink.write_digest(&def.interface);
            } else {
                sink.write_tag(1);
                sink.write_digest(&def.semantic);
            }
        }
    }
    Ok(sink.finish().to_string())
}

fn encode_replay_action(action: &ReplayAction) -> Value {
    match action {
        ReplayAction::Invoke { rule, args } => json!({
            "kind": "invoke",
            "rule": rule,
            "args": itf_values(args),
        }),
        ReplayAction::Resume => json!({
            "kind": "resume",
        }),
        ReplayAction::ResumeSteps { max_steps } => json!({
            "kind": "resume",
            "max_steps": max_steps,
        }),
    }
}

fn encode_replay_meta(replay: &ReplayItfMeta) -> Value {
    let init_tapes: Map<String, Value> = replay
        .init_tapes
        .iter()
        .map(|(k, v)| (k.clone(), itf_value(v)))
        .collect();
    let actions: Vec<Value> = replay.actions.iter().map(encode_replay_action).collect();
    let schema = if replay
        .actions
        .iter()
        .any(|a| matches!(a, ReplayAction::ResumeSteps { .. }))
    {
        REPLAY_SCHEMA_V2
    } else {
        REPLAY_SCHEMA_V1
    };
    let mut obj = Map::new();
    obj.insert("schema".to_owned(), json!(schema));
    obj.insert("machine".to_owned(), json!(replay.machine));
    obj.insert("machine_digest".to_owned(), json!(replay.machine_digest));
    obj.insert("init_tapes".to_owned(), Value::Object(init_tapes));
    if let Some(state) = &replay.init_state {
        obj.insert("init_state".to_owned(), json!(state));
    }
    obj.insert(
        "limits".to_owned(),
        json!({
            "call_fuel": replay.limits.call_fuel,
            "max_steps": replay.limits.machine_steps,
            "call_depth": replay.limits.call_depth,
        }),
    );
    obj.insert("actions".to_owned(), Value::Array(actions));
    if !replay.hooks_cassette.is_empty() {
        let cassettes: Map<String, Value> = replay
            .hooks_cassette
            .iter()
            .map(|(hook, cassette)| (hook.clone(), Value::String(lowercase_hex(&cassette.encode()))))
            .collect();
        obj.insert("hooks_cassette".to_owned(), Value::Object(cassettes));
    }
    Value::Object(obj)
}

/// Exports `trace` as a standard ADR-015 ITF JSON object with `#meta.kayo.replay` embedded.
#[must_use]
pub fn export_replay_itf_json(trace: &MachineTraceRecorder, replay: &ReplayItfMeta) -> Value {
    kayo_par::with_worker_stack(|| {
        let mut itf = export_trace_to_itf_json(trace);
        if let Some(kayo) = itf
            .get_mut("#meta")
            .and_then(Value::as_object_mut)
            .and_then(|meta| meta.get_mut("kayo"))
            .and_then(Value::as_object_mut)
        {
            kayo.insert("replay".to_owned(), encode_replay_meta(replay));
        }
        itf
    })
}

/// Exports `trace` with `#meta.kayo.replay` as ITF JSON text.
///
/// # Errors
///
/// Returns the [`serde_json::Error`] of a failed serialization.
pub fn export_replay_itf_string(
    trace: &MachineTraceRecorder,
    replay: &ReplayItfMeta,
) -> Result<String, serde_json::Error> {
    let value = export_replay_itf_json(trace, replay);
    kayo_par::with_worker_stack(|| serde_json::to_string(&value))
}

fn rule_params(rule: &RuleDecl) -> Vec<(&str, &TypeExpr)> {
    rule.input
        .iter()
        .chain(&rule.extra_inputs)
        .map(|(name, ty)| (name.as_str(), ty))
        .collect()
}

fn is_input_rule(rule: &RuleDecl) -> bool {
    rule.has_input_parens || rule.input.is_some()
}

fn decode_limits(replay: &Map<String, Value>) -> Result<NormativeLimits, ReplayError> {
    let Some(limits_val) = replay.get("limits") else {
        return Ok(NormativeLimits::DEFAULT);
    };
    let limits = limits_val
        .as_object()
        .ok_or_else(|| ReplayError::Malformed("`#meta.kayo.replay.limits` must be an object".to_owned()))?;
    let call_fuel = match limits.get("call_fuel") {
        Some(v) => v.as_u64().ok_or_else(|| {
            ReplayError::Malformed("`limits.call_fuel` must be a non-negative integer".to_owned())
        })?,
        None => NormativeLimits::DEFAULT_CALL_FUEL,
    };
    let machine_steps = match limits.get("max_steps") {
        Some(v) => v.as_u64().ok_or_else(|| {
            ReplayError::Malformed("`limits.max_steps` must be a non-negative integer".to_owned())
        })?,
        None => NormativeLimits::DEFAULT_MACHINE_STEPS,
    };
    let call_depth = match limits.get("call_depth") {
        Some(v) => {
            let raw = v.as_u64().ok_or_else(|| {
                ReplayError::Malformed(
                    "`limits.call_depth` must be a non-negative integer".to_owned(),
                )
            })?;
            usize::try_from(raw).map_err(|_| {
                ReplayError::Malformed("`limits.call_depth` overflows usize".to_owned())
            })?
        }
        None => NormativeLimits::DEFAULT_CALL_DEPTH,
    };
    Ok(NormativeLimits {
        machine_steps,
        call_depth,
        call_fuel,
    })
}

fn decode_init_tapes(
    core: &CoreProgram,
    machine: &CoreMachine,
    replay: &Map<String, Value>,
) -> Result<BTreeMap<String, Val>, ReplayError> {
    let raw = replay
        .get("init_tapes")
        .and_then(Value::as_object)
        .ok_or_else(|| {
            ReplayError::Malformed("`#meta.kayo.replay.init_tapes` must be an object".to_owned())
        })?;
    let known_tapes: BTreeSet<&str> = machine.tapes.iter().map(|t| t.name.as_str()).collect();
    for key in raw.keys() {
        if !known_tapes.contains(key.as_str()) {
            return Err(ReplayError::Malformed(format!(
                "unknown tape `{key}` in `init_tapes` for machine `{}`",
                machine.name
            )));
        }
    }
    let mut out = BTreeMap::new();
    for tape in &machine.tapes {
        let val_json = raw.get(&tape.name).ok_or_else(|| {
            ReplayError::Malformed(format!(
                "missing tape `{}` in `init_tapes` for machine `{}`",
                tape.name, machine.name
            ))
        })?;
        let val = decode_itf_value(core, &tape.ty, val_json).map_err(|detail| {
            ReplayError::DecodeValue {
                context: format!("init_tapes.{}", tape.name),
                detail,
            }
        })?;
        out.insert(tape.name.clone(), val);
    }
    Ok(out)
}

fn prepare_core_for_init_state<'a>(
    core: &'a CoreProgram,
    machine: &CoreMachine,
    replay: &Map<String, Value>,
) -> Result<Cow<'a, CoreProgram>, ReplayError> {
    let state_name = match replay.get("init_state") {
        None | Some(Value::Null) => None,
        Some(Value::String(s)) if s.is_empty() => None,
        Some(Value::String(s)) => Some(s.as_str()),
        Some(_) => {
            return Err(ReplayError::Malformed(
                "`#meta.kayo.replay.init_state` must be a string".to_owned(),
            ));
        }
    };
    let Some(state_name) = state_name else {
        return Ok(Cow::Borrowed(core));
    };
    if machine.states.is_empty() {
        return Err(ReplayError::InvalidInitState {
            machine: machine.name.clone(),
            state: state_name.to_owned(),
            detail: "machine is stateless".to_owned(),
        });
    }
    let Some(idx) = machine.states.iter().position(|v| v.name == state_name) else {
        return Err(ReplayError::InvalidInitState {
            machine: machine.name.clone(),
            state: state_name.to_owned(),
            detail: "state variant not declared on machine".to_owned(),
        });
    };
    if idx == 0 {
        return Ok(Cow::Borrowed(core));
    }
    if !matches!(machine.states[idx].kind, VariantKind::Unit) {
        return Err(ReplayError::InvalidInitState {
            machine: machine.name.clone(),
            state: state_name.to_owned(),
            detail: "only unit typestate variants can be selected as `init_state`".to_owned(),
        });
    }
    let machine_name = machine.name.clone();
    let resealed = core.try_reseal(|d| {
        for m in d.machines.iter_mut().filter(|m| m.name == machine_name) {
            m.states.swap(0, idx);
        }
    })?;
    Ok(Cow::Owned(resealed))
}

fn decode_actions(
    core: &CoreProgram,
    machine: &CoreMachine,
    replay: &Map<String, Value>,
) -> Result<Vec<ReplayAction>, ReplayError> {
    let raw_actions = replay
        .get("actions")
        .and_then(Value::as_array)
        .ok_or_else(|| {
            ReplayError::Malformed("`#meta.kayo.replay.actions` must be an array".to_owned())
        })?;
    let mut actions = Vec::with_capacity(raw_actions.len());
    for (idx, item) in raw_actions.iter().enumerate() {
        let obj = item.as_object().ok_or_else(|| {
            ReplayError::Malformed(format!("action at index {idx} must be an object"))
        })?;
        let kind = match obj.get("kind").and_then(Value::as_str) {
            Some(k) => k,
            None if obj.contains_key("rule") => "invoke",
            None => {
                return Err(ReplayError::Malformed(format!(
                    "action at index {idx} missing `kind`"
                )));
            }
        };
        match kind {
            "resume" => match obj.get("max_steps") {
                None | Some(Value::Null) => actions.push(ReplayAction::Resume),
                Some(v) => {
                    let max_steps = v.as_u64().ok_or_else(|| {
                        ReplayError::Malformed(format!(
                            "resume action at index {idx} `max_steps` must be a non-negative integer"
                        ))
                    })?;
                    actions.push(ReplayAction::ResumeSteps { max_steps });
                }
            },
            "invoke" => {
                let rule_name = obj.get("rule").and_then(Value::as_str).ok_or_else(|| {
                    ReplayError::Malformed(format!(
                        "invoke action at index {idx} missing string `rule`"
                    ))
                })?;
                let raw_args = obj
                    .get("args")
                    .and_then(Value::as_array)
                    .ok_or_else(|| {
                        ReplayError::Malformed(format!(
                            "invoke action `{rule_name}` at index {idx} missing array `args`"
                        ))
                    })?;
                let rule = machine
                    .rules
                    .iter()
                    .find(|r| r.name == rule_name && is_input_rule(r))
                    .ok_or_else(|| {
                        ReplayError::Malformed(format!(
                            "unknown input rule `{rule_name}` on machine `{}`",
                            machine.name
                        ))
                    })?;
                let params = rule_params(rule);
                if params.len() != raw_args.len() {
                    return Err(ReplayError::Malformed(format!(
                        "input rule `{rule_name}` expects {} argument(s), got {}",
                        params.len(),
                        raw_args.len()
                    )));
                }
                let mut decoded_args = Vec::with_capacity(params.len());
                for ((pname, pty), raw_arg) in params.into_iter().zip(raw_args) {
                    let val = decode_itf_value(core, pty, raw_arg).map_err(|detail| {
                        ReplayError::DecodeValue {
                            context: format!("actions[{idx}]({rule_name}).{pname}"),
                            detail,
                        }
                    })?;
                    decoded_args.push(val);
                }
                actions.push(ReplayAction::Invoke {
                    rule: rule_name.to_owned(),
                    args: decoded_args,
                });
            }
            other => {
                return Err(ReplayError::Malformed(format!(
                    "unknown action kind `{other}` at index {idx}"
                )));
            }
        }
    }
    Ok(actions)
}

fn decode_hooks_cassette(
    replay: &Map<String, Value>,
) -> Result<BTreeMap<String, HookCassette>, ReplayError> {
    let Some(raw) = replay.get("hooks_cassette") else {
        return Ok(BTreeMap::new());
    };
    if raw.is_null() {
        return Ok(BTreeMap::new());
    }
    let obj = raw.as_object().ok_or_else(|| {
        ReplayError::Malformed("`#meta.kayo.replay.hooks_cassette` must be an object".to_owned())
    })?;
    let mut cassettes = BTreeMap::new();
    for (hook, val) in obj {
        let hex_str = val.as_str().ok_or_else(|| ReplayError::CassetteDecode {
            hook: hook.clone(),
            detail: "cassette value must be a hex string".to_owned(),
        })?;
        let bytes = decode_hex_bytes(hex_str).map_err(|detail| ReplayError::CassetteDecode {
            hook: hook.clone(),
            detail,
        })?;
        let cassette = HookCassette::decode(&bytes).map_err(|source| ReplayError::CassetteDecode {
            hook: hook.clone(),
            detail: source.to_string(),
        })?;
        cassettes.insert(hook.clone(), cassette);
    }
    Ok(cassettes)
}

fn build_replay_hooks(
    cassettes: BTreeMap<String, HookCassette>,
    wasm_hooks: Option<&WasmHooks>,
) -> Result<(WasmHooks, bool), ReplayError> {
    if cassettes.is_empty() {
        return Ok((wasm_hooks.cloned().unwrap_or_default(), false));
    }
    let provided = wasm_hooks;
    let mut out: WasmHooks = provided.cloned().unwrap_or_default();
    for (hook, cassette) in cassettes {
        let base_rt = provided
            .and_then(|hooks| hooks.get(&hook))
            .ok_or_else(|| ReplayError::MissingHook { hook: hook.clone() })?;
        let mut replay_rt =
            WasmHookRuntime::from_wasm_bytes(base_rt.wasm_bytes(), *base_rt.pool_config())
                .map_err(|err| ReplayError::HookRuntime {
                    hook: hook.clone(),
                    detail: err.to_string(),
                })?;
        replay_rt.set_hook_tape(SharedHookTape::replaying(cassette));
        out.insert(hook, Arc::new(replay_rt));
    }
    Ok((out, true))
}

fn verify_replayed_itf(
    replayed: &MachineTraceRecorder,
    recorded_itf: &Value,
) -> Result<(), ReplayError> {
    let replayed_itf = export_trace_to_itf_json(replayed);
    let recorded_states = recorded_itf
        .get("states")
        .and_then(Value::as_array)
        .ok_or_else(|| ReplayError::Malformed("missing top-level `states` array".to_owned()))?;
    let replayed_states = replayed_itf
        .get("states")
        .and_then(Value::as_array)
        .ok_or_else(|| ReplayError::Malformed("replayed trace missing `states`".to_owned()))?;

    if recorded_states.len() != replayed_states.len() {
        return Err(ReplayError::StateCountMismatch {
            recorded: recorded_states.len(),
            replayed: replayed_states.len(),
        });
    }
    for (step, (rec, rep)) in recorded_states.iter().zip(replayed_states).enumerate() {
        if rec != rep {
            return Err(ReplayError::StateMismatch {
                step,
                recorded: Box::new(rec.clone()),
                replayed: Box::new(rep.clone()),
            });
        }
    }

    if let Some(recorded_end) = recorded_itf["#meta"]["kayo"].get("end") {
        let replayed_end = &replayed_itf["#meta"]["kayo"]["end"];
        if recorded_end != replayed_end {
            return Err(ReplayError::EndMismatch {
                recorded: Box::new(recorded_end.clone()),
                replayed: Box::new(replayed_end.clone()),
            });
        }
    }
    Ok(())
}

/// Validates and deterministically replays an ADR-015 ITF trace containing `#meta.kayo.replay`
/// against `core`, verifying the executable-only machine digest, optional Wasm hook cassettes,
/// every recorded state, and the trace end reason.
///
/// # Errors
///
/// Returns [`ReplayError`] if the trace is malformed, uses an unsupported schema, has a stale
/// executable digest, fails value/cassette decoding, fails hook replay, or diverges from the
/// recorded states or end reason.
pub fn replay_itf_trace(
    core: &CoreProgram,
    itf: &Value,
    wasm_hooks: Option<&WasmHooks>,
) -> Result<MachineTraceRecorder, ReplayError> {
    if itf["#meta"]["format"].as_str() != Some("ITF") {
        return Err(ReplayError::Malformed(
            "expected `#meta.format == \"ITF\"`".to_owned(),
        ));
    }
    let replay = itf["#meta"]["kayo"]["replay"]
        .as_object()
        .ok_or_else(|| ReplayError::Malformed("missing `#meta.kayo.replay` object".to_owned()))?;
    let schema = replay
        .get("schema")
        .and_then(Value::as_str)
        .ok_or_else(|| ReplayError::Malformed("missing `#meta.kayo.replay.schema`".to_owned()))?;
    if schema != REPLAY_SCHEMA_V1 && schema != REPLAY_SCHEMA_V2 {
        return Err(ReplayError::UnsupportedSchema {
            found: schema.to_owned(),
        });
    }

    let machine_name = replay
        .get("machine")
        .and_then(Value::as_str)
        .ok_or_else(|| ReplayError::Malformed("missing `#meta.kayo.replay.machine`".to_owned()))?;
    let recorded_digest = replay
        .get("machine_digest")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            ReplayError::Malformed("missing `#meta.kayo.replay.machine_digest`".to_owned())
        })?;

    let machine = resolve_machine(core, machine_name).map_err(|_| ReplayError::UnknownMachine {
        machine: machine_name.to_owned(),
    })?;
    let current_digest = machine_exec_digest(core, &machine.name)?;
    if current_digest != recorded_digest {
        return Err(ReplayError::StaleDigest {
            machine: machine.name.clone(),
            recorded: recorded_digest.to_owned(),
            current: current_digest,
        });
    }

    let init_tapes = decode_init_tapes(core, machine, replay)?;
    let limits = decode_limits(replay)?;
    let actions = decode_actions(core, machine, replay)?;
    let cassettes = decode_hooks_cassette(replay)?;
    let effective_core = prepare_core_for_init_state(core, machine, replay)?;
    let (effective_hooks, verify_cassettes) = build_replay_hooks(cassettes, wasm_hooks)?;

    let trace_actions: Vec<TraceAction<'_>> =
        actions.iter().map(ReplayAction::to_trace_action).collect();
    let replayed = MachineTraceRecorder::record(
        &effective_core,
        &machine.name,
        init_tapes,
        &trace_actions,
        &effective_hooks,
        limits,
    );

    if verify_cassettes
        && let Err(err) = check_hook_replay(&effective_hooks)
    {
        return match err {
            HookReplayError::Mismatch { hook, mismatch } => {
                Err(ReplayError::HookReplayMismatch { hook, mismatch })
            }
            HookReplayError::Lang(lang) => Err(ReplayError::Lang(Box::new(lang))),
            HookReplayError::Decode { path, source } => Err(ReplayError::CassetteDecode {
                hook: path.display().to_string(),
                detail: source.to_string(),
            }),
        };
    }

    verify_replayed_itf(&replayed, itf)?;
    Ok(replayed)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::core_eval::TraceEnd;
    use crate::lang::elaborate_spec;
    use kayo_hooks::tape::{CallOutcome, HookOp, TapeCall};

    const SPEC_WITH_HELPER: &str = "
        effect Oracle {
            fn ping(x: U8) -> U8;
            law nonneg: forall x: U8. Oracle::ping(x) == Oracle::ping(x);
        }

        fn bump(v: U8, k: U8) -> U8 { v + k }

        law top_trivial: forall x: U8. bump(x, 0) == x;

        machine Counter [Oracle] emits U8 {
            tapes { x: U8, }
            states { Idle, Busy { n: U8 }, }
            rule add(k: U8): Idle -> Busy { n: k } { x: v => bump(v, k), } where { emit v; }
            rule finish: Busy { n } -> Idle { x: v => v, }
        }
    ";

    fn u8v(n: i128) -> Val {
        Val::Int(IntWidth::U8, n)
    }

    fn record_with_meta(
        core: &CoreProgram,
        machine: &str,
        init_tapes: BTreeMap<String, Val>,
        actions: Vec<ReplayAction>,
        limits: NormativeLimits,
    ) -> (MachineTraceRecorder, Value) {
        let trace_actions: Vec<TraceAction<'_>> =
            actions.iter().map(ReplayAction::to_trace_action).collect();
        let trace = MachineTraceRecorder::record(
            core,
            machine,
            init_tapes.clone(),
            &trace_actions,
            &BTreeMap::new(),
            limits,
        );
        let meta = ReplayItfMeta::from_run(
            core,
            machine,
            init_tapes,
            None,
            limits,
            actions,
            BTreeMap::new(),
        )
        .expect("replay meta");
        let itf = export_replay_itf_json(&trace, &meta);
        (trace, itf)
    }

    #[test]
    fn itf_replay_roundtrip_reproduces_every_state_and_fuel_limit() {
        let core = elaborate_spec(SPEC_WITH_HELPER).expect("spec");
        let limits = NormativeLimits {
            machine_steps: 64,
            call_depth: 32,
            call_fuel: 500,
        };
        let (recorded, itf) = record_with_meta(
            &core,
            "Counter",
            BTreeMap::from([("x".to_owned(), u8v(1))]),
            vec![
                ReplayAction::invoke("add", vec![u8v(2)]),
                ReplayAction::Resume,
                ReplayAction::invoke("add", vec![u8v(4)]),
            ],
            limits,
        );

        assert_eq!(itf["#meta"]["format"], "ITF");
        assert_eq!(itf["#meta"]["kayo"]["replay"]["schema"], REPLAY_SCHEMA_V1);
        assert_eq!(itf["#meta"]["kayo"]["replay"]["machine"], "Counter");
        assert_eq!(itf["#meta"]["kayo"]["replay"]["init_state"], "Idle");
        assert_eq!(itf["#meta"]["kayo"]["replay"]["limits"]["call_fuel"], 500);
        assert_eq!(itf["#meta"]["kayo"]["replay"]["limits"]["max_steps"], 64);

        let replayed = replay_itf_trace(&core, &itf, None).expect("replay");
        assert_eq!(replayed, recorded);
        assert_eq!(replayed.steps().len(), 4);
        assert_eq!(replayed.end(), &TraceEnd::Ok);

        let text = export_replay_itf_string(
            &recorded,
            &ReplayItfMeta::from_run(
                &core,
                "Counter",
                BTreeMap::from([("x".to_owned(), u8v(1))]),
                None,
                limits,
                vec![
                    ReplayAction::invoke("add", vec![u8v(2)]),
                    ReplayAction::Resume,
                    ReplayAction::invoke("add", vec![u8v(4)]),
                ],
                BTreeMap::new(),
            )
            .expect("meta"),
        )
        .expect("serialize");
        assert_eq!(serde_json::from_str::<Value>(&text).expect("json"), itf);
    }

    #[test]
    fn itf_replay_preserves_call_fuel_exhaustion() {
        let src = "
            partial fn spin(n: Int) -> Int {
                if n <= 0 { 0 } else { spin(n - 1) }
            }
            machine M {
                tapes { x: Int, }
                rule go(n: Int) { x: _ => spin(n), }
            }
        ";
        let core = elaborate_spec(src).expect("spec");
        let limits = NormativeLimits {
            machine_steps: 100,
            call_depth: 512,
            call_fuel: 5,
        };
        let (recorded, itf) = record_with_meta(
            &core,
            "M",
            BTreeMap::from([("x".to_owned(), Val::Z(0.into()))]),
            vec![ReplayAction::invoke("go", vec![Val::Z(20.into())])],
            limits,
        );
        assert_eq!(
            recorded.end(),
            &TraceEnd::Incomplete(limits.call_fuel_exhausted_reason().to_owned())
        );
        let replayed = replay_itf_trace(&core, &itf, None).expect("replay with same fuel");
        assert_eq!(replayed, recorded);
    }

    #[test]
    fn itf_replay_exec_digest_ignores_effect_law_and_catches_rule_or_fn_edits() {
        let base_core = elaborate_spec(SPEC_WITH_HELPER).expect("base");
        let base_digest = machine_exec_digest(&base_core, "Counter").expect("digest");
        let (_, itf) = record_with_meta(
            &base_core,
            "Counter",
            BTreeMap::from([("x".to_owned(), u8v(1))]),
            vec![ReplayAction::invoke("add", vec![u8v(2)]), ReplayAction::Resume],
            NormativeLimits::DEFAULT,
        );

        let edited_effect_law = SPEC_WITH_HELPER.replace(
            "law nonneg: forall x: U8. Oracle::ping(x) == Oracle::ping(x);",
            "law nonneg: forall x: U8. Oracle::ping(x) + 0 == Oracle::ping(x);",
        );
        let effect_law_core = elaborate_spec(&edited_effect_law).expect("effect law edit");
        assert_ne!(
            base_core
                .digest_table()
                .get(&(DeclNamespace::Machine, "Counter".to_owned()))
                .expect("base def")
                .transitive,
            effect_law_core
                .digest_table()
                .get(&(DeclNamespace::Machine, "Counter".to_owned()))
                .expect("edited def")
                .transitive,
            "DefDigest.transitive moves when an effect law changes (Review B M5)"
        );
        assert_eq!(
            machine_exec_digest(&effect_law_core, "Counter").expect("exec digest"),
            base_digest,
            "executable-only digest must remain invariant across effect law edits"
        );
        replay_itf_trace(&effect_law_core, &itf, None).expect("replays cleanly after effect law edit");

        let edited_top_law = SPEC_WITH_HELPER.replace(
            "law top_trivial: forall x: U8. bump(x, 0) == x;",
            "law top_trivial: forall x: U8. bump(0, x) == x;",
        );
        let top_law_core = elaborate_spec(&edited_top_law).expect("top law edit");
        assert_eq!(
            machine_exec_digest(&top_law_core, "Counter").expect("exec digest"),
            base_digest
        );
        replay_itf_trace(&top_law_core, &itf, None).expect("replays cleanly after top law edit");

        let edited_rule = SPEC_WITH_HELPER.replace("x: v => bump(v, k)", "x: v => bump(v, k) + 1");
        let rule_core = elaborate_spec(&edited_rule).expect("rule edit");
        let err = replay_itf_trace(&rule_core, &itf, None).expect_err("stale on rule edit");
        assert!(matches!(err, ReplayError::StaleDigest { .. }), "{err:?}");

        let edited_fn = SPEC_WITH_HELPER.replace("fn bump(v: U8, k: U8) -> U8 { v + k }", "fn bump(v: U8, k: U8) -> U8 { v + k + 0 }");
        let fn_core = elaborate_spec(&edited_fn).expect("fn edit");
        let err = replay_itf_trace(&fn_core, &itf, None).expect_err("stale on helper fn edit");
        assert!(matches!(err, ReplayError::StaleDigest { .. }), "{err:?}");

        let edited_effect_sig = SPEC_WITH_HELPER.replace(
            "fn ping(x: U8) -> U8;",
            "fn ping(x: U8) -> U8;\n fn pong(x: U8) -> U8;",
        );
        let sig_core = elaborate_spec(&edited_effect_sig).expect("effect sig edit");
        let err = replay_itf_trace(&sig_core, &itf, None).expect_err("stale on effect sig edit");
        assert!(matches!(err, ReplayError::StaleDigest { .. }), "{err:?}");
    }

    #[test]
    fn itf_replay_detects_tampered_states_and_missing_hook_cassettes() {
        let core = elaborate_spec(SPEC_WITH_HELPER).expect("spec");
        let (recorded, mut itf) = record_with_meta(
            &core,
            "Counter",
            BTreeMap::from([("x".to_owned(), u8v(1))]),
            vec![ReplayAction::invoke("add", vec![u8v(2)])],
            NormativeLimits::DEFAULT,
        );

        itf["states"][1]["x"] = json!({ "#bigint": "99" });
        let err = replay_itf_trace(&core, &itf, None).expect_err("tampered state");
        assert!(matches!(err, ReplayError::StateMismatch { step: 1, .. }), "{err:?}");

        let cassette = HookCassette {
            calls: vec![TapeCall {
                module_digest: [7_u8; 32],
                op: HookOp::CoreEntry(kayo_hooks::EntryIndex(0)),
                args: vec![],
                outcome: CallOutcome::Trap("boom".to_owned()),
                fuel_used: 10,
            }],
        };
        let meta = ReplayItfMeta::from_run(
            &core,
            "Counter",
            BTreeMap::from([("x".to_owned(), u8v(1))]),
            None,
            NormativeLimits::DEFAULT,
            vec![ReplayAction::invoke("add", vec![u8v(2)])],
            BTreeMap::from([("Oracle".to_owned(), cassette.clone())]),
        )
        .expect("meta");
        let with_cassette = export_replay_itf_json(&recorded, &meta);
        let encoded_hex = with_cassette["#meta"]["kayo"]["replay"]["hooks_cassette"]["Oracle"]
            .as_str()
            .expect("encoded cassette hex");
        assert_eq!(
            HookCassette::decode(&decode_hex_bytes(encoded_hex).expect("hex")).expect("decode"),
            cassette
        );
        let err = replay_itf_trace(&core, &with_cassette, None).expect_err("missing hook runtime");
        assert!(
            matches!(err, ReplayError::MissingHook { ref hook } if hook == "Oracle"),
            "{err:?}"
        );
    }

    #[test]
    fn itf_replay_supports_non_default_unit_init_state() {
        let src = "
            machine M {
                tapes { x: U8, }
                states { A, B, }
                rule go(): B -> A { x: v => v + 1, }
            }
        ";
        let core = elaborate_spec(src).expect("spec");
        let resealed = core
            .try_reseal(|d| {
                d.machines[0].states.swap(0, 1);
            })
            .expect("reseal");
        let actions = vec![ReplayAction::invoke("go", vec![])];
        let trace_actions: Vec<TraceAction<'_>> =
            actions.iter().map(ReplayAction::to_trace_action).collect();
        let recorded = MachineTraceRecorder::record(
            &resealed,
            "M",
            BTreeMap::from([("x".to_owned(), u8v(10))]),
            &trace_actions,
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        );
        let meta = ReplayItfMeta::from_run(
            &core,
            "M",
            BTreeMap::from([("x".to_owned(), u8v(10))]),
            Some("B".to_owned()),
            NormativeLimits::DEFAULT,
            actions,
            BTreeMap::new(),
        )
        .expect("meta");
        let itf = export_replay_itf_json(&recorded, &meta);
        assert_eq!(itf["#meta"]["kayo"]["replay"]["init_state"], "B");
        let replayed = replay_itf_trace(&core, &itf, None).expect("replay from state B");
        assert_eq!(replayed, recorded);
    }

    #[test]
    fn itf_replay_honors_bounded_resume_steps_with_schema_v2() {
        let spec = "
            machine TickPoke {
                tapes { n: U64, k: U64 }
                rule tick { n: v => v + 1 } where { requires v < 3; }
                rule poke() { k: _ => if n == 1 { 50 } else { 1 } }
            }
        ";
        let core = crate::lang::elaborate_spec(spec).expect("elaborate TickPoke");
        let init_tapes = BTreeMap::from([
            ("n".to_owned(), Val::Int(IntWidth::U64, 0)),
            ("k".to_owned(), Val::Int(IntWidth::U64, 0)),
        ]);
        let actions = vec![
            ReplayAction::ResumeSteps { max_steps: 1 },
            ReplayAction::invoke("poke", vec![]),
        ];
        let trace_actions: Vec<TraceAction<'_>> =
            actions.iter().map(ReplayAction::to_trace_action).collect();
        let recorded = MachineTraceRecorder::record(
            &core,
            "TickPoke",
            init_tapes.clone(),
            &trace_actions,
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        );
        let meta = ReplayItfMeta::from_run(
            &core,
            "TickPoke",
            init_tapes,
            None,
            NormativeLimits::DEFAULT,
            actions,
            BTreeMap::new(),
        )
        .expect("meta");
        let itf = export_replay_itf_json(&recorded, &meta);
        assert_eq!(itf["#meta"]["kayo"]["replay"]["schema"], REPLAY_SCHEMA_V2);
        assert_eq!(itf["#meta"]["kayo"]["replay"]["actions"][0]["max_steps"], 1);
        let replayed = replay_itf_trace(&core, &itf, None).expect("replay bounded resume");
        assert_eq!(replayed, recorded);
        assert_eq!(replayed.steps().len(), 3);
    }

    #[cfg(feature = "wasm-hooks")]
    #[test]
    fn itf_replay_replays_live_wasm_hook_cassette() {
        use kayo_hooks::{GuestPoolConfig, TapeMode};

        let spec = "
            effect Sensor {
                fn read(n: Int) -> Int;
                law idempotent: forall n: Int. Sensor::read(n) == Sensor::read(n);
            }
            machine Reader [Sensor] {
                tapes { last: Int, }
                rule sample(k: Int) { last: _ => Sensor::read(k), }
            }
        ";
        let custom = [1_u8, b'v', b'1'];
        let sections: [(u8, &[u8]); 8] = [
            (1, &[2, 0x60, 1, 0x7f, 1, 0x7f, 0x60, 3, 0x7f, 0x7f, 0x7f, 1, 0x7e]),
            (3, &[2, 0, 1]),
            (5, &[1, 0, 1]),
            (6, &[1, 0x7f, 1, 0x41, 0x80, 0x08, 0x0b]),
            (
                7,
                b"\x03\x06memory\x02\x00\x0akayo_alloc\x00\x00\x0ekayo_hook_call\x00\x01",
            ),
            (
                10,
                &[
                    2, 15, 1, 1, 0x7f, 0x23, 0, 0x22, 1, 0x20, 0, 0x6a, 0x24, 0, 0x20, 1, 0x0b,
                    31, 0, 0x20, 0, 0x41, 1, 0x46, 0x04, 0x40, 0x00, 0x0b, 0x20, 0, 0x41, 2,
                    0x46, 0x04, 0x40, 0x03, 0x40, 0x0c, 0, 0x0b, 0x0b, 0x42, 0x89, 0x80, 0x80,
                    0x80, 0x80, 0x08, 0x0b,
                ],
            ),
            (11, &[1, 0, 0x41, 0xc0, 0, 0x0b, 9, 1, 1, 1, 2, 0, 0, 0, b'4', b'2']),
            (0, &custom),
        ];
        let mut wasm = b"\0asm\x01\0\0\0".to_vec();
        for (id, body) in sections {
            wasm.push(id);
            wasm.push(u8::try_from(body.len()).expect("short section"));
            wasm.extend(body);
        }

        let core = elaborate_spec(spec).expect("spec");
        let rt = WasmHookRuntime::from_wasm_bytes(&wasm, GuestPoolConfig::default())
            .expect("wasm runtime")
            .with_tape_mode(TapeMode::FullCassette);
        let hooks: WasmHooks = BTreeMap::from([("Sensor".to_owned(), Arc::new(rt))]);
        let actions = vec![ReplayAction::invoke("sample", vec![Val::Z(7.into())])];
        let trace_actions: Vec<TraceAction<'_>> =
            actions.iter().map(ReplayAction::to_trace_action).collect();
        let recorded = MachineTraceRecorder::record(
            &core,
            "Reader",
            BTreeMap::from([("last".to_owned(), Val::Z(0.into()))]),
            &trace_actions,
            &hooks,
            NormativeLimits::DEFAULT,
        );
        let cassettes = ReplayItfMeta::extract_hook_cassettes(&hooks);
        assert_eq!(cassettes["Sensor"].calls.len(), 1);
        let meta = ReplayItfMeta::from_run(
            &core,
            "Reader",
            BTreeMap::from([("last".to_owned(), Val::Z(0.into()))]),
            None,
            NormativeLimits::DEFAULT,
            actions,
            cassettes,
        )
        .expect("meta");
        let itf = export_replay_itf_json(&recorded, &meta);
        assert_eq!(itf["states"][1]["last"], json!({ "#bigint": "42" }));

        let untaped_rt = WasmHookRuntime::from_wasm_bytes(&wasm, GuestPoolConfig::default())
            .expect("wasm runtime");
        let replay_hooks: WasmHooks = BTreeMap::from([("Sensor".to_owned(), Arc::new(untaped_rt))]);
        let replayed = replay_itf_trace(&core, &itf, Some(&replay_hooks)).expect("cassette replay");
        assert_eq!(replayed, recorded);
    }

    #[test]
    fn replay_error_wrappers_expose_error_source() {
        use std::error::Error as _;

        let lang = ReplayError::Lang(Box::new(LangError::Io {
            context: "spec.kayo".to_owned(),
            detail: "missing".to_owned(),
        }));
        assert!(lang.source().is_some(), "ReplayError::Lang must expose Error::source");

        let mismatch = Box::new(TapeMismatch {
            index: 0,
            expected: kayo_hooks::tape::TapeValue::EndOfTape,
            actual: kayo_hooks::tape::TapeValue::EndOfTape,
        });
        let hook_err = ReplayError::HookReplayMismatch {
            hook: "Sensor".to_owned(),
            mismatch,
        };
        assert!(
            hook_err.source().is_some(),
            "ReplayError::HookReplayMismatch must expose Error::source"
        );
    }
}
