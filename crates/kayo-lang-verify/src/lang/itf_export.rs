//! One-way Apalache ITF JSON trace exporter (ADR-015) and `#meta.kayo.replay` re-exports.

pub use super::itf_replay::{
    REPLAY_SCHEMA_V1, REPLAY_SCHEMA_V2, ReplayAction, ReplayError, ReplayItfMeta, decode_itf_value,
    decode_itf_variant, export_replay_itf_json, export_replay_itf_string, machine_exec_digest,
    replay_itf_trace,
};

use super::core_eval::{MachineTraceRecorder, StepTraceEntry, TraceEnd};
use super::val::{CtorStructVal, CtorVal, StepVal, Val};
use serde_json::{Map, Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

const FORMAT_DESCRIPTION: &str = "https://apalache-mc.org/docs/adr/015adr-trace.html";
const STATE_VAR: &str = "kayo::state";
const RULE_VAR: &str = "kayo::rule";
const INPUTS_VAR: &str = "kayo::inputs";
const EVENTS_VAR: &str = "kayo::events";
const INCARNATION_VAR: &str = "kayo::incarnation";
const INIT_RULE_NAME: &str = "kayo::init";
const CRASH_RULE_NAME: &str = "kayo::crash";
const ABSENT_VAR: &str = "kayo::absent";

/// Metadata describing a single incarnation (boot epoch) in a crash-DST counterexample.
#[derive(Debug, Clone, Copy)]
pub struct CrashIncarnationInput<'a> {
    /// `0` for the initial run, `1` after the first crash, `2` after the second crash.
    pub incarnation: usize,
    /// Hardware faults `(tape_name, fault_value)` applied at the start of this incarnation.
    /// Empty for incarnation `0`.
    pub crash_faults: &'a [(String, Val)],
    /// Recorded machine steps of this incarnation.
    pub trace: &'a MachineTraceRecorder,
}

/// Top-level crash metadata recorded under `#meta.kayo.crash`.
///
/// It is informational and must not enter a content digest.
#[derive(Debug, Clone, Copy)]
pub struct CrashItfMeta<'a> {
    /// Entry file of the specification, as the exporter names it.
    pub entry: &'a str,
    /// World-1 semantic digest of the specification that produced the trace.
    pub spec_world1_digest: &'a str,
    /// Name of the refinement under test.
    pub refinement: &'a str,
    /// Number of crashes in the counterexample.
    pub depth: usize,
    /// Classification of the failure.
    pub diagnosis: &'a str,
    /// Observed disagreement between the implementation and the specification.
    pub observed_mismatch: &'a str,
}

/// Exports `trace` as an ITF object with one state per recorded step.
///
/// Each tape is a variable; a machine with typestates also has `kayo::state`.
/// `kayo::events` is present in every state when any step emitted an event.
/// `#meta.kayo.end` is informational and must not enter a content digest.
#[must_use]
pub fn export_trace_to_itf_json(trace: &MachineTraceRecorder) -> Value {
    kayo_par::with_worker_stack(|| {
        let has_events = trace.steps().iter().any(|s| !s.emitted_events.is_empty());
        let mut vars: BTreeSet<&str> = BTreeSet::new();
        for step in trace.steps() {
            vars.extend(state_vars(&step.state_after).into_iter().map(|(name, _)| name));
        }
        let vars: Vec<&str> = vars
            .into_iter()
            .chain([RULE_VAR, INPUTS_VAR])
            .chain(has_events.then_some(EVENTS_VAR))
            .collect();
        let states: Vec<Value> = trace
            .steps()
            .iter()
            .map(|step| Value::Object(itf_state(step, has_events)))
            .collect();
        json!({
            "#meta": {
                "format": "ITF",
                "format-description": FORMAT_DESCRIPTION,
                "kayo": { "end": itf_end(trace.end()) },
            },
            "vars": vars,
            "states": states,
        })
    })
}

/// Exports `trace` as ITF JSON text.
///
/// # Errors
///
/// Returns the [`serde_json::Error`] of a failed serialization.
pub fn export_trace_to_itf_string(
    trace: &MachineTraceRecorder,
) -> Result<String, serde_json::Error> {
    let value = export_trace_to_itf_json(trace);
    kayo_par::with_worker_stack(|| serde_json::to_string(&value))
}

/// Exports a multi-incarnation crash counterexample as one ITF object.
///
/// Each incarnation after `0` starts with a `kayo::crash` state in place of its `kayo::init` state.
/// The `kayo::crash` state holds the variables of the first recorded state of the incarnation, and
/// its `kayo::inputs` holds one `{ tape, fault }` record per hardware fault.
/// `#meta.index` counts states across all incarnations.
///
/// Every state assigns every variable.
/// A variable that an incarnation does not have is `{ "#unserializable": "kayo::absent" }`.
/// `#meta.kayo.end` is the end of the last incarnation, or `ok` when `incarnations` is empty.
#[must_use]
pub fn export_crash_trace_to_itf_json(
    incarnations: &[CrashIncarnationInput<'_>],
    meta: &CrashItfMeta<'_>,
) -> Value {
    kayo_par::with_worker_stack(|| {
        let steps = || incarnations.iter().flat_map(|inc| inc.trace.steps());
        let has_events = steps().any(|s| !s.emitted_events.is_empty());
        let machine_vars: BTreeSet<&str> = steps()
            .flat_map(|step| state_vars(&step.state_after))
            .map(|(name, _)| name)
            .collect();
        let mut states: Vec<Value> = Vec::new();
        for inc in incarnations {
            let boundary = (inc.incarnation > 0)
                .then(|| crash_boundary_state(inc, has_events));
            let recorded = steps_after_boundary(inc)
                .iter()
                .map(|step| itf_state(step, has_events));
            for mut state in boundary.into_iter().chain(recorded) {
                state.insert("#meta".to_owned(), json!({ "index": states.len() }));
                state.insert(
                    INCARNATION_VAR.to_owned(),
                    itf_bigint(&inc.incarnation.to_string()),
                );
                for name in &machine_vars {
                    if !state.contains_key(*name) {
                        state.insert((*name).to_owned(), json!({ "#unserializable": ABSENT_VAR }));
                    }
                }
                states.push(Value::Object(state));
            }
        }
        let vars: Vec<&str> = machine_vars
            .into_iter()
            .chain([INCARNATION_VAR, RULE_VAR, INPUTS_VAR])
            .chain(has_events.then_some(EVENTS_VAR))
            .collect();
        let end = incarnations.last().map_or(&TraceEnd::Ok, |inc| inc.trace.end());
        json!({
            "#meta": {
                "format": "ITF",
                "format-description": FORMAT_DESCRIPTION,
                "kayo": {
                    "end": itf_end(end),
                    "crash": {
                        "entry": meta.entry,
                        "spec_world1_digest": meta.spec_world1_digest,
                        "refinement": meta.refinement,
                        "depth": meta.depth,
                        "diagnosis": meta.diagnosis,
                        "mismatch": meta.observed_mismatch,
                    },
                },
            },
            "vars": vars,
            "states": states,
        })
    })
}

/// Exports a multi-incarnation crash counterexample as ITF JSON text.
///
/// # Errors
///
/// Returns the [`serde_json::Error`] of a failed serialization.
pub fn export_crash_trace_to_itf_string(
    incarnations: &[CrashIncarnationInput<'_>],
    meta: &CrashItfMeta<'_>,
) -> Result<String, serde_json::Error> {
    let value = export_crash_trace_to_itf_json(incarnations, meta);
    kayo_par::with_worker_stack(|| serde_json::to_string(&value))
}

fn steps_after_boundary<'a>(inc: &CrashIncarnationInput<'a>) -> &'a [StepTraceEntry] {
    match inc.trace.steps() {
        [init, rest @ ..] if inc.incarnation > 0 && init.rule_name == INIT_RULE_NAME => rest,
        steps => steps,
    }
}

fn crash_boundary_state(inc: &CrashIncarnationInput<'_>, has_events: bool) -> Map<String, Value> {
    let mut out = Map::new();
    if let Some(reboot) = inc.trace.steps().first() {
        for (name, v) in state_vars(&reboot.state_after) {
            out.insert(name.to_owned(), itf_value(v));
        }
    }
    let faults: Vec<Value> = inc
        .crash_faults
        .iter()
        .map(|(tape, fault)| json!({ "tape": tape, "fault": itf_value(fault) }))
        .collect();
    out.insert(RULE_VAR.to_owned(), json!(CRASH_RULE_NAME));
    out.insert(INPUTS_VAR.to_owned(), Value::Array(faults));
    if has_events {
        out.insert(EVENTS_VAR.to_owned(), json!([]));
    }
    out
}

fn itf_end(end: &TraceEnd) -> Value {
    match end {
        TraceEnd::Ok => json!({ "kind": "ok" }),
        TraceEnd::Refused(reason) => json!({ "kind": "refused", "reason": reason }),
        TraceEnd::Timeout => json!({ "kind": "timeout" }),
        TraceEnd::Incomplete(reason) => json!({ "kind": "incomplete", "reason": reason }),
        TraceEnd::SoundnessFault(reason) => json!({ "kind": "soundness-fault", "reason": reason }),
    }
}

fn state_vars(state_after: &Val) -> Vec<(&str, &Val)> {
    match state_after {
        Val::Step(step) => {
            let StepVal { tapes, state, .. } = &**step;
            tapes
                .iter()
                .map(|(name, v)| (name.as_str(), v))
                .chain((*state != Val::Unit).then_some((STATE_VAR, state)))
                .collect()
        }
        other => vec![(STATE_VAR, other)],
    }
}

fn itf_state(step: &StepTraceEntry, has_events: bool) -> Map<String, Value> {
    let mut out = Map::new();
    out.insert("#meta".to_owned(), json!({ "index": step.step_index }));
    for (name, v) in state_vars(&step.state_after) {
        out.insert(name.to_owned(), itf_value(v));
    }
    out.insert(RULE_VAR.to_owned(), json!(step.rule_name));
    out.insert(INPUTS_VAR.to_owned(), itf_array(&step.inputs));
    if has_events {
        out.insert(EVENTS_VAR.to_owned(), itf_array(&step.emitted_events));
    }
    out
}

fn itf_array<'a>(values: impl IntoIterator<Item = &'a Val>) -> Value {
    Value::Array(values.into_iter().map(itf_value).collect())
}

fn itf_tuple<'a>(values: impl IntoIterator<Item = &'a Val>) -> Value {
    json!({ "#tup": itf_array(values) })
}

fn itf_record(fields: &BTreeMap<String, Val>) -> Value {
    Value::Object(
        fields
            .iter()
            .map(|(name, v)| (name.clone(), itf_value(v)))
            .collect(),
    )
}

fn itf_bigint(decimal: &str) -> Value {
    json!({ "#bigint": decimal })
}

fn itf_variant(tag: &str, value: Value) -> Value {
    let mut out = Map::new();
    out.insert("tag".to_owned(), json!(tag));
    out.insert("value".to_owned(), value);
    Value::Object(out)
}

pub(crate) fn lowercase_hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        let _ = write!(out, "{b:02x}");
    }
    out
}

/// Encodes each of `values` as [`export_trace_to_itf_json`] encodes a tape.
#[must_use]
pub fn itf_values(values: &[Val]) -> Vec<Value> {
    kayo_par::with_worker_stack(|| values.iter().map(itf_value).collect())
}

/// Encodes a single runtime [`Val`] into canonical ADR-015 ITF JSON.
#[must_use]
pub fn itf_value(value: &Val) -> Value {
    match value {
        Val::Unit => itf_tuple([]),
        Val::Bool(b) => Value::Bool(*b),
        Val::Z(n) => itf_bigint(&n.to_string()),
        Val::Int(_, n) => itf_bigint(&n.to_string()),
        Val::U256(n) => itf_bigint(&n.to_dec_string()),
        Val::F32(x) => json!({ "tag": "F32", "bits": format!("{:#010x}", x.to_bits()) }),
        Val::F64(x) => json!({ "tag": "F64", "bits": format!("{:#018x}", x.to_bits()) }),
        Val::Bytes(bytes) => itf_variant("Bytes", Value::String(lowercase_hex(bytes))),
        Val::Str(s) => json!(s.as_str()),
        Val::Some(v) => itf_variant("Some", itf_value(v)),
        Val::None => itf_variant("None", itf_tuple([])),
        Val::Ok(v) => itf_variant("Ok", itf_value(v)),
        Val::Err(v) => itf_variant("Err", itf_value(v)),
        Val::Tuple(a, b) => itf_tuple([&**a, &**b]),
        Val::List(xs) => itf_array(xs),
        Val::Map(entries) => {
            let pairs: Vec<Value> = entries.iter().map(|(k, v)| itf_array([k, v])).collect();
            json!({ "#map": pairs })
        }
        Val::Set(xs) => json!({ "#set": itf_array(xs.iter()) }),
        Val::Struct(sv) => itf_record(&sv.fields),
        Val::Ctor(cv) => {
            let CtorVal { variant, args, .. } = &**cv;
            itf_variant(
                variant,
                match args.as_slice() {
                    [arg] => itf_value(arg),
                    args => itf_tuple(args),
                },
            )
        }
        Val::CtorStruct(csv) => {
            let CtorStructVal { variant, fields, .. } = &**csv;
            itf_variant(variant, itf_record(fields))
        }
        Val::Step(step) => {
            let StepVal { machine, tapes, state, event } = &**step;
            json!({
                "machine": machine,
                "tapes": itf_record(tapes),
                "state": itf_value(state),
                "event": itf_value(event),
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::canonical::{canonicalize_val, canonicalize_val_typed};
    use crate::lang::core_eval::{NormativeLimits, TraceAction};
    use crate::lang::core_ir::IntWidth;
    use crate::lang::u256::KayoU256;
    use kayo_native_rt::{KayoF32, KayoF64, KayoInt};
    use std::sync::Arc;

    const COUNTER: &str = "machine M emits U8 {
             tapes { x: U8, }
             states { Idle, Busy { n: U8 }, }
             rule add(k: U8): Idle -> Busy { n: k } { x: v => v + k, } where { emit v; }
             rule finish: Busy { n } -> Idle { x: v => v, }
         }";

    fn int(n: i128) -> Val {
        Val::Int(IntWidth::U8, n)
    }

    fn record(
        source: &str,
        x: i128,
        actions: &[TraceAction<'_>],
        limits: NormativeLimits,
    ) -> MachineTraceRecorder {
        let program = crate::lang::elaborate_spec(source).expect("valid spec");
        MachineTraceRecorder::record(
            &program,
            "M",
            BTreeMap::from([("x".to_owned(), int(x))]),
            actions,
            &BTreeMap::new(),
            limits,
        )
    }

    fn add(k: i128) -> TraceAction<'static> {
        TraceAction::Invoke {
            rule: "add",
            args: vec![int(k)],
        }
    }

    const RESUME: TraceAction<'static> = TraceAction::Resume { handle_arms: &[] };

    fn assert_adr_015(itf: &Value) {
        assert_eq!(itf["#meta"]["format"], "ITF");
        assert_eq!(itf["#meta"]["format-description"], FORMAT_DESCRIPTION);
        let vars: BTreeSet<&str> = itf["vars"]
            .as_array()
            .expect("vars")
            .iter()
            .map(|v| v.as_str().expect("variable name"))
            .collect();
        for (i, state) in itf["states"].as_array().expect("states").iter().enumerate() {
            assert_eq!(state["#meta"], json!({ "index": i }));
            let assigned: BTreeSet<&str> = state
                .as_object()
                .expect("state object")
                .keys()
                .map(String::as_str)
                .filter(|k| *k != "#meta")
                .collect();
            assert_eq!(assigned, vars, "state {i}");
        }
    }

    #[test]
    fn multi_step_trace_exports_every_state_variable() {
        let trace = record(COUNTER, 1, &[add(2), RESUME], NormativeLimits::DEFAULT);
        let itf = export_trace_to_itf_json(&trace);
        assert_adr_015(&itf);
        assert_eq!(itf["#meta"]["kayo"]["end"], json!({ "kind": "ok" }));
        assert_eq!(
            itf["vars"],
            json!(["kayo::state", "x", "kayo::rule", "kayo::inputs", "kayo::events"])
        );
        let idle = json!({ "tag": "Idle", "value": { "#tup": [] } });
        assert_eq!(
            itf["states"],
            json!([
                {
                    "#meta": { "index": 0 },
                    "x": { "#bigint": "1" },
                    "kayo::state": idle,
                    "kayo::rule": "kayo::init",
                    "kayo::inputs": [],
                    "kayo::events": [],
                },
                {
                    "#meta": { "index": 1 },
                    "x": { "#bigint": "3" },
                    "kayo::state": { "tag": "Busy", "value": { "n": { "#bigint": "2" } } },
                    "kayo::rule": "add",
                    "kayo::inputs": [{ "#bigint": "2" }],
                    "kayo::events": [{ "#bigint": "1" }],
                },
                {
                    "#meta": { "index": 2 },
                    "x": { "#bigint": "3" },
                    "kayo::state": idle,
                    "kayo::rule": "finish",
                    "kayo::inputs": [],
                    "kayo::events": [],
                },
            ])
        );
        let text = export_trace_to_itf_string(&trace).expect("serializable");
        assert_eq!(serde_json::from_str::<Value>(&text).expect("JSON"), itf);
    }

    #[test]
    fn values_have_the_encoding_of_a_trace() {
        let trace = record(COUNTER, 1, &[add(2)], NormativeLimits::DEFAULT);
        let itf = export_trace_to_itf_json(&trace);
        assert_eq!(json!(itf_values(&[int(2)])), itf["states"][1]["kayo::inputs"]);
        let nested = Val::Some(Box::new(Val::List(vec![int(1), Val::Unit].into())));
        assert_eq!(
            itf_values(&[nested, Val::None]),
            [
                json!({ "tag": "Some", "value": [{ "#bigint": "1" }, { "#tup": [] }] }),
                json!({ "tag": "None", "value": { "#tup": [] } }),
            ]
        );
    }

    #[test]
    fn refusal_keeps_the_prior_states_and_its_reason() {
        let trace = record(
            COUNTER,
            250,
            &[add(5), RESUME, add(1), RESUME],
            NormativeLimits::DEFAULT,
        );
        let itf = export_trace_to_itf_json(&trace);
        assert_adr_015(&itf);
        assert_eq!(itf["states"].as_array().map(Vec::len), Some(3));
        assert_eq!(itf["states"][2]["kayo::rule"], "finish");
        assert_eq!(itf["states"][2]["x"], json!({ "#bigint": "255" }));
        let end = &itf["#meta"]["kayo"]["end"];
        assert_eq!(end["kind"], "refused");
        assert!(
            end["reason"].as_str().is_some_and(|r| r.contains("int-overflow")),
            "{end}"
        );
    }

    #[test]
    fn stateless_silent_trace_omits_the_state_and_event_variables() {
        let limits = NormativeLimits {
            machine_steps: 2,
            ..NormativeLimits::DEFAULT
        };
        let trace = record(
            "machine M { tapes { x: U8, } rule tick { x: v => v + 1, } }",
            0,
            &[RESUME],
            limits,
        );
        let itf = export_trace_to_itf_json(&trace);
        assert_adr_015(&itf);
        assert_eq!(itf["vars"], json!(["x", "kayo::rule", "kayo::inputs"]));
        assert_eq!(itf["states"].as_array().map(Vec::len), Some(3));
        assert_eq!(
            itf["#meta"]["kayo"]["end"],
            json!({ "kind": "incomplete", "reason": limits.fuel_exhausted_reason() })
        );
    }

    #[test]
    fn every_end_kind_is_distinct() {
        assert_eq!(itf_end(&TraceEnd::Timeout), json!({ "kind": "timeout" }));
        let reason = || "r".to_owned();
        let ends = [
            TraceEnd::Ok,
            TraceEnd::Timeout,
            TraceEnd::Refused(reason()),
            TraceEnd::Incomplete(reason()),
        ];
        let kinds: BTreeSet<String> = ends.iter().map(|e| itf_end(e).to_string()).collect();
        assert_eq!(kinds.len(), ends.len());
    }

    #[test]
    fn integers_are_exact_decimals() {
        let big = "-123456789012345678901234567890123456789012345678901234567890";
        for (value, decimal) in [
            (Val::Int(IntWidth::U64, u64::MAX.into()), "18446744073709551615"),
            (Val::Int(IntWidth::I64, i64::MIN.into()), "-9223372036854775808"),
            (Val::Z(big.parse::<KayoInt>().expect("integer")), big),
            (
                Val::U256(KayoU256::MAX),
                "115792089237316195423570985008687907853269984665640564039457584007913129639935",
            ),
        ] {
            assert_eq!(itf_value(&value), json!({ "#bigint": decimal }));
        }
    }

    #[test]
    fn floats_keep_their_bits() {
        for (x, bits) in [
            (0.0_f64, "0x0000000000000000"),
            (-0.0, "0x8000000000000000"),
            (f64::NAN, "0x7ff8000000000000"),
            (f64::INFINITY, "0x7ff0000000000000"),
            (f64::NEG_INFINITY, "0xfff0000000000000"),
        ] {
            assert_eq!(
                itf_value(&Val::F64(KayoF64::from_bits(x.to_bits()))),
                json!({ "tag": "F64", "bits": bits })
            );
        }
        for (x, bits) in [(0.0_f32, "0x00000000"), (-0.0, "0x80000000"), (1.0, "0x3f800000")] {
            assert_eq!(
                itf_value(&Val::F32(KayoF32::from_bits(x.to_bits()))),
                json!({ "tag": "F32", "bits": bits })
            );
        }
    }

    #[test]
    fn structured_values_use_the_itf_forms() {
        let one = || json!({ "#bigint": "1" });
        let two = || json!({ "#bigint": "2" });
        let ctor = |variant: &str, args| Val::ctor("E", variant, args);
        let fields = || BTreeMap::from([("a".to_owned(), int(1)), ("b".to_owned(), Val::Bool(true))]);
        for (value, expected) in [
            (Val::Unit, json!({ "#tup": [] })),
            (Val::str("0a"), json!("0a")),
            (
                Val::Bytes(Arc::new(vec![0x00, 0x0a, 0xff])),
                json!({ "tag": "Bytes", "value": "000aff" }),
            ),
            (Val::List(vec![int(2), int(1)].into()), json!([two(), one()])),
            (
                Val::Tuple(Box::new(int(1)), Box::new(Val::str("s"))),
                json!({ "#tup": [one(), "s"] }),
            ),
            (
                Val::set(BTreeSet::from([int(2), int(1)])),
                json!({ "#set": [one(), two()] }),
            ),
            (
                Val::Map(Arc::new(BTreeMap::from([
                    (int(1), Val::str("x")),
                    (int(2), Val::str("y")),
                ]))),
                json!({ "#map": [[one(), "x"], [two(), "y"]] }),
            ),
            (Val::structure("S", fields()), json!({ "a": one(), "b": true })),
            (ctor("A", vec![]), json!({ "tag": "A", "value": { "#tup": [] } })),
            (ctor("B", vec![int(1)]), json!({ "tag": "B", "value": one() })),
            (
                ctor("C", vec![int(1), int(2)]),
                json!({ "tag": "C", "value": { "#tup": [one(), two()] } }),
            ),
            (
                Val::ctor_struct("E", "D", fields()),
                json!({ "tag": "D", "value": { "a": one(), "b": true } }),
            ),
            (Val::Some(Box::new(int(1))), json!({ "tag": "Some", "value": one() })),
            (Val::None, json!({ "tag": "None", "value": { "#tup": [] } })),
            (Val::Ok(Box::new(int(1))), json!({ "tag": "Ok", "value": one() })),
            (Val::Err(Box::new(int(2))), json!({ "tag": "Err", "value": two() })),
        ] {
            assert_eq!(itf_value(&value), expected, "{value:?}");
        }
    }

    const STATELESS: &str = "machine M { tapes { x: U8, } rule tick(k: U8) { x: v => v + k, } }";

    const CRASH_META: CrashItfMeta<'static> = CrashItfMeta {
        entry: "spec/disk.kayo",
        spec_world1_digest: "0123abcd",
        refinement: "DiskRefinesLog",
        depth: 1,
        diagnosis: "lost-write",
        observed_mismatch: "expected 3, observed 1",
    };

    fn incarnation<'a>(
        incarnation: usize,
        crash_faults: &'a [(String, Val)],
        trace: &'a MachineTraceRecorder,
    ) -> CrashIncarnationInput<'a> {
        CrashIncarnationInput {
            incarnation,
            crash_faults,
            trace,
        }
    }

    fn column(itf: &Value, var: &str) -> Vec<Value> {
        let states = itf["states"].as_array().expect("states");
        states.iter().map(|s| s[var].clone()).collect()
    }

    fn assert_itf_value(value: &Value) {
        match value {
            Value::Bool(_) | Value::String(_) => {}
            Value::Array(items) => items.iter().for_each(assert_itf_value),
            Value::Object(fields) => {
                let Some(tag) = fields.keys().find(|k| k.starts_with('#')) else {
                    return fields.values().for_each(assert_itf_value);
                };
                assert_eq!(fields.len(), 1, "{value}");
                let inner = &fields[tag];
                match tag.as_str() {
                    "#bigint" => {
                        let text = inner.as_str().expect("decimal string");
                        assert!(text.parse::<KayoInt>().is_ok(), "{value}");
                    }
                    "#unserializable" => assert!(inner.is_string(), "{value}"),
                    "#tup" | "#set" => {
                        inner.as_array().expect("elements").iter().for_each(assert_itf_value);
                    }
                    "#map" => {
                        for pair in inner.as_array().expect("pairs") {
                            assert_eq!(pair.as_array().map(Vec::len), Some(2), "{value}");
                            assert_itf_value(pair);
                        }
                    }
                    _ => panic!("unknown ITF form {value}"),
                }
            }
            Value::Null | Value::Number(_) => panic!("not an ITF value: {value}"),
        }
    }

    fn assert_crash_adr_015(
        itf: &Value,
        incarnations: &[CrashIncarnationInput<'_>],
        meta: &CrashItfMeta<'_>,
    ) {
        assert_adr_015(itf);
        for state in itf["states"].as_array().expect("states") {
            let vars = state.as_object().expect("state object");
            vars.iter()
                .filter(|(k, _)| *k != "#meta")
                .for_each(|(_, v)| assert_itf_value(v));
        }
        assert_eq!(
            itf["#meta"]["kayo"]["crash"],
            json!({
                "entry": meta.entry,
                "spec_world1_digest": meta.spec_world1_digest,
                "refinement": meta.refinement,
                "depth": meta.depth,
                "diagnosis": meta.diagnosis,
                "mismatch": meta.observed_mismatch,
            })
        );
        let mut rules = Vec::new();
        let mut epochs = Vec::new();
        for inc in incarnations {
            let mut names: Vec<&str> =
                inc.trace.steps().iter().map(|s| s.rule_name.as_str()).collect();
            if inc.incarnation > 0 {
                names.splice(..names.len().min(1), ["kayo::crash"]);
            }
            for name in names {
                rules.push(json!(name));
                epochs.push(json!({ "#bigint": inc.incarnation.to_string() }));
            }
        }
        assert_eq!(column(itf, "kayo::rule"), rules);
        assert_eq!(column(itf, "kayo::incarnation"), epochs);
    }

    #[test]
    fn depth_1_crash_trace_marks_the_boundary_with_the_reboot_state() {
        let before = record(COUNTER, 1, &[add(2)], NormativeLimits::DEFAULT);
        let after = record(COUNTER, 1, &[add(4)], NormativeLimits::DEFAULT);
        let faults = [
            ("x".to_owned(), int(1)),
            ("log".to_owned(), Val::Some(Box::new(Val::List(vec![int(7)].into())))),
        ];
        let incarnations = [incarnation(0, &[], &before), incarnation(1, &faults, &after)];
        let itf = export_crash_trace_to_itf_json(&incarnations, &CRASH_META);
        assert_crash_adr_015(&itf, &incarnations, &CRASH_META);
        assert_eq!(itf["#meta"]["kayo"]["end"], json!({ "kind": "ok" }));
        assert_eq!(
            itf["vars"],
            json!([
                "kayo::state",
                "x",
                "kayo::incarnation",
                "kayo::rule",
                "kayo::inputs",
                "kayo::events",
            ])
        );
        let states = itf["states"].as_array().expect("states");
        assert_eq!(states.len(), 4);
        assert_eq!(
            column(&itf, "kayo::rule"),
            [json!("kayo::init"), json!("add"), json!("kayo::crash"), json!("add")]
        );
        assert_eq!(
            states[2],
            json!({
                "#meta": { "index": 2 },
                "x": { "#bigint": "1" },
                "kayo::state": { "tag": "Idle", "value": { "#tup": [] } },
                "kayo::incarnation": { "#bigint": "1" },
                "kayo::rule": "kayo::crash",
                "kayo::inputs": [
                    { "tape": "x", "fault": { "#bigint": "1" } },
                    { "tape": "log", "fault": { "tag": "Some", "value": [{ "#bigint": "7" }] } },
                ],
                "kayo::events": [],
            })
        );
        assert_eq!(states[3]["x"], json!({ "#bigint": "5" }));
        let text = export_crash_trace_to_itf_string(&incarnations, &CRASH_META).expect("JSON text");
        assert_eq!(serde_json::from_str::<Value>(&text).expect("JSON"), itf);
    }

    #[test]
    fn depth_2_crash_trace_reports_the_end_of_the_last_incarnation() {
        let first = record(COUNTER, 1, &[add(2), RESUME], NormativeLimits::DEFAULT);
        let second = record(COUNTER, 3, &[], NormativeLimits::DEFAULT);
        let third = record(COUNTER, 250, &[add(5), RESUME, add(1)], NormativeLimits::DEFAULT);
        let faults = [("x".to_owned(), int(3))];
        let incarnations = [
            incarnation(0, &[], &first),
            incarnation(1, &faults, &second),
            incarnation(2, &[], &third),
        ];
        let meta = CrashItfMeta { depth: 2, ..CRASH_META };
        let itf = export_crash_trace_to_itf_json(&incarnations, &meta);
        assert_crash_adr_015(&itf, &incarnations, &meta);
        assert_eq!(itf["states"].as_array().map(Vec::len), Some(7));
        assert_eq!(itf["states"][3]["kayo::rule"], "kayo::crash");
        assert_eq!(itf["states"][3]["x"], json!({ "#bigint": "3" }));
        assert_eq!(itf["states"][4]["kayo::rule"], "kayo::crash");
        assert_eq!(itf["states"][4]["kayo::inputs"], json!([]));
        assert_eq!(itf["states"][4]["x"], json!({ "#bigint": "250" }));
        assert_eq!(itf["#meta"]["kayo"]["end"]["kind"], "refused");
    }

    #[test]
    fn crash_trace_fills_variables_that_an_incarnation_does_not_have() {
        let stateful = record(COUNTER, 1, &[add(2)], NormativeLimits::DEFAULT);
        let tick = TraceAction::Invoke {
            rule: "tick",
            args: vec![int(1)],
        };
        let stateless = record(STATELESS, 4, &[tick], NormativeLimits::DEFAULT);
        let unbooted = record("machine N { tapes { y: U8, } }", 0, &[], NormativeLimits::DEFAULT);
        assert!(unbooted.steps().is_empty());
        let incarnations = [
            incarnation(0, &[], &stateful),
            incarnation(1, &[], &stateless),
            incarnation(2, &[], &unbooted),
        ];
        let itf = export_crash_trace_to_itf_json(&incarnations, &CRASH_META);
        assert_crash_adr_015(&itf, &incarnations, &CRASH_META);
        let absent = json!({ "#unserializable": "kayo::absent" });
        let states = itf["states"].as_array().expect("states");
        assert_eq!(states.len(), 5);
        for (i, state) in states.iter().enumerate() {
            assert_eq!(state["kayo::state"] == absent, i >= 2, "state {i}");
            assert_eq!(state["x"] == absent, i == 4, "state {i}");
        }
    }

    #[test]
    fn silent_and_empty_crash_traces_omit_the_event_variable() {
        let silent = record(STATELESS, 0, &[], NormativeLimits::DEFAULT);
        let incarnations = [incarnation(0, &[], &silent), incarnation(1, &[], &silent)];
        let itf = export_crash_trace_to_itf_json(&incarnations, &CRASH_META);
        assert_crash_adr_015(&itf, &incarnations, &CRASH_META);
        assert_eq!(
            itf["vars"],
            json!(["x", "kayo::incarnation", "kayo::rule", "kayo::inputs"])
        );

        let empty = export_crash_trace_to_itf_json(&[], &CRASH_META);
        assert_crash_adr_015(&empty, &[], &CRASH_META);
        assert_eq!(empty["states"], json!([]));
        assert_eq!(empty["#meta"]["kayo"]["end"], json!({ "kind": "ok" }));
    }

    #[test]
    fn recorded_step_has_the_frozen_canonical_bytes() {
        let trace = record(COUNTER, 1, &[add(2)], NormativeLimits::DEFAULT);
        let step = &trace.steps()[1].state_after;
        assert_eq!(
            canonicalize_val(step),
            "step(M, state=ctor_struct(M::Busy{n: int(2)}), tapes={x: int(3)}, event=some(int(1)))"
        );
        assert_eq!(
            canonicalize_val_typed(step),
            "step(M, state=ctor_struct(M::Busy{n: u8(2)}), tapes={x: u8(3)}, event=some(u8(1)))"
        );
    }

    #[test]
    fn reexports_replay_schema_v1_and_v2() {
        assert_eq!(REPLAY_SCHEMA_V1, "kayo-replay/1");
        assert_eq!(REPLAY_SCHEMA_V2, "kayo-replay/2");
    }
}
