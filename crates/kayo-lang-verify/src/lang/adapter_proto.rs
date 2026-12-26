#![forbid(unsafe_code)]
//! `kayo-adapter/1`: JSON-lines protocol between Kayo and an external implementation.
//!
//! The host sends every payload through `echo` before it steps the adapter.
//! A payload that does not return structurally equal blames the adapter, and no step runs.

use super::compare::{CanonicalOutcome, CompareLeg, evaluate_leg};
use super::core_eval::{MachineTraceRecorder, TraceEnd};
use super::itf_export::export_trace_to_itf_json;
use kayo_verify::{Judged, VerdictKind};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::io::{self, BufRead, Write};

/// Protocol tag carried by every frame.
pub const KAYO_ADAPTER_PROTOCOL: &str = "kayo-adapter/1";

/// Maximum byte length of a single JSON-lines request or response frame.
pub const MAX_ADAPTER_LINE_BYTES: usize = 64 * 1024 * 1024;

/// Request frame.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AdapterRequest {
    /// Must equal [`KAYO_ADAPTER_PROTOCOL`].
    pub protocol: String,
    /// Request number, repeated in the response.
    pub id: u64,
    /// Requested operation.
    #[serde(flatten)]
    pub op: AdapterOp,
}

impl AdapterRequest {
    /// Creates a request of the current protocol version.
    #[must_use]
    pub fn new(id: u64, op: AdapterOp) -> Self {
        Self {
            protocol: KAYO_ADAPTER_PROTOCOL.to_owned(),
            id,
            op,
        }
    }
}

/// Operation of an [`AdapterRequest`].
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "kebab-case", deny_unknown_fields)]
pub enum AdapterOp {
    /// Decode the payload into the internal representation and encode it back.
    Echo {
        /// Payload to round-trip.
        payload: EchoPayload,
    },
    /// Start `session_id` from `state`, replacing an existing session of that name.
    Init {
        /// Session name.
        session_id: String,
        /// Initial state.
        state: Value,
    },
    /// Apply one action to a session.
    Step {
        /// Session name.
        session_id: String,
        /// Rule to apply.
        rule: String,
        /// Rule arguments.
        inputs: Vec<Value>,
    },
    /// Evaluate a whole program.
    Run {
        /// Case identifier.
        case: String,
        /// `.kayo` source text.
        input: String,
    },
}

/// One value that crosses the protocol boundary.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "kebab-case", deny_unknown_fields)]
pub enum EchoPayload {
    /// Machine state.
    State {
        /// Encoded state.
        state: Value,
    },
    /// Rule application.
    Action(ActionPayload),
    /// Emitted event.
    Event {
        /// Encoded event.
        event: Value,
    },
}

/// Rule application.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ActionPayload {
    /// Rule name.
    pub rule: String,
    /// Rule arguments.
    pub inputs: Vec<Value>,
}

/// Response frame.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AdapterResponse {
    /// Must equal [`KAYO_ADAPTER_PROTOCOL`].
    pub protocol: String,
    /// Number of the answered request.
    pub id: u64,
    /// Answer.
    #[serde(flatten)]
    pub reply: AdapterReply,
}

/// Answer of an [`AdapterResponse`].
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "kebab-case", deny_unknown_fields)]
pub enum AdapterReply {
    /// Answer to `echo`.
    Echoed {
        /// Payload encoded from the internal representation.
        payload: EchoPayload,
    },
    /// Answer to `init`.
    Ready {
        /// Session name.
        session_id: String,
        /// Initial state encoded from the internal representation.
        state: Value,
    },
    /// Answer to `step`.
    Stepped {
        /// Session name.
        session_id: String,
        /// State after the step; a step that did not complete keeps the state before it.
        state: Value,
        /// Events the step emitted.
        events: Vec<Value>,
        /// How the step ended.
        outcome: StepOutcome,
    },
    /// Completed `run`.
    Ok {
        /// Projected value (`{"Text": ...}`).
        value: Value,
        /// BLAKE3 hex digest of the projected text.
        output_digest: String,
    },
    /// `run` without a result.
    Incomplete {
        /// Reason.
        message: String,
    },
    /// The request failed.
    Error {
        /// Diagnostic message.
        message: String,
    },
}

/// How one step ended.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
pub enum StepOutcome {
    /// The rule was applied.
    Stepped,
    /// The rule was refused.
    Refused {
        /// Refusal code.
        code: String,
    },
    /// The step was not evaluated.
    Incomplete {
        /// Reason.
        reason: String,
    },
}

/// Observable result of one step.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StepObservation {
    /// State after the step.
    pub state: Value,
    /// Events the step emitted.
    pub events: Vec<Value>,
    /// How the step ended.
    pub outcome: StepOutcome,
}

impl StepObservation {
    /// Whether the step ended in a new state or a refusal.
    #[must_use]
    pub const fn is_completed(&self) -> bool {
        !matches!(self.outcome, StepOutcome::Incomplete { .. })
    }
}

/// Events and outcome of [`StepAdapter::step`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StepEffect<E> {
    /// Emitted events.
    pub events: Vec<E>,
    /// How the step ended.
    pub outcome: StepOutcome,
}

/// Implementation of an adapter over its own internal types.
///
/// [`AdapterServer`] derives `echo` from the `decode_*` and `encode_*` methods that `init` and
/// `step` also use, so a lossy codec cannot pass `echo` with a separate code path.
pub trait StepAdapter {
    /// Internal state.
    type State: Clone;
    /// Internal rule application.
    type Action;
    /// Internal event.
    type Event;

    /// Decodes a state.
    ///
    /// # Errors
    /// Returns a message when `state` has no internal representation.
    fn decode_state(&self, state: &Value) -> Result<Self::State, String>;

    /// Encodes a state.
    ///
    /// # Errors
    /// Returns a message when `state` has no JSON form.
    fn encode_state(&self, state: &Self::State) -> Result<Value, String>;

    /// Decodes a rule application.
    ///
    /// # Errors
    /// Returns a message when `action` has no internal representation.
    fn decode_action(&self, action: &ActionPayload) -> Result<Self::Action, String>;

    /// Encodes a rule application.
    ///
    /// # Errors
    /// Returns a message when `action` has no JSON form.
    fn encode_action(&self, action: &Self::Action) -> Result<ActionPayload, String>;

    /// Decodes an event.
    ///
    /// # Errors
    /// Returns a message when `event` has no internal representation.
    fn decode_event(&self, event: &Value) -> Result<Self::Event, String>;

    /// Encodes an event.
    ///
    /// # Errors
    /// Returns a message when `event` has no JSON form.
    fn encode_event(&self, event: &Self::Event) -> Result<Value, String>;

    /// Applies `action` to `state`. Changes to `state` are kept only for [`StepOutcome::Stepped`].
    ///
    /// # Errors
    /// Returns a message when the adapter itself failed.
    fn step(
        &mut self,
        state: &mut Self::State,
        action: &Self::Action,
    ) -> Result<StepEffect<Self::Event>, String>;

    /// Evaluates a whole program.
    fn run(&mut self, _case: &str, _input: &str) -> CanonicalOutcome {
        CanonicalOutcome::Incomplete {
            reason: "adapter does not support `run`".to_owned(),
        }
    }
}

/// Endpoint that answers protocol requests.
pub trait AdapterEndpoint {
    /// Answers one request.
    fn handle(&mut self, request: &AdapterRequest) -> AdapterResponse;
}

/// Protocol endpoint and session store of a [`StepAdapter`].
pub struct AdapterServer<A: StepAdapter> {
    adapter: A,
    sessions: BTreeMap<String, A::State>,
}

impl<A: StepAdapter> AdapterServer<A> {
    /// Serves `adapter` without open sessions.
    pub const fn new(adapter: A) -> Self {
        Self {
            adapter,
            sessions: BTreeMap::new(),
        }
    }

    fn echo(&self, payload: &EchoPayload) -> Result<EchoPayload, String> {
        let a = &self.adapter;
        Ok(match payload {
            EchoPayload::State { state } => EchoPayload::State {
                state: a.encode_state(&a.decode_state(state)?)?,
            },
            EchoPayload::Action(action) => {
                EchoPayload::Action(a.encode_action(&a.decode_action(action)?)?)
            }
            EchoPayload::Event { event } => EchoPayload::Event {
                event: a.encode_event(&a.decode_event(event)?)?,
            },
        })
    }

    fn step(&mut self, session_id: &str, action: &ActionPayload) -> Result<AdapterReply, String> {
        let current = self
            .sessions
            .get_mut(session_id)
            .ok_or_else(|| format!("unknown session `{session_id}`"))?;
        let action = self.adapter.decode_action(action)?;
        let mut next = current.clone();
        let effect = self.adapter.step(&mut next, &action)?;
        let events = effect
            .events
            .iter()
            .map(|e| self.adapter.encode_event(e))
            .collect::<Result<_, _>>()?;
        if effect.outcome == StepOutcome::Stepped {
            *current = next;
        }
        Ok(AdapterReply::Stepped {
            session_id: session_id.to_owned(),
            state: self.adapter.encode_state(current)?,
            events,
            outcome: effect.outcome,
        })
    }

    fn reply(&mut self, op: &AdapterOp) -> Result<AdapterReply, String> {
        match op {
            AdapterOp::Echo { payload } => Ok(AdapterReply::Echoed {
                payload: self.echo(payload)?,
            }),
            AdapterOp::Init { session_id, state } => {
                let internal = self.adapter.decode_state(state)?;
                let state = self.adapter.encode_state(&internal)?;
                self.sessions.insert(session_id.clone(), internal);
                Ok(AdapterReply::Ready {
                    session_id: session_id.clone(),
                    state,
                })
            }
            AdapterOp::Step {
                session_id,
                rule,
                inputs,
            } => self.step(
                session_id,
                &ActionPayload {
                    rule: rule.clone(),
                    inputs: inputs.clone(),
                },
            ),
            AdapterOp::Run { case, input } => Ok(run_reply(self.adapter.run(case, input))),
        }
    }
}

impl<A: StepAdapter> AdapterEndpoint for AdapterServer<A> {
    fn handle(&mut self, request: &AdapterRequest) -> AdapterResponse {
        let reply = check_protocol(&request.protocol)
            .and_then(|()| self.reply(&request.op))
            .unwrap_or_else(|message| AdapterReply::Error { message });
        AdapterResponse {
            protocol: KAYO_ADAPTER_PROTOCOL.to_owned(),
            id: request.id,
            reply,
        }
    }
}

fn check_protocol(protocol: &str) -> Result<(), String> {
    if protocol == KAYO_ADAPTER_PROTOCOL {
        Ok(())
    } else {
        Err(format!(
            "unsupported protocol `{protocol}` (expected `{KAYO_ADAPTER_PROTOCOL}`)"
        ))
    }
}

fn run_reply(outcome: CanonicalOutcome) -> AdapterReply {
    let ok = |text: String| AdapterReply::Ok {
        output_digest: blake3::hash(text.as_bytes()).to_hex().to_string(),
        value: serde_json::json!({ "Text": text }),
    };
    match outcome {
        CanonicalOutcome::Finished { value } => ok(format!("finished:{value}")),
        CanonicalOutcome::Refused { code, .. } => ok(format!("refused:{code}")),
        CanonicalOutcome::NotRun { reason } => AdapterReply::Incomplete {
            message: format!("NOT RUN: {reason}"),
        },
        CanonicalOutcome::Incomplete { reason } => AdapterReply::Incomplete { message: reason },
        CanonicalOutcome::NotApplicable => AdapterReply::Incomplete {
            message: "not-applicable".to_owned(),
        },
        CanonicalOutcome::Error { message } => AdapterReply::Error { message },
        CanonicalOutcome::SoundnessFault { reason } => AdapterReply::Error {
            message: format!("soundness fault: {reason}"),
        },
    }
}

/// `run` request of a Kayo leg. Frames of every other operation fail to deserialize.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "AdapterRequest", into = "AdapterRequest")]
pub struct AdapterFrameRequest {
    /// Must equal [`KAYO_ADAPTER_PROTOCOL`].
    pub protocol: String,
    /// Request number, repeated in the response.
    pub id: u64,
    /// Case identifier.
    pub case: String,
    /// `.kayo` source text.
    pub input: String,
}

impl TryFrom<AdapterRequest> for AdapterFrameRequest {
    type Error = String;

    fn try_from(request: AdapterRequest) -> Result<Self, String> {
        let AdapterOp::Run { case, input } = request.op else {
            return Err("a Kayo leg serves only `run`".to_owned());
        };
        Ok(Self {
            protocol: request.protocol,
            id: request.id,
            case,
            input,
        })
    }
}

impl From<AdapterFrameRequest> for AdapterRequest {
    fn from(request: AdapterFrameRequest) -> Self {
        Self {
            protocol: request.protocol,
            id: request.id,
            op: AdapterOp::Run {
                case: request.case,
                input: request.input,
            },
        }
    }
}

/// `run` response of a Kayo leg; its JSON form is an [`AdapterResponse`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AdapterFrameResponse {
    /// Always [`KAYO_ADAPTER_PROTOCOL`].
    pub protocol: String,
    /// Number of the answered request.
    pub id: u64,
    /// `"ok"`, `"incomplete"`, or `"error"`.
    pub status: String,
    /// Projected value (`{"Text": ...}`) when `status == "ok"`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub value: Option<Value>,
    /// BLAKE3 hex digest of the projected text.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub output_digest: Option<String>,
    /// Diagnostic message on `incomplete` or `error`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub message: Option<String>,
}

/// Answers one `run` request with `leg`.
#[must_use]
pub fn handle_adapter_request(leg: CompareLeg, req: &AdapterFrameRequest) -> AdapterFrameResponse {
    let reply = match check_protocol(&req.protocol) {
        Ok(()) => run_reply(evaluate_leg(leg, &req.input)),
        Err(message) => AdapterReply::Error { message },
    };
    let (status, value, output_digest, message) = match reply {
        AdapterReply::Ok {
            value,
            output_digest,
        } => ("ok", Some(value), Some(output_digest), None),
        AdapterReply::Incomplete { message } => ("incomplete", None, None, Some(message)),
        AdapterReply::Error { message } => ("error", None, None, Some(message)),
        other => (
            "error",
            None,
            None,
            Some(format!("`run` produced {}", reply_name(&other))),
        ),
    };
    AdapterFrameResponse {
        protocol: KAYO_ADAPTER_PROTOCOL.to_owned(),
        id: req.id,
        status: status.to_owned(),
        value,
        output_digest,
        message,
    }
}

const fn reply_name(reply: &AdapterReply) -> &'static str {
    match reply {
        AdapterReply::Echoed { .. } => "echoed",
        AdapterReply::Ready { .. } => "ready",
        AdapterReply::Stepped { .. } => "stepped",
        AdapterReply::Ok { .. } => "ok",
        AdapterReply::Incomplete { .. } => "incomplete",
        AdapterReply::Error { .. } => "error",
    }
}

/// Answers JSON-lines requests from `reader` until it ends. Blank lines are skipped, and a line
/// that is not a request gets an `error` response.
///
/// # Errors
/// Returns the [`io::Error`] of a failed read or write.
pub fn serve_jsonl(
    endpoint: &mut dyn AdapterEndpoint,
    mut reader: impl BufRead,
    mut writer: impl Write,
) -> io::Result<()> {
    let mut raw = Vec::new();
    loop {
        match kayo_process::read_bounded_line(&mut reader, &mut raw, MAX_ADAPTER_LINE_BYTES)? {
            kayo_process::BoundedLineOutcome::Eof => break,
            kayo_process::BoundedLineOutcome::TooLong => {
                let response = AdapterResponse {
                    protocol: KAYO_ADAPTER_PROTOCOL.to_owned(),
                    id: 0,
                    reply: AdapterReply::Error {
                        message: format!(
                            "invalid request: line exceeds maximum {MAX_ADAPTER_LINE_BYTES} bytes"
                        ),
                    },
                };
                write_line(&mut writer, &response)?;
                continue;
            }
            kayo_process::BoundedLineOutcome::Ok => {}
        }
        let Ok(line) = std::str::from_utf8(&raw) else {
            let response = AdapterResponse {
                protocol: KAYO_ADAPTER_PROTOCOL.to_owned(),
                id: 0,
                reply: AdapterReply::Error {
                    message: "invalid request: non-UTF-8 input".to_owned(),
                },
            };
            write_line(&mut writer, &response)?;
            continue;
        };
        if line.trim().is_empty() {
            continue;
        }
        let response = match serde_json::from_str::<AdapterRequest>(line) {
            Ok(request) => endpoint.handle(&request),
            Err(e) => AdapterResponse {
                protocol: KAYO_ADAPTER_PROTOCOL.to_owned(),
                id: serde_json::from_str::<Value>(line)
                    .ok()
                    .and_then(|v| v.get("id")?.as_u64())
                    .unwrap_or(0),
                reply: AdapterReply::Error {
                    message: format!("invalid request: {e}"),
                },
            },
        };
        write_line(&mut writer, &response)?;
    }
    Ok(())
}

fn write_line(writer: &mut impl Write, frame: &impl Serialize) -> io::Result<()> {
    let mut line = serde_json::to_vec(frame)?;
    line.push(b'\n');
    writer.write_all(&line)?;
    writer.flush()
}

/// Host connection to an adapter.
pub trait AdapterTransport {
    /// Sends `request` and returns its response.
    ///
    /// # Errors
    /// Returns a message when no well-formed response arrived.
    fn call(&mut self, request: &AdapterRequest) -> Result<AdapterResponse, String>;
}

/// Transport to an endpoint in this process.
pub struct InProcessTransport<'a>(pub &'a mut dyn AdapterEndpoint);

impl AdapterTransport for InProcessTransport<'_> {
    fn call(&mut self, request: &AdapterRequest) -> Result<AdapterResponse, String> {
        Ok(self.0.handle(request))
    }
}

/// Transport over the pipes of an adapter process. The owner of the process sets its deadline.
pub struct JsonlTransport<R, W> {
    reader: R,
    writer: W,
}

impl<R: BufRead, W: Write> JsonlTransport<R, W> {
    /// Reads responses from `reader` and writes requests to `writer`.
    pub const fn new(reader: R, writer: W) -> Self {
        Self { reader, writer }
    }
}

impl<R: BufRead, W: Write> AdapterTransport for JsonlTransport<R, W> {
    fn call(&mut self, request: &AdapterRequest) -> Result<AdapterResponse, String> {
        write_line(&mut self.writer, request).map_err(|e| format!("write request: {e}"))?;
        let mut line = String::new();
        let read = kayo_process::read_bounded_utf8_line(
            &mut self.reader,
            &mut line,
            MAX_ADAPTER_LINE_BYTES,
        )
        .map_err(|e| format!("read response: {e}"))?;
        if read == 0 {
            return Err("adapter closed its output".to_owned());
        }
        serde_json::from_str(&line).map_err(|e| format!("invalid response: {e}"))
    }
}

/// One line of an adapter log.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AdapterLogEntry {
    /// Request the host sent.
    pub request: AdapterRequest,
    /// Response of the adapter.
    pub response: AdapterResponse,
}

/// Transport that writes an [`AdapterLogEntry`] line for every answered request.
pub struct RecordingTransport<T, W> {
    inner: T,
    log: W,
}

impl<T: AdapterTransport, W: Write> RecordingTransport<T, W> {
    /// Records the traffic of `inner` in `log`.
    pub const fn new(inner: T, log: W) -> Self {
        Self { inner, log }
    }
}

impl<T: AdapterTransport, W: Write> AdapterTransport for RecordingTransport<T, W> {
    fn call(&mut self, request: &AdapterRequest) -> Result<AdapterResponse, String> {
        let entry = AdapterLogEntry {
            request: request.clone(),
            response: self.inner.call(request)?,
        };
        write_line(&mut self.log, &entry).map_err(|e| format!("write log: {e}"))?;
        Ok(entry.response)
    }
}

struct LogTransport {
    entries: VecDeque<AdapterLogEntry>,
}

impl LogTransport {
    fn parse(log: &str) -> Result<Self, String> {
        let entries = log
            .lines()
            .enumerate()
            .filter(|(_, line)| !line.trim().is_empty())
            .map(|(i, line)| {
                serde_json::from_str(line).map_err(|e| format!("log line {}: {e}", i + 1))
            })
            .collect::<Result<_, _>>()?;
        Ok(Self { entries })
    }
}

impl AdapterTransport for LogTransport {
    fn call(&mut self, request: &AdapterRequest) -> Result<AdapterResponse, String> {
        let entry = self
            .entries
            .pop_front()
            .ok_or_else(|| format!("log has no answer to request {}", request.id))?;
        if entry.request != *request {
            return Err(format!(
                "log records a different request in place of request {}",
                request.id
            ));
        }
        Ok(entry.response)
    }
}

/// Subject responsible for a difference.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Blame {
    /// The adapter lost or changed data, or broke the protocol.
    Adapter,
    /// Kayo legs disagree on the same specification.
    Kayo,
    /// The external implementation differs from the ruling.
    Impl,
    /// The specification differs from the ruling.
    Spec,
}

/// Observations of one step, listed without preference.
#[derive(Debug, Clone, Default, PartialEq, Serialize, Deserialize)]
pub struct StepEvidence {
    /// Observation of each Kayo leg.
    pub kayo: BTreeMap<CompareLeg, StepObservation>,
    /// Observation of the external implementation.
    pub external: Option<StepObservation>,
    /// Expectation argued from the language text.
    pub ruling: Option<StepObservation>,
}

/// Result of [`run_differential`] and [`replay_adapter_log`].
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "kebab-case")]
pub enum Finding {
    /// Every step agrees.
    Agree {
        /// Number of compared steps.
        steps: usize,
    },
    /// One subject is responsible.
    Blamed {
        /// Responsible subject.
        blame: Blame,
        /// Step index, absent when no step ran.
        step: Option<usize>,
        /// Observed fact that decides the blame.
        rationale: String,
        /// Observations of the step.
        evidence: Box<StepEvidence>,
    },
    /// Subjects differ and the evidence does not name one of them.
    Undetermined {
        /// Subjects that may be responsible.
        candidates: Vec<Blame>,
        /// Step index.
        step: usize,
        /// Missing evidence.
        rationale: String,
        /// Observations of the step.
        evidence: Box<StepEvidence>,
    },
    /// A step has too few completed observations to compare.
    Inconclusive {
        /// Step index, absent when the case has no steps.
        step: Option<usize>,
        /// Reason.
        reason: String,
    },
}

impl Finding {
    /// Blamed subject, if the evidence names one.
    #[must_use]
    pub const fn blame(&self) -> Option<Blame> {
        match self {
            Self::Blamed { blame, .. } => Some(*blame),
            _ => None,
        }
    }

    fn adapter(step: Option<usize>, rationale: impl Into<String>) -> Self {
        Self::Blamed {
            blame: Blame::Adapter,
            step,
            rationale: rationale.into(),
            evidence: Box::default(),
        }
    }
}

impl Judged for Finding {
    fn verdict_kind(&self) -> VerdictKind {
        match self {
            Self::Agree { .. } => VerdictKind::Pass,
            Self::Blamed {
                blame: Blame::Adapter,
                ..
            } => VerdictKind::ToolError,
            Self::Blamed { .. } | Self::Undetermined { .. } => VerdictKind::Fail,
            Self::Inconclusive { .. } => VerdictKind::Inconclusive,
        }
    }
}

/// Actions to step, with the observations to compare the adapter against.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct DifferentialCase {
    /// Case identifier, used as the session name.
    pub case: String,
    /// Initial state.
    pub init: Value,
    /// Actions in execution order.
    pub actions: Vec<ActionPayload>,
    /// Observations of each Kayo leg, indexed by step.
    pub kayo: BTreeMap<CompareLeg, Vec<StepObservation>>,
    /// Expectations argued from the language text, keyed by step.
    pub rulings: BTreeMap<usize, StepObservation>,
    /// Additional payloads for the echo check, such as fields that hold non-default values.
    pub echo_probes: Vec<EchoPayload>,
}

impl DifferentialCase {
    /// Builds a case from a recorded `core-eval` run. Values use the ITF encoding of
    /// [`export_trace_to_itf_json`].
    ///
    /// # Errors
    /// Returns a message when the run did not complete every action.
    pub fn from_trace(case: &str, trace: &MachineTraceRecorder) -> Result<Self, String> {
        if *trace.end() != TraceEnd::Ok {
            return Err(format!("trace of `{case}` ended early: {:?}", trace.end()));
        }
        let mut itf = export_trace_to_itf_json(trace);
        let Some(Value::Array(states)) = itf.get_mut("states").map(Value::take) else {
            return Err("ITF trace has no `states`".to_owned());
        };
        let mut recorded = states.into_iter().map(split_itf_state);
        let (_, init) = recorded
            .next()
            .ok_or_else(|| format!("trace of `{case}` has no initial state"))??;
        let (actions, observations) = recorded
            .collect::<Result<Vec<_>, _>>()?
            .into_iter()
            .unzip();
        Ok(Self {
            case: case.to_owned(),
            init: init.state,
            actions,
            kayo: BTreeMap::from([(CompareLeg::CoreEval, observations)]),
            ..Self::default()
        })
    }

    fn echo_payloads(&self) -> Vec<EchoPayload> {
        let state = |state: &Value| EchoPayload::State {
            state: state.clone(),
        };
        let mut out = vec![state(&self.init)];
        out.extend(self.actions.iter().cloned().map(EchoPayload::Action));
        out.extend(self.echo_probes.iter().cloned());
        for observation in self.kayo.values().flatten().chain(self.rulings.values()) {
            out.extend(observation_payloads(observation));
        }
        out
    }
}

fn split_itf_state(state: Value) -> Result<(ActionPayload, StepObservation), String> {
    let Value::Object(mut fields) = state else {
        return Err("ITF state is not an object".to_owned());
    };
    fields.remove("#meta");
    let Some(Value::String(rule)) = fields.remove("kayo::rule") else {
        return Err("ITF state has no `kayo::rule`".to_owned());
    };
    let Some(Value::Array(inputs)) = fields.remove("kayo::inputs") else {
        return Err("ITF state has no `kayo::inputs`".to_owned());
    };
    let events = match fields.remove("kayo::events") {
        None => Vec::new(),
        Some(Value::Array(events)) => events,
        Some(_) => return Err("ITF `kayo::events` is not an array".to_owned()),
    };
    Ok((
        ActionPayload { rule, inputs },
        StepObservation {
            state: Value::Object(fields),
            events,
            outcome: StepOutcome::Stepped,
        },
    ))
}

fn observation_payloads(observation: &StepObservation) -> Vec<EchoPayload> {
    std::iter::once(EchoPayload::State {
        state: observation.state.clone(),
    })
    .chain(
        observation
            .events
            .iter()
            .map(|event| EchoPayload::Event {
                event: event.clone(),
            }),
    )
    .collect()
}

struct Host<'a> {
    transport: &'a mut dyn AdapterTransport,
    next_id: u64,
    echoed: BTreeSet<String>,
}

impl Host<'_> {
    fn call(&mut self, op: AdapterOp) -> Result<AdapterReply, String> {
        self.next_id += 1;
        let request = AdapterRequest::new(self.next_id, op);
        let response = self.transport.call(&request)?;
        check_protocol(&response.protocol)?;
        if response.id != request.id {
            return Err(format!(
                "response {} answers request {}",
                response.id, request.id
            ));
        }
        match response.reply {
            AdapterReply::Error { message } => Err(message),
            reply => Ok(reply),
        }
    }

    fn check_echo(&mut self, payloads: Vec<EchoPayload>) -> Result<(), String> {
        for payload in payloads {
            let sent = serde_json::to_value(&payload).map_err(|e| format!("echo payload: {e}"))?;
            if !self.echoed.insert(sent.to_string()) {
                continue;
            }
            let returned = match self
                .call(AdapterOp::Echo { payload })
                .map_err(|e| format!("echo failed: {e}"))?
            {
                AdapterReply::Echoed { payload } => {
                    serde_json::to_value(&payload).map_err(|e| format!("echo payload: {e}"))?
                }
                other => return Err(format!("echo answered with `{}`", reply_name(&other))),
            };
            if let Some(difference) = first_difference(&sent, &returned) {
                return Err(format!("echo changed the payload: {difference}"));
            }
        }
        Ok(())
    }

    fn init(&mut self, session: &str, state: &Value) -> Result<(), String> {
        let reply = self.call(AdapterOp::Init {
            session_id: session.to_owned(),
            state: state.clone(),
        })?;
        let AdapterReply::Ready {
            session_id,
            state: returned,
        } = reply
        else {
            return Err(format!("init answered with `{}`", reply_name(&reply)));
        };
        check_session(session, &session_id)?;
        first_difference(state, &returned).map_or(Ok(()), |difference| {
            Err(format!("init changed the state: {difference}"))
        })
    }

    fn step(&mut self, session: &str, action: &ActionPayload) -> Result<StepObservation, String> {
        let reply = self.call(AdapterOp::Step {
            session_id: session.to_owned(),
            rule: action.rule.clone(),
            inputs: action.inputs.clone(),
        })?;
        let AdapterReply::Stepped {
            session_id,
            state,
            events,
            outcome,
        } = reply
        else {
            return Err(format!("step answered with `{}`", reply_name(&reply)));
        };
        check_session(session, &session_id)?;
        let observation = StepObservation {
            state,
            events,
            outcome,
        };
        self.check_echo(observation_payloads(&observation))?;
        Ok(observation)
    }
}

fn check_session(sent: &str, returned: &str) -> Result<(), String> {
    if sent == returned {
        Ok(())
    } else {
        Err(format!("session `{returned}` answered for `{sent}`"))
    }
}

fn first_difference(sent: &Value, returned: &Value) -> Option<String> {
    fn walk(path: &str, sent: &Value, returned: &Value) -> Option<String> {
        match (sent, returned) {
            (Value::Object(a), Value::Object(b)) => a
                .iter()
                .find_map(|(k, x)| {
                    let path = format!("{path}/{k}");
                    b.get(k).map_or_else(
                        || Some(format!("`{path}` was dropped (sent {x})")),
                        |y| walk(&path, x, y),
                    )
                })
                .or_else(|| {
                    b.keys()
                        .find(|k| !a.contains_key(*k))
                        .map(|k| format!("`{path}/{k}` was added"))
                }),
            (Value::Array(a), Value::Array(b)) => a
                .iter()
                .zip(b)
                .enumerate()
                .find_map(|(i, (x, y))| walk(&format!("{path}/{i}"), x, y))
                .or_else(|| {
                    (a.len() != b.len()).then(|| {
                        format!("`{path}` has {} elements (sent {})", b.len(), a.len())
                    })
                }),
            (a, b) => (a != b).then(|| format!("`{path}` is {b} (sent {a})")),
        }
    }
    walk("", sent, returned)
}

/// Steps the adapter through `case` and classifies the first difference.
///
/// The echo check covers every payload of `case` before `init`, and every payload the adapter
/// returns before it is compared.
#[must_use]
pub fn run_differential(transport: &mut dyn AdapterTransport, case: &DifferentialCase) -> Finding {
    let mut host = Host {
        transport,
        next_id: 0,
        echoed: BTreeSet::new(),
    };
    if let Err(rationale) = host.check_echo(case.echo_payloads()) {
        return Finding::adapter(None, rationale);
    }
    if case.actions.is_empty() {
        return Finding::Inconclusive {
            step: None,
            reason: "0 steps".to_owned(),
        };
    }
    if let Err(rationale) = host.init(&case.case, &case.init) {
        return Finding::adapter(None, rationale);
    }
    for (step, action) in case.actions.iter().enumerate() {
        let external = match host.step(&case.case, action) {
            Ok(observation) => observation,
            Err(rationale) => return Finding::adapter(Some(step), rationale),
        };
        let evidence = StepEvidence {
            kayo: case
                .kayo
                .iter()
                .filter_map(|(leg, steps)| Some((*leg, steps.get(step)?.clone())))
                .collect(),
            external: Some(external),
            ruling: case.rulings.get(&step).cloned(),
        };
        if let Some(finding) = classify_step(step, evidence) {
            return finding;
        }
    }
    Finding::Agree {
        steps: case.actions.len(),
    }
}

/// Runs [`run_differential`] against a log written by [`RecordingTransport`].
///
/// The log must contain the echo traffic of `case`; a missing, malformed, reordered, or lossy
/// entry blames the adapter.
#[must_use]
pub fn replay_adapter_log(log: &str, case: &DifferentialCase) -> Finding {
    let mut transport = match LogTransport::parse(log) {
        Ok(transport) => transport,
        Err(rationale) => return Finding::adapter(None, rationale),
    };
    let finding = run_differential(&mut transport, case);
    let unread = transport.entries.len();
    if unread > 0 && matches!(finding, Finding::Agree { .. }) {
        return Finding::adapter(None, format!("log has {unread} entries after the last step"));
    }
    finding
}

/// Classifies one step whose payloads passed the echo check, or returns `None` when it agrees.
///
/// Only a ruling separates [`Blame::Impl`] from [`Blame::Spec`]; the number of agreeing subjects
/// never does. One completed Kayo leg cannot rule out a defect of that leg, so
/// [`Blame::Spec`] needs two.
#[must_use]
pub fn classify_step(step: usize, evidence: StepEvidence) -> Option<Finding> {
    let completed: Vec<(CompareLeg, &StepObservation)> = evidence
        .kayo
        .iter()
        .filter(|(_, o)| o.is_completed())
        .map(|(leg, o)| (*leg, o))
        .collect();
    let blamed = |blame, rationale: String, evidence: StepEvidence| {
        Some(Finding::Blamed {
            blame,
            step: Some(step),
            rationale,
            evidence: Box::new(evidence),
        })
    };
    let inconclusive = |reason: &str| {
        Some(Finding::Inconclusive {
            step: Some(step),
            reason: reason.to_owned(),
        })
    };

    let Some(&(first_leg, kayo)) = completed.first() else {
        return inconclusive("no Kayo leg completed the step");
    };
    if let Some((leg, difference)) = completed
        .iter()
        .find_map(|(leg, o)| Some((*leg, observation_difference(kayo, o)?)))
    {
        let rationale = format!(
            "`{}` differs from `{}`: {difference}",
            leg.as_str(),
            first_leg.as_str()
        );
        return blamed(Blame::Kayo, rationale, evidence);
    }
    let Some(external) = evidence.external.as_ref().filter(|o| o.is_completed()) else {
        return inconclusive("the external implementation did not complete the step");
    };
    let difference = observation_difference(kayo, external);
    let single_leg = completed.len() == 1;

    let (candidates, rationale) = match (&evidence.ruling, difference) {
        (None, None) => return None,
        (None, Some(difference)) => (
            vec![Blame::Impl, Blame::Spec],
            format!("no ruling covers the difference: {difference}"),
        ),
        (Some(ruling), difference) => {
            let from_kayo = observation_difference(ruling, kayo);
            let from_external = observation_difference(ruling, external);
            match (from_kayo, from_external) {
                (None, None) => return None,
                (None, Some(d)) => {
                    let rationale = format!("the implementation differs from the ruling: {d}");
                    return blamed(Blame::Impl, rationale, evidence);
                }
                (Some(d), None) => (
                    vec![Blame::Spec],
                    format!("the specification differs from the ruling: {d}"),
                ),
                (Some(d), Some(_)) => (
                    vec![Blame::Impl, Blame::Spec],
                    format!(
                        "neither subject matches the ruling: {}",
                        difference.unwrap_or(d)
                    ),
                ),
            }
        }
    };
    if candidates == [Blame::Spec] && !single_leg {
        return blamed(Blame::Spec, rationale, evidence);
    }
    Some(Finding::Undetermined {
        candidates: single_leg
            .then_some(Blame::Kayo)
            .into_iter()
            .chain(candidates)
            .collect(),
        step,
        rationale,
        evidence: Box::new(evidence),
    })
}

fn observation_difference(expected: &StepObservation, actual: &StepObservation) -> Option<String> {
    if expected.outcome != actual.outcome {
        return Some(format!(
            "outcome {:?} instead of {:?}",
            actual.outcome, expected.outcome
        ));
    }
    if expected.state != actual.state {
        return first_difference(&expected.state, &actual.state).map(|d| format!("state {d}"));
    }
    (expected.events != actual.events).then(|| {
        format!(
            "events {} instead of {}",
            Value::from(actual.events.clone()),
            Value::from(expected.events.clone())
        )
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::core_eval::{NormativeLimits, TraceAction};
    use crate::lang::core_ir::IntWidth;
    use crate::lang::val::Val;
    use serde_json::json;

    #[derive(Clone, Copy, PartialEq)]
    enum Defect {
        None,
        DropsMemIdx,
        DefaultsMemIdx,
        AddsTwice,
        InflatesLargeTotals,
        FailsStep,
        SkipsStep,
    }

    #[derive(Debug, Clone, Serialize, Deserialize)]
    struct Counter {
        mem_idx: u32,
        total: u64,
    }

    struct Mock {
        defect: Defect,
        steps: usize,
    }

    impl StepAdapter for Mock {
        type State = Counter;
        type Action = u64;
        type Event = u64;

        fn decode_state(&self, state: &Value) -> Result<Counter, String> {
            let mut counter: Counter =
                serde_json::from_value(state.clone()).map_err(|e| e.to_string())?;
            if self.defect == Defect::DefaultsMemIdx {
                counter.mem_idx = 0;
            }
            Ok(counter)
        }

        fn encode_state(&self, state: &Counter) -> Result<Value, String> {
            let mut out = serde_json::to_value(state).map_err(|e| e.to_string())?;
            if self.defect == Defect::DropsMemIdx {
                out.as_object_mut().ok_or("not an object")?.remove("mem_idx");
            }
            if self.defect == Defect::InflatesLargeTotals && state.total > 100 {
                out["total"] = json!(state.total + 1);
            }
            Ok(out)
        }

        fn decode_action(&self, action: &ActionPayload) -> Result<u64, String> {
            match (action.rule.as_str(), action.inputs.as_slice()) {
                ("add", [n]) => n.as_u64().ok_or_else(|| "not a u64".to_owned()),
                _ => Err(format!("unknown action `{}`", action.rule)),
            }
        }

        fn encode_action(&self, n: &u64) -> Result<ActionPayload, String> {
            Ok(add(*n))
        }

        fn decode_event(&self, event: &Value) -> Result<u64, String> {
            event.as_u64().ok_or_else(|| "not a u64".to_owned())
        }

        fn encode_event(&self, event: &u64) -> Result<Value, String> {
            Ok(json!(event))
        }

        fn step(&mut self, state: &mut Counter, n: &u64) -> Result<StepEffect<u64>, String> {
            self.steps += 1;
            let outcome = match self.defect {
                Defect::FailsStep => return Err("crashed".to_owned()),
                Defect::SkipsStep => StepOutcome::Incomplete {
                    reason: "unsupported".to_owned(),
                },
                _ if *n == 0 => StepOutcome::Refused {
                    code: "zero".to_owned(),
                },
                _ => StepOutcome::Stepped,
            };
            state.total += match self.defect {
                Defect::AddsTwice | Defect::InflatesLargeTotals => 2 * n,
                _ => *n,
            };
            let events = match outcome {
                StepOutcome::Stepped => vec![*n],
                _ => Vec::new(),
            };
            Ok(StepEffect { events, outcome })
        }
    }

    fn server(defect: Defect) -> AdapterServer<Mock> {
        AdapterServer::new(Mock { defect, steps: 0 })
    }

    fn add(n: u64) -> ActionPayload {
        ActionPayload {
            rule: "add".to_owned(),
            inputs: vec![json!(n)],
        }
    }

    fn state(total: u64) -> Value {
        json!({ "mem_idx": 1, "total": total })
    }

    fn after(total: u64, event: u64) -> StepObservation {
        StepObservation {
            state: state(total),
            events: vec![json!(event)],
            outcome: StepOutcome::Stepped,
        }
    }

    fn refused(total: u64) -> StepObservation {
        StepObservation {
            state: state(total),
            events: Vec::new(),
            outcome: StepOutcome::Refused {
                code: "zero".to_owned(),
            },
        }
    }

    fn case() -> DifferentialCase {
        let steps = vec![after(3, 3), refused(3), after(7, 4)];
        DifferentialCase {
            case: "counter".to_owned(),
            init: state(0),
            actions: vec![add(3), add(0), add(4)],
            kayo: BTreeMap::from([
                (CompareLeg::CoreEval, steps.clone()),
                (CompareLeg::Native, steps),
            ]),
            ..DifferentialCase::default()
        }
    }

    fn run(defect: Defect, case: &DifferentialCase) -> (Finding, usize) {
        let mut server = server(defect);
        let finding = run_differential(&mut InProcessTransport(&mut server), case);
        (finding, server.adapter.steps)
    }

    fn rationale(finding: &Finding) -> &str {
        match finding {
            Finding::Blamed { rationale, .. } | Finding::Undetermined { rationale, .. } => rationale,
            other => panic!("no rationale: {other:?}"),
        }
    }

    #[test]
    fn frames_use_the_documented_json_shape() {
        let step = AdapterRequest::new(
            7,
            AdapterOp::Step {
                session_id: "s".to_owned(),
                rule: "add".to_owned(),
                inputs: vec![json!(1)],
            },
        );
        let wire = json!({
            "protocol": "kayo-adapter/1", "id": 7, "op": "step",
            "session_id": "s", "rule": "add", "inputs": [1],
        });
        assert_eq!(serde_json::to_value(&step).expect("json"), wire);
        assert_eq!(
            serde_json::from_value::<AdapterRequest>(wire.clone()).expect("request"),
            step
        );
        let mut unknown = wire;
        unknown["extra"] = json!(1);
        assert!(serde_json::from_value::<AdapterRequest>(unknown).is_err());

        let response = server(Defect::None).handle(&AdapterRequest::new(
            8,
            AdapterOp::Echo {
                payload: EchoPayload::Action(add(2)),
            },
        ));
        let wire = json!({
            "protocol": "kayo-adapter/1", "id": 8, "status": "echoed",
            "payload": { "type": "action", "rule": "add", "inputs": [2] },
        });
        assert_eq!(serde_json::to_value(&response).expect("json"), wire);
        assert_eq!(
            serde_json::from_value::<AdapterResponse>(wire).expect("response"),
            response
        );
    }

    #[test]
    fn kayo_legs_serve_only_run_frames() {
        let frame = |op: &str| {
            json!({
                "protocol": KAYO_ADAPTER_PROTOCOL, "id": 1, "op": op,
                "case": "c", "input": "test t { 42 }",
            })
        };
        let run: AdapterFrameRequest = serde_json::from_value(frame("run")).expect("run");
        assert_eq!(serde_json::to_value(&run).expect("json"), frame("run"));
        let response = handle_adapter_request(CompareLeg::CoreEval, &run);
        assert_eq!(response.status, "ok");
        let wire = serde_json::to_value(&response).expect("json");
        let typed: AdapterResponse = serde_json::from_value(wire).expect("typed response");
        assert!(matches!(typed.reply, AdapterReply::Ok { .. }));

        assert!(serde_json::from_value::<AdapterFrameRequest>(frame("step")).is_err());
        let mut untagged = frame("run");
        untagged.as_object_mut().expect("object").remove("op");
        assert!(serde_json::from_value::<AdapterFrameRequest>(untagged).is_err());
        let echo = AdapterRequest::new(
            1,
            AdapterOp::Echo {
                payload: EchoPayload::Event { event: json!(1) },
            },
        );
        assert!(AdapterFrameRequest::try_from(echo).is_err());
    }

    #[test]
    fn steps_run_one_to_one_and_agree() {
        let (finding, steps) = run(Defect::None, &case());
        assert_eq!(finding, Finding::Agree { steps: 3 });
        assert_eq!(steps, 3);
        assert_eq!(finding.verdict_kind(), VerdictKind::Pass);
    }

    #[test]
    fn sessions_are_independent_and_refusals_keep_the_state() {
        let mut server = server(Defect::None);
        let mut call = |op| server.handle(&AdapterRequest::new(1, op)).reply;
        for (session_id, total) in [("a", 0), ("b", 10)] {
            call(AdapterOp::Init {
                session_id: session_id.to_owned(),
                state: state(total),
            });
        }
        let step = |session: &str, n: u64| AdapterOp::Step {
            session_id: session.to_owned(),
            rule: "add".to_owned(),
            inputs: vec![json!(n)],
        };
        for (session, n, total) in [("a", 1, 1), ("b", 1, 11), ("a", 0, 1), ("a", 2, 3)] {
            let AdapterReply::Stepped { state: got, .. } = call(step(session, n)) else {
                panic!("step {session} {n}");
            };
            assert_eq!(got, state(total), "{session} {n}");
        }
        assert!(matches!(call(step("c", 1)), AdapterReply::Error { .. }));
    }

    #[test]
    fn dropped_mem_idx_blames_the_adapter_before_any_step() {
        let mut differing = case();
        differing.kayo.get_mut(&CompareLeg::Native).expect("native")[0] = after(9, 9);
        differing.rulings.insert(0, after(3, 3));
        for defect in [Defect::DropsMemIdx, Defect::DefaultsMemIdx] {
            for case in [case(), differing.clone()] {
                let (finding, steps) = run(defect, &case);
                assert_eq!(finding.blame(), Some(Blame::Adapter), "{finding:?}");
                assert!(rationale(&finding).contains("mem_idx"), "{finding:?}");
                assert_eq!(finding.verdict_kind(), VerdictKind::ToolError);
                assert_eq!(steps, 0);
            }
        }
    }

    #[test]
    fn echo_probes_expose_defects_the_case_values_hide() {
        let mut hidden = case();
        let zero = json!({ "mem_idx": 0, "total": 0 });
        hidden.init = zero.clone();
        hidden.actions = vec![add(1)];
        let observed = StepObservation {
            state: json!({ "mem_idx": 0, "total": 1 }),
            ..after(1, 1)
        };
        hidden.kayo = BTreeMap::from([
            (CompareLeg::CoreEval, vec![observed.clone()]),
            (CompareLeg::Native, vec![observed]),
        ]);
        assert_eq!(run(Defect::DefaultsMemIdx, &hidden).0, Finding::Agree { steps: 1 });
        hidden.echo_probes.push(EchoPayload::State { state: state(0) });
        let (finding, steps) = run(Defect::DefaultsMemIdx, &hidden);
        assert_eq!((finding.blame(), steps), (Some(Blame::Adapter), 0));
    }

    #[test]
    fn a_lossy_encoding_seen_only_in_a_step_result_blames_the_adapter() {
        let mut large = case();
        large.actions = vec![add(60)];
        large.kayo = BTreeMap::from([
            (CompareLeg::CoreEval, vec![after(60, 60)]),
            (CompareLeg::Native, vec![after(60, 60)]),
        ]);
        let (finding, steps) = run(Defect::InflatesLargeTotals, &large);
        assert!(
            matches!(finding, Finding::Blamed { blame: Blame::Adapter, step: Some(0), .. }),
            "{finding:?}"
        );
        assert!(rationale(&finding).contains("total"), "{finding:?}");
        assert_eq!(steps, 1);
    }

    #[test]
    fn adapter_failures_and_skipped_steps_are_not_disagreements() {
        let (finding, _) = run(Defect::FailsStep, &case());
        assert_eq!(finding.blame(), Some(Blame::Adapter));
        let (finding, _) = run(Defect::SkipsStep, &case());
        assert!(matches!(finding, Finding::Inconclusive { step: Some(0), .. }));
        let mut empty = case();
        empty.actions.clear();
        assert!(matches!(
            run(Defect::None, &empty).0,
            Finding::Inconclusive { step: None, .. }
        ));
    }

    #[test]
    fn disagreeing_kayo_legs_blame_kayo_even_when_one_matches_the_implementation() {
        let mut case = case();
        case.kayo.insert(
            CompareLeg::Lean,
            vec![after(3, 3), refused(3), after(8, 4)],
        );
        let (finding, _) = run(Defect::None, &case);
        assert!(
            matches!(finding, Finding::Blamed { blame: Blame::Kayo, step: Some(2), .. }),
            "{finding:?}"
        );
        assert!(rationale(&finding).contains("lean"), "{finding:?}");
    }

    #[test]
    fn only_a_ruling_separates_the_implementation_from_the_specification() {
        let mut case = case();
        case.kayo.insert(CompareLeg::Lean, case.kayo[&CompareLeg::CoreEval].clone());
        let (finding, _) = run(Defect::AddsTwice, &case);
        let Finding::Undetermined {
            candidates,
            evidence,
            step: 0,
            ..
        } = &finding
        else {
            panic!("three agreeing legs must not outvote the implementation: {finding:?}");
        };
        assert_eq!(candidates, &[Blame::Impl, Blame::Spec]);
        assert_eq!(evidence.kayo.len(), 3);
        assert_eq!(evidence.external, Some(after(6, 3)));

        for (ruling, blame) in [
            (after(3, 3), Some(Blame::Impl)),
            (after(6, 3), Some(Blame::Spec)),
            (after(5, 3), None),
        ] {
            case.rulings.insert(0, ruling);
            let (finding, _) = run(Defect::AddsTwice, &case);
            assert_eq!(finding.blame(), blame, "{finding:?}");
            assert_eq!(finding.verdict_kind(), VerdictKind::Fail);
        }
    }

    #[test]
    fn one_kayo_leg_cannot_blame_the_specification() {
        let mut case = case();
        case.kayo.remove(&CompareLeg::Native);
        case.rulings.insert(0, after(6, 3));
        let (finding, _) = run(Defect::AddsTwice, &case);
        assert!(
            matches!(&finding, Finding::Undetermined { candidates, .. }
                if *candidates == [Blame::Kayo, Blame::Spec]),
            "{finding:?}"
        );
    }

    #[test]
    fn jsonl_transport_speaks_to_a_served_endpoint() {
        let mut requests = Vec::new();
        let request = AdapterRequest::new(
            1,
            AdapterOp::Echo {
                payload: EchoPayload::State { state: state(1) },
            },
        );
        write_line(&mut requests, &request).expect("write");
        requests.extend_from_slice(b"\n{\"id\":9}\n");
        let mut responses = Vec::new();
        serve_jsonl(&mut server(Defect::None), requests.as_slice(), &mut responses)
            .expect("serve");

        let mut sent = Vec::new();
        let mut transport = JsonlTransport::new(responses.as_slice(), &mut sent);
        let echoed = transport.call(&request).expect("echo");
        assert!(matches!(echoed.reply, AdapterReply::Echoed { .. }));
        let error = transport.call(&request).expect("error frame");
        assert_eq!(error.id, 9);
        assert!(matches!(error.reply, AdapterReply::Error { .. }));
        assert!(transport.call(&request).is_err());
    }

    fn record(defect: Defect, case: &DifferentialCase) -> (Finding, String) {
        let mut server = server(defect);
        let mut log = Vec::new();
        let finding = run_differential(
            &mut RecordingTransport::new(InProcessTransport(&mut server), &mut log),
            case,
        );
        (finding, String::from_utf8(log).expect("utf-8"))
    }

    #[test]
    fn log_replay_reproduces_the_live_finding() {
        for defect in [Defect::None, Defect::AddsTwice, Defect::DropsMemIdx] {
            let (live, log) = record(defect, &case());
            assert_eq!(replay_adapter_log(&log, &case()), live);
        }
    }

    #[test]
    fn log_replay_rejects_malformed_and_lossy_logs() {
        let (_, log) = record(Defect::None, &case());
        let lines: Vec<&str> = log.lines().collect();
        let without_echo: Vec<&str> = lines
            .iter()
            .copied()
            .filter(|l| !l.contains("\"op\":\"echo\""))
            .collect();
        let mut lossy: AdapterLogEntry = serde_json::from_str(lines[0]).expect("entry");
        let AdapterReply::Echoed {
            payload: EchoPayload::State { state },
        } = &mut lossy.response.reply
        else {
            panic!("first entry echoes the initial state");
        };
        state.as_object_mut().expect("object").remove("mem_idx");
        let lossy = serde_json::to_string(&lossy).expect("json");
        let mut lossy_lines = lines.clone();
        lossy_lines[0] = &lossy;

        for (name, bad) in [
            ("empty", String::new()),
            ("not JSON", format!("{log}not json\n")),
            ("no echo", without_echo.join("\n")),
            ("lossy echo", lossy_lines.join("\n")),
            ("truncated", lines[..lines.len() - 1].join("\n")),
            ("trailing", format!("{log}{}\n", lines[0])),
        ] {
            let finding = replay_adapter_log(&bad, &case());
            assert_eq!(finding.blame(), Some(Blame::Adapter), "{name}: {finding:?}");
        }
    }

    #[test]
    fn recorded_traces_become_cases() {
        let program = crate::lang::elaborate_spec(
            "machine M emits U8 { tapes { x: U8, } rule add(k: U8) { x: v => v + k, } where { emit k; } }",
        )
        .expect("spec");
        let record = |k| {
            MachineTraceRecorder::record(
                &program,
                "M",
                BTreeMap::from([("x".to_owned(), Val::Int(IntWidth::U8, 1))]),
                &[TraceAction::Invoke {
                    rule: "add",
                    args: vec![Val::Int(IntWidth::U8, k)],
                }],
                &BTreeMap::new(),
                NormativeLimits::DEFAULT,
            )
        };
        let case = DifferentialCase::from_trace("m", &record(2)).expect("case");
        let int = |n: &str| json!({ "#bigint": n });
        assert_eq!(case.init, json!({ "x": int("1") }));
        assert_eq!(
            case.actions,
            [ActionPayload {
                rule: "add".to_owned(),
                inputs: vec![int("2")],
            }]
        );
        assert_eq!(
            case.kayo[&CompareLeg::CoreEval],
            [StepObservation {
                state: json!({ "x": int("3") }),
                events: vec![int("2")],
                outcome: StepOutcome::Stepped,
            }]
        );
        assert!(DifferentialCase::from_trace("m", &record(255)).is_err());
    }

    #[test]
    fn deeply_nested_json_returns_recursion_limit_error() {
        let depth = 500;
        let mut payload = String::with_capacity(depth * 2);
        for _ in 0..depth {
            payload.push('[');
        }
        for _ in 0..depth {
            payload.push(']');
        }
        let err = serde_json::from_str::<Value>(&payload)
            .expect_err("deeply nested JSON must hit serde_json recursion limit");
        assert!(
            err.to_string().contains("recursion limit"),
            "unexpected error: {err}"
        );
        let finding = replay_adapter_log(&format!("{payload}\n"), &DifferentialCase::default());
        assert_eq!(finding.blame(), Some(Blame::Adapter), "{finding:?}");
    }
}
