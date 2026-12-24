//! `kayo fuzz`: differential fuzzing of action sequences against a `kayo-adapter/1` adapter or a
//! Kayo leg.
//!
//! A machine is stepped through its input rules.
//! A `driver = "source"` specification is stepped through the lines of its corpus files.
//! Most arguments are values that an earlier step passed or returned, so that sequences such as
//! `put(k, v); delete(k); get(k)` name one key.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::io::BufReader;
use std::path::{Path, PathBuf};
use std::time::Duration;

use clap::Args;
use kayo_dsl::lang::ast::Program;
use kayo_dsl::lang::audit::buckets::{BucketKey, FailureBucket, bucket_failures};
use kayo_dsl::lang::audit::promote::{
    FINDING_SCHEMA, FindingKind, FuzzFinding, Promotion, StaleFinding, export_debug_rust_repro,
    load_finding, persist_finding, promote_finding, reduce_trace, reduce_val,
    replay_persisted_finding,
};
use kayo_dsl::lang::check::check_and_elaborate;
use kayo_dsl::lang::compare::{CanonicalOutcome, CompareLeg, evaluate_core_leg_batch_with_hooks};
use kayo_dsl::lang::core_eval::{
    MachineTraceRecorder, NormativeLimits, TraceAction, TraceEnd, TypeGen,
};
use kayo_dsl::lang::core_ir::{
    CoreMachine, CoreProgram, RuleDecl, TestDecl, TypeExpr, WhereClause,
};
use kayo_dsl::lang::flow::{KayoFlowManifest, is_kayo_flow_manifest, resolve_hillclimb_manifest};
use kayo_dsl::lang::parser::parse_program;
use kayo_dsl::lang::val::Val;
use kayo_dsl::lang::{LangError, elaborate_spec};
use kayo_lang_verify::lang::adapter_proto::{
    ActionPayload, AdapterEndpoint, AdapterServer, AdapterTransport, DifferentialCase, Finding,
    InProcessTransport, JsonlTransport, StepAdapter, StepEffect, StepObservation, StepOutcome,
    run_differential,
};
use kayo_lang_verify::lang::itf_export::export_trace_to_itf_json;
use kayo_process::{ProcessSpec, StreamingChild};
use serde::Serialize;
use serde_json::{Value, json};

use crate::CliError;
use crate::refine_cmd::{Tapes, is_input_rule, returns_value, test_runs};
use crate::v2_pkg::load_package;

/// Percentage of arguments drawn from values of earlier steps.
const REUSE_PERCENT: u64 = 70;
/// Shortest generated trace, when `--steps` allows it.
const MIN_STEPS: usize = 3;
/// Rejected actions per requested step before a trace is cut short.
const ATTEMPTS_PER_STEP: usize = 8;
/// One in this many refused actions is kept as the last step.
const KEEP_REFUSAL: u64 = 8;
const SAMPLE_DEPTH: usize = 3;
const SAMPLES_PER_TYPE: usize = 64;
/// Trace evaluations that shrinking the values of one failure may use.
const MAX_VALUE_REDUCTIONS: usize = 400;
/// Deadline of one adapter process, which steps one trace.
const ADAPTER_DEADLINE: Duration = Duration::from_secs(30);
/// Bucket error of a step whose events or returned value differ.
const RETURNED: &str = "events";
/// Rule that adds one line to the input of a source specification.
const APPEND: &str = "append";

/// Arguments for `kayo fuzz`.
#[derive(Debug, Args)]
pub struct FuzzArgs {
    /// `.kayo` file, package directory, `kayo.toml`, or `hillclimb.toml` manifest.
    pub target: PathBuf,
    /// Longest generated trace; lengths are drawn from 3 to this number.
    #[arg(long, value_name = "N", default_value_t = 50, value_parser = positive)]
    pub steps: usize,
    /// Traces per machine or source specification.
    #[arg(long, value_name = "N", default_value_t = 100, value_parser = positive)]
    pub trials: usize,
    /// Seed of the generated traces.
    #[arg(long, value_name = "U64", default_value_t = 0)]
    pub seed: u64,
    /// Kayo leg (`native`, `lean`, `symbolic`, `kore-lean`), built-in adapter (`wasm`, `mir`,
    /// `evm`), or command that serves `kayo-adapter/1` on its standard streams. The command is
    /// split at white space and starts once per trace.
    #[arg(long, value_name = "ADAPTER")]
    pub adapter: Option<String>,
    /// Add every finding to this manifest as a `[[case]]` and an `[[obligation]]`.
    #[arg(long, value_name = "HILLCLIMB_TOML", conflicts_with = "replay")]
    pub promote: Option<PathBuf>,
    /// Replay one persisted finding; fails unless the recorded failure appears again.
    #[arg(long, value_name = "FINDING_JSON")]
    pub replay: Option<PathBuf>,
    /// Also write a Rust snippet of each finding for a debugger. It is not a regression test.
    #[arg(long)]
    pub export_debug_rust: bool,
}

fn positive(text: &str) -> Result<usize, String> {
    match text.parse() {
        Ok(0) => Err("must be at least 1".to_owned()),
        Ok(n) => Ok(n),
        Err(e) => Err(format!("{e}")),
    }
}

/// `SplitMix64`.
struct Rng(u64);

impl Rng {
    const fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: usize) -> usize {
        usize::try_from(self.next() % (n.max(1) as u64)).unwrap_or(0)
    }

    fn pick<'a, T>(&mut self, items: &'a [T]) -> Option<&'a T> {
        items.get(self.below(items.len()))
    }

    const fn percent(&mut self, percent: u64) -> bool {
        self.next() % 100 < percent
    }
}

/// Values of earlier steps, by parameter name and type, and by type alone.
#[derive(Default)]
struct ReusePool {
    named: HashMap<(String, TypeExpr), Vec<Val>>,
    typed: HashMap<TypeExpr, Vec<Val>>,
    draws: usize,
    reused: usize,
}

impl ReusePool {
    fn push(values: &mut Vec<Val>, val: &Val) {
        if !values.contains(val) {
            values.push(val.clone());
        }
    }

    fn observe_argument(&mut self, core: &CoreProgram, name: &str, ty: &TypeExpr, val: &Val) {
        let key = (name.to_owned(), ty.clone());
        Self::push(self.named.entry(key).or_default(), val);
        self.observe(core, ty, val);
    }

    /// Records `val` and every member of it whose type is known.
    fn observe(&mut self, core: &CoreProgram, ty: &TypeExpr, val: &Val) {
        Self::push(self.typed.entry(ty.clone()).or_default(), val);
        match (ty, val) {
            (TypeExpr::Option(t), Val::Some(v))
            | (TypeExpr::Result(t, _), Val::Ok(v))
            | (TypeExpr::Result(_, t), Val::Err(v)) => self.observe(core, t, v),
            (TypeExpr::Tuple(a, b, _), Val::Tuple(x, y)) => {
                self.observe(core, a, x);
                self.observe(core, b, y);
            }
            (TypeExpr::List(t), Val::List(xs)) => {
                for x in xs {
                    self.observe(core, t, x);
                }
            }
            (TypeExpr::Set(t), Val::Set(xs)) => {
                for x in xs {
                    self.observe(core, t, x);
                }
            }
            (TypeExpr::Map(k, v), Val::Map(entries)) => {
                for (x, y) in entries.iter() {
                    self.observe(core, k, x);
                    self.observe(core, v, y);
                }
            }
            (TypeExpr::Named(name, args), Val::Struct(_, fields)) if args.is_empty() => {
                let decl = core.structs.iter().find(|s| &s.name == name);
                for f in decl.into_iter().flat_map(|s| &s.fields) {
                    if let Some(v) = fields.get(&f.name) {
                        self.observe(core, &f.ty, v);
                    }
                }
            }
            _ => {}
        }
    }

    /// A value of an earlier step with [`REUSE_PERCENT`] probability, else one of `fresh`.
    fn draw(&mut self, rng: &mut Rng, name: &str, ty: &TypeExpr, fresh: &[Val]) -> Option<Val> {
        self.draws += 1;
        if rng.percent(REUSE_PERCENT) {
            let named = self.named.get(&(name.to_owned(), ty.clone()));
            let typed = self.typed.get(ty);
            let pool = if rng.percent(75) {
                named.or(typed)
            } else {
                typed
            };
            if let Some(val) = pool.and_then(|values| rng.pick(values)) {
                self.reused += 1;
                return Some(val.clone());
            }
        }
        rng.pick(fresh).cloned()
    }
}

/// One action.
#[derive(Debug, Clone, PartialEq)]
struct Step {
    rule: String,
    args: Vec<Val>,
}

/// Initial tapes and actions. A source trace has no tapes.
#[derive(Debug, Clone, PartialEq)]
struct Trace {
    init: Tapes,
    steps: Vec<Step>,
}

impl Trace {
    fn prefix(&self, len: usize) -> Self {
        self.with_steps(self.steps[..len].to_vec())
    }

    fn with_steps(&self, steps: Vec<Step>) -> Self {
        Self {
            init: self.init.clone(),
            steps,
        }
    }

    fn text(&self) -> String {
        let mut out = String::new();
        for step in &self.steps {
            if let [Val::Str(line)] = &step.args[..] {
                out.push_str(line);
                out.push('\n');
            }
        }
        out
    }
}

/// Kayo string literal of `text`.
fn string_literal(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Kayo expression of `val`; `None` when the language has no literal for it.
fn literal(val: &Val) -> Option<String> {
    let all = |vals: &[Val]| -> Option<String> {
        Some(
            vals.iter()
                .map(literal)
                .collect::<Option<Vec<_>>>()?
                .join(", "),
        )
    };
    let fields = |fields: &BTreeMap<String, Val>| -> Option<String> {
        let rows = fields
            .iter()
            .map(|(name, v)| Some(format!("{name}: {}", literal(v)?)));
        Some(rows.collect::<Option<Vec<_>>>()?.join(", "))
    };
    Some(match val {
        Val::Bool(b) => b.to_string(),
        Val::Z(n) => n.to_string(),
        Val::Int(_, n) => n.to_string(),
        Val::U256(n) => n.to_dec_string(),
        Val::Str(s) => string_literal(s),
        Val::None => "Option::None".to_owned(),
        Val::Some(v) => format!("Option::Some({})", literal(v)?),
        Val::Ok(v) => format!("Result::Ok({})", literal(v)?),
        Val::Err(v) => format!("Result::Err({})", literal(v)?),
        Val::Tuple(a, b) => format!("({}, {})", literal(a)?, literal(b)?),
        Val::List(xs) => {
            let xs: Vec<Val> = xs.iter().cloned().collect();
            format!("[{}]", all(&xs)?)
        }
        Val::Map(entries) => {
            entries
                .iter()
                .try_fold("Map::empty()".to_owned(), |map, (k, v)| {
                    Some(format!(
                        "Map::insert({map}, {}, {})",
                        literal(k)?,
                        literal(v)?
                    ))
                })?
        }
        Val::Set(xs) => xs.iter().try_fold("Set::empty()".to_owned(), |set, x| {
            Some(format!("Set::insert({set}, {})", literal(x)?))
        })?,
        Val::Struct(name, fs) => format!("new {name} {{ {} }}", fields(fs)?),
        Val::Ctor(ty, variant, args) if args.is_empty() => format!("{ty}::{variant}"),
        Val::Ctor(ty, variant, args) => format!("{ty}::{variant}({})", all(args)?),
        Val::CtorStruct(ty, variant, fs) => format!("{ty}::{variant} {{ {} }}", fields(fs)?),
        Val::Unit | Val::F32(_) | Val::F64(_) | Val::Bytes(_) | Val::Step { .. } => return None,
    })
}

/// What the adapter steps.
enum Subject {
    /// Input rules of a machine. `observed` also emits the value that a rule returns.
    /// The compiled legs need one event type, so `unobserved` rules return a value that only an
    /// external adapter compares.
    Machine {
        machine: Box<CoreMachine>,
        observed: Box<CoreProgram>,
        unobserved: Vec<String>,
    },
    /// Lines given to an evaluation function.
    Source { eval: String, lines: Vec<String> },
}

/// Checked specification and one subject of it.
struct Spec {
    program: Program,
    core: CoreProgram,
    subject: Subject,
}

/// Outcome of the last step of a trace on the reference.
enum Last {
    Stepped { returned: Vec<(TypeExpr, Val)> },
    Refused,
}

fn parameters(rule: &RuleDecl) -> Vec<&(String, TypeExpr)> {
    rule.input.iter().chain(&rule.extra_inputs).collect()
}

/// Values in the encoding of [`export_trace_to_itf_json`].
fn encode(vals: &[Val]) -> Result<Vec<Value>, String> {
    let carrier =
        elaborate_spec("machine Carrier { tapes { values: Bool } }").map_err(|e| e.to_string())?;
    let run = MachineTraceRecorder::record(
        &carrier,
        "Carrier",
        BTreeMap::from([(
            "values".to_owned(),
            Val::List(vals.iter().cloned().collect()),
        )]),
        &[],
        &BTreeMap::new(),
        NormativeLimits::DEFAULT,
    );
    match export_trace_to_itf_json(&run)
        .pointer_mut("/states/0/values")
        .map(Value::take)
    {
        Some(Value::Array(values)) => Ok(values),
        other => Err(format!("cannot encode the arguments: {other:?}")),
    }
}

impl Spec {
    fn name(&self) -> &str {
        match &self.subject {
            Subject::Machine { machine, .. } => &machine.name,
            Subject::Source { eval, .. } => eval,
        }
    }

    const fn kind(&self) -> FindingKind {
        match self.subject {
            Subject::Machine { .. } => FindingKind::KayoTest,
            Subject::Source { .. } => FindingKind::CorpusFile,
        }
    }

    /// Kayo expression that evaluates `trace`.
    fn expression(&self, trace: &Trace) -> Option<String> {
        match &self.subject {
            Subject::Source { eval, .. } => {
                Some(format!("{eval}({})", string_literal(&trace.text())))
            }
            Subject::Machine { machine, .. } => {
                let tapes = trace
                    .init
                    .iter()
                    .map(|(name, v)| Some(format!("{name}: {}", literal(v)?)));
                let tapes = tapes.collect::<Option<Vec<_>>>()?.join(", ");
                let mut out = format!("{}::init({{ {tapes} }})", machine.name);
                for step in &trace.steps {
                    let args = step.args.iter().map(literal).collect::<Option<Vec<_>>>()?;
                    let _ = write!(out, ".{}({})", step.rule, args.join(", "));
                }
                Some(out)
            }
        }
    }

    /// Text kept in a finding: a `test` block, or the corpus file.
    fn source(&self, name: &str, trace: &Trace) -> Option<String> {
        match self.subject {
            Subject::Source { .. } => Some(trace.text()),
            Subject::Machine { .. } => {
                Some(format!("test {name} {{ {} }}", self.expression(trace)?))
            }
        }
    }

    /// Checks `test` blocks against the specification.
    fn check_tests(&self, source: &str) -> Result<CoreProgram, LangError> {
        let mut program = self.program.clone();
        program.tests = parse_program(source)?.tests;
        check_and_elaborate(&program)
    }

    fn outcomes(
        &self,
        legs: &[CompareLeg],
        traces: &[Trace],
    ) -> Result<Vec<Vec<CanonicalOutcome>>, String> {
        let mut source = String::new();
        for (i, trace) in traces.iter().enumerate() {
            let body = self
                .expression(trace)
                .ok_or("a value has no Kayo literal")?;
            let _ = writeln!(source, "test fuzz_trace_{i} {{ {body} }}");
        }
        let mut core = self.check_tests(&source).map_err(|e| e.to_string())?;
        if let Subject::Machine {
            machine,
            unobserved,
            ..
        } = &self.subject
            && unobserved.is_empty()
        {
            core = emit_returns(&core, machine).map_err(|e| e.to_string())?;
        }
        let tests: Vec<&TestDecl> = core.tests.iter().collect();
        Ok(legs
            .iter()
            .map(|leg| evaluate_core_leg_batch_with_hooks(*leg, &core, &tests, &BTreeMap::new()))
            .collect())
    }

    fn record(&self, observed: &CoreProgram, trace: &Trace) -> MachineTraceRecorder {
        let actions: Vec<TraceAction<'_>> = trace
            .steps
            .iter()
            .map(|s| TraceAction::Invoke {
                rule: &s.rule,
                args: s.args.clone(),
            })
            .collect();
        MachineTraceRecorder::record(
            observed,
            self.name(),
            trace.init.clone(),
            &actions,
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        )
    }

    /// Evaluates the last step of a trace whose earlier steps completed.
    fn last(&self, trace: &Trace, rejected: Option<&CanonicalOutcome>) -> Result<Last, String> {
        match &self.subject {
            Subject::Machine {
                machine, observed, ..
            } => {
                let run = self.record(observed, trace);
                match run.end() {
                    TraceEnd::Ok => {}
                    TraceEnd::Refused(_) => return Ok(Last::Refused),
                    TraceEnd::Timeout => return Err("timeout".to_owned()),
                    TraceEnd::Incomplete(reason) => return Err(reason.clone()),
                }
                let rule = trace
                    .steps
                    .last()
                    .and_then(|s| machine.rules.iter().find(|r| r.name == s.rule));
                let returned = rule.and_then(|r| {
                    if returns_value(r) {
                        r.ret_ty.as_ref()
                    } else {
                        machine.emits.as_ref()
                    }
                });
                let events = run
                    .steps()
                    .last()
                    .map(|s| s.emitted_events.clone())
                    .unwrap_or_default();
                Ok(Last::Stepped {
                    returned: returned
                        .map(|ty| events.into_iter().map(|v| (ty.clone(), v)).collect())
                        .unwrap_or_default(),
                })
            }
            Subject::Source { .. } => {
                let line = trace.with_steps(trace.steps[trace.steps.len() - 1..].to_vec());
                match self
                    .outcomes(&[CompareLeg::CoreEval], &[line])?
                    .concat()
                    .pop()
                {
                    Some(out @ CanonicalOutcome::Finished { .. }) if Some(&out) == rejected => {
                        Ok(Last::Refused)
                    }
                    Some(CanonicalOutcome::Finished { value }) if value.starts_with("err(") => {
                        Ok(Last::Refused)
                    }
                    Some(CanonicalOutcome::Finished { value }) => Ok(Last::Stepped {
                        returned: value
                            .split(|c: char| !c.is_ascii_alphanumeric())
                            .filter(|word| word.contains(|c: char| c.is_ascii_digit()))
                            .map(|word| (TypeExpr::Str, Val::Str(word.to_owned())))
                            .collect(),
                    }),
                    Some(CanonicalOutcome::Refused { .. }) => Ok(Last::Refused),
                    other => Err(format!("{other:?}")),
                }
            }
        }
    }

    /// The reference observations of `trace` in the state encoding of an external adapter.
    fn external_case(&self, trace: &Trace) -> Result<DifferentialCase, String> {
        let Subject::Machine { observed, .. } = &self.subject else {
            return self.leg_case(&[CompareLeg::CoreEval], trace);
        };
        let run = self.record(observed, trace);
        if *run.end() == TraceEnd::Ok {
            return DifferentialCase::from_trace(self.name(), &run);
        }
        let TraceEnd::Refused(code) = run.end() else {
            return Err(format!("the reference ended with {:?}", run.end()));
        };
        let (last, completed) = trace
            .steps
            .split_last()
            .ok_or("the initial state is refused")?;
        if run.steps().len() != trace.steps.len() {
            return Err("a step before the last one is refused".to_owned());
        }
        let run = self.record(observed, &trace.with_steps(completed.to_vec()));
        let mut case = DifferentialCase::from_trace(self.name(), &run)?;
        case.actions.push(ActionPayload {
            rule: last.rule.clone(),
            inputs: encode(&last.args)?,
        });
        let init = case.init.clone();
        let steps = case.kayo.entry(CompareLeg::CoreEval).or_default();
        let state = steps.last().map_or(init, |s| s.state.clone());
        steps.push(StepObservation {
            state,
            events: Vec::new(),
            outcome: StepOutcome::Refused { code: code.clone() },
        });
        Ok(case)
    }

    /// Observations of `legs` on `trace`. The state of a step is the canonical outcome of the
    /// trace up to it.
    fn leg_case(&self, legs: &[CompareLeg], trace: &Trace) -> Result<DifferentialCase, String> {
        let prefixes: Vec<Trace> = (1..=trace.steps.len()).map(|n| trace.prefix(n)).collect();
        let init = json!({ "outcome": "" });
        let kayo = legs
            .iter()
            .copied()
            .zip(self.outcomes(legs, &prefixes)?)
            .map(|(leg, outcomes)| {
                let mut state = init.clone();
                let steps = outcomes.into_iter().map(|out| {
                    let outcome = match out {
                        CanonicalOutcome::Finished { value } => {
                            state = json!({ "outcome": value });
                            StepOutcome::Stepped
                        }
                        CanonicalOutcome::Refused { code, .. } => StepOutcome::Refused { code },
                        other => StepOutcome::Incomplete {
                            reason: format!("{other:?}"),
                        },
                    };
                    StepObservation {
                        state: state.clone(),
                        events: Vec::new(),
                        outcome,
                    }
                });
                (leg, steps.collect())
            })
            .collect();
        Ok(DifferentialCase {
            case: self.name().to_owned(),
            init,
            actions: trace
                .steps
                .iter()
                .map(|s| {
                    Ok(ActionPayload {
                        rule: s.rule.clone(),
                        inputs: encode(&s.args)?,
                    })
                })
                .collect::<Result<_, String>>()?,
            kayo,
            ..DifferentialCase::default()
        })
    }

    /// Reason why a case of the specification cannot show the failure in `key`.
    fn unpinnable(&self, key: &BucketKey) -> Option<String> {
        let Subject::Machine { machine, .. } = &self.subject else {
            return None;
        };
        let rule = machine.rules.iter().find(|r| r.name == key.ast_head)?;
        (key.error_code == RETURNED && returns_value(rule)).then(|| {
            format!(
                "only the value that `{}` returns differs, and a `test` observes tapes and events; \
                 write the value to a tape or emit it",
                rule.name
            )
        })
    }

    /// Reads a trace back from the source of a finding.
    fn trace_of(&self, finding: &FuzzFinding) -> Result<Trace, LangError> {
        match &self.subject {
            Subject::Source { .. } => Ok(source_trace(finding.source.lines())),
            Subject::Machine { machine, .. } => {
                let core = self.check_tests(&finding.source)?;
                let calls = |c: &crate::refine_cmd::Config| Trace {
                    init: c.tapes.clone(),
                    steps: c
                        .script
                        .iter()
                        .map(|(rule, args)| Step {
                            rule: rule.clone(),
                            args: args.clone(),
                        })
                        .collect(),
                };
                test_runs(&core, machine)
                    .first()
                    .map(calls)
                    .ok_or_else(|| LangError::Backend {
                        backend: "fuzz",
                        detail: format!("`{}` does not run machine `{}`", finding.id, machine.name),
                    })
            }
        }
    }
}

fn source_trace<'a>(lines: impl IntoIterator<Item = &'a str>) -> Trace {
    Trace {
        init: Tapes::new(),
        steps: lines
            .into_iter()
            .map(|line| Step {
                rule: APPEND.to_owned(),
                args: vec![Val::Str(line.to_owned())],
            })
            .collect(),
    }
}

/// Adapter over recorded observations of a Kayo leg.
struct LegAdapter {
    steps: std::vec::IntoIter<StepObservation>,
}

impl StepAdapter for LegAdapter {
    type State = Value;
    type Action = ActionPayload;
    type Event = Value;

    fn decode_state(&self, state: &Value) -> Result<Value, String> {
        Ok(state.clone())
    }

    fn encode_state(&self, state: &Value) -> Result<Value, String> {
        Ok(state.clone())
    }

    fn decode_action(&self, action: &ActionPayload) -> Result<ActionPayload, String> {
        Ok(action.clone())
    }

    fn encode_action(&self, action: &ActionPayload) -> Result<ActionPayload, String> {
        Ok(action.clone())
    }

    fn decode_event(&self, event: &Value) -> Result<Value, String> {
        Ok(event.clone())
    }

    fn encode_event(&self, event: &Value) -> Result<Value, String> {
        Ok(event.clone())
    }

    fn step(&mut self, state: &mut Value, _: &ActionPayload) -> Result<StepEffect<Value>, String> {
        let next = self.steps.next().ok_or("no observation is left")?;
        *state = next.state;
        Ok(StepEffect {
            events: next.events,
            outcome: next.outcome,
        })
    }
}

/// Creates one adapter endpoint per trace.
type Endpoint = Box<dyn Fn() -> Box<dyn AdapterEndpoint>>;

/// Subject compared with the reference.
enum Adapter {
    Leg(CompareLeg),
    #[cfg_attr(
        not(any(test, feature = "flow-adapters")),
        expect(
            dead_code,
            reason = "built-in adapters need the `flow-adapters` feature"
        )
    )]
    InProcess(String, Endpoint),
    Command(Vec<String>),
}

impl Adapter {
    fn parse(text: &str) -> Result<Self, CliError> {
        if let Ok(leg) = CompareLeg::parse_name(text) {
            return match leg {
                CompareLeg::CoreEval | CompareLeg::Tooling => {
                    Err(CliError::InvalidArgument(format!(
                        "--adapter {text}: the reference is core-eval, so this leg gives no comparison"
                    )))
                }
                leg => Ok(Self::Leg(leg)),
            };
        }
        if ["wasm", "mir", "evm"].contains(&text) {
            return builtin(text);
        }
        let argv: Vec<String> = text.split_whitespace().map(str::to_owned).collect();
        if argv.is_empty() {
            return Err(CliError::InvalidArgument("--adapter is empty".to_owned()));
        }
        Ok(Self::Command(argv))
    }

    fn label(&self) -> String {
        match self {
            Self::Leg(leg) => leg.as_str().to_owned(),
            Self::InProcess(name, _) => name.clone(),
            Self::Command(argv) => argv.join(" "),
        }
    }

    /// Steps `trace` and returns the classified result with the compared case.
    fn check(&self, spec: &Spec, trace: &Trace) -> Result<(DifferentialCase, Finding), String> {
        let case = match self {
            Self::Leg(leg) => spec.leg_case(&[CompareLeg::CoreEval, *leg], trace)?,
            Self::InProcess(..) | Self::Command(_) => spec.external_case(trace)?,
        };
        let in_process = |endpoint: &mut dyn AdapterEndpoint| {
            run_differential(&mut InProcessTransport(endpoint), &case)
        };
        let finding = match self {
            Self::Leg(leg) => in_process(&mut AdapterServer::new(LegAdapter {
                steps: case.kayo.get(leg).cloned().unwrap_or_default().into_iter(),
            })),
            Self::InProcess(_, endpoint) => in_process(&mut *endpoint()),
            Self::Command(argv) => {
                let process = ProcessSpec::new(&argv[0])
                    .args(&argv[1..])
                    .timeout(ADAPTER_DEADLINE);
                let mut child = StreamingChild::spawn(&process).map_err(|e| e.to_string())?;
                let input = child
                    .take_stdin()
                    .ok_or("the adapter has no standard input")?;
                let output = child
                    .take_stdout()
                    .ok_or("the adapter has no standard output")?;
                let mut transport = JsonlTransport::new(BufReader::new(output), input);
                let transport: &mut dyn AdapterTransport = &mut transport;
                run_differential(transport, &case)
            }
        };
        Ok((case, finding))
    }

    fn failure(&self, spec: &Spec, trace: &Trace) -> Result<Option<(BucketKey, Finding)>, String> {
        let (case, finding) = self.check(spec, trace)?;
        match &finding {
            Finding::Agree { .. } => Ok(None),
            Finding::Inconclusive { reason, .. } => Err(reason.clone()),
            Finding::Blamed { .. } | Finding::Undetermined { .. } => {
                Ok(Some((self.bucket(&case, &finding), finding)))
            }
        }
    }

    fn bucket(&self, case: &DifferentialCase, finding: &Finding) -> BucketKey {
        let (step, evidence) = match finding {
            Finding::Blamed { step, evidence, .. } => (*step, Some(evidence)),
            Finding::Undetermined { step, evidence, .. } => (Some(*step), Some(evidence)),
            Finding::Agree { .. } | Finding::Inconclusive { .. } => (None, None),
        };
        let compared = evidence.and_then(|e| {
            let reference = e.kayo.get(&CompareLeg::CoreEval)?;
            let other = match self {
                Self::Leg(leg) => e.kayo.get(leg)?,
                Self::InProcess(..) | Self::Command(_) => e.external.as_ref()?,
            };
            Some(difference(reference, other))
        });
        let rule = step
            .and_then(|i| case.actions.get(i))
            .map_or("", |a| a.rule.as_str());
        BucketKey::new(
            if step.is_some() { "step" } else { "echo" },
            (CompareLeg::CoreEval.as_str(), &self.label()),
            compared.as_deref().unwrap_or("adapter-fault"),
            rule,
        )
    }
}

#[cfg(feature = "flow-adapters")]
fn builtin(name: &str) -> Result<Adapter, CliError> {
    let missing = || CliError::InvalidArgument(format!("--adapter {name} is not available"));
    kayo_flow_adapters::builtin_adapter_endpoint(name).ok_or_else(missing)?;
    let owned = name.to_owned();
    Ok(Adapter::InProcess(
        name.to_owned(),
        Box::new(move || {
            kayo_flow_adapters::builtin_adapter_endpoint(&owned).expect("checked built-in adapter")
        }),
    ))
}

#[cfg(not(feature = "flow-adapters"))]
fn builtin(name: &str) -> Result<Adapter, CliError> {
    Err(CliError::InvalidArgument(format!(
        "--adapter {name} needs a kayo build with the `flow-adapters` feature"
    )))
}

/// Observable part in which two observations of one step differ, without their values.
fn difference(reference: &StepObservation, other: &StepObservation) -> String {
    let code = |outcome: &StepOutcome| match outcome {
        StepOutcome::Stepped => "stepped".to_owned(),
        StepOutcome::Refused { code } => format!("refused {code}"),
        StepOutcome::Incomplete { .. } => "incomplete".to_owned(),
    };
    if reference.outcome != other.outcome {
        return format!("{} / {}", code(&reference.outcome), code(&other.outcome));
    }
    if reference.state == other.state {
        return RETURNED.to_owned();
    }
    let empty = serde_json::Map::new();
    let fields = |v: &Value| v.as_object().unwrap_or(&empty).clone();
    let (a, b) = (fields(&reference.state), fields(&other.state));
    let names: BTreeSet<&String> = a
        .keys()
        .chain(b.keys())
        .filter(|k| a.get(*k) != b.get(*k))
        .collect();
    let names: Vec<&str> = names.into_iter().map(String::as_str).collect();
    format!("state {}", names.join(","))
}

/// Text between the literals of a corpus line, and the literals.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Template {
    /// One more element than `slots`.
    text: Vec<String>,
    slots: Vec<Slot>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Slot {
    quoted: bool,
    text: String,
}

impl Template {
    fn parse(line: &str) -> Self {
        let mut out = Self {
            text: vec![String::new()],
            slots: Vec::new(),
        };
        let mut rest = line;
        while let Some(c) = rest.chars().next() {
            let word = out
                .text
                .last()
                .is_some_and(|t| t.ends_with(|c: char| c.is_alphanumeric() || c == '_'));
            let len = if c == '"' {
                let mut escaped = false;
                rest[1..].char_indices().find_map(|(i, c)| {
                    let end = c == '"' && !escaped;
                    escaped = c == '\\' && !escaped;
                    end.then_some(i + 2)
                })
            } else if c.is_ascii_digit() && !word {
                Some(
                    rest.find(|c: char| !c.is_ascii_digit())
                        .unwrap_or(rest.len()),
                )
            } else {
                None
            };
            if let Some(len) = len {
                let quoted = c == '"';
                let text = if quoted {
                    &rest[1..len - 1]
                } else {
                    &rest[..len]
                };
                out.slots.push(Slot {
                    quoted,
                    text: text.to_owned(),
                });
                out.text.push(String::new());
                rest = &rest[len..];
            } else {
                if let Some(text) = out.text.last_mut() {
                    text.push(c);
                }
                rest = &rest[c.len_utf8()..];
            }
        }
        out
    }

    fn render(&self, slots: &[String]) -> String {
        let mut out = self.text[0].clone();
        for ((slot, value), text) in self.slots.iter().zip(slots).zip(&self.text[1..]) {
            if slot.quoted {
                let _ = write!(out, "\"{value}\"");
            } else {
                out.push_str(value);
            }
            out.push_str(text);
        }
        out
    }
}

/// Parameter name, type and value of one argument.
type Argument = (String, TypeExpr, Val);

/// Generated traces of one subject.
struct Generated {
    traces: Vec<Trace>,
    draws: usize,
    reused: usize,
}

/// Chooses actions of one subject.
struct Generator<'a> {
    spec: &'a Spec,
    /// Fresh values by type; for source lines, by [`slot_type`].
    fresh: HashMap<TypeExpr, Vec<Val>>,
    starts: Vec<Tapes>,
    templates: Vec<Template>,
    rejected: Option<CanonicalOutcome>,
}

/// Pool type of a source literal.
const fn slot_type(quoted: bool) -> TypeExpr {
    if quoted { TypeExpr::Str } else { TypeExpr::Int }
}

impl<'a> Generator<'a> {
    fn new(spec: &'a Spec) -> Result<Self, String> {
        let mut out = Self {
            spec,
            fresh: HashMap::new(),
            starts: vec![Tapes::new()],
            templates: Vec::new(),
            rejected: None,
        };
        match &spec.subject {
            Subject::Machine { machine, .. } => {
                let types = TypeGen::new(&spec.core);
                let samples = |ty: &TypeExpr| -> Vec<Val> {
                    let mut vals = types.samples(ty, SAMPLE_DEPTH, SAMPLES_PER_TYPE);
                    vals.retain(|v| literal(v).is_some());
                    vals
                };
                for (_, ty) in machine.rules.iter().flat_map(parameters) {
                    out.fresh.entry(ty.clone()).or_insert_with(|| samples(ty));
                }
                out.starts = test_runs(&spec.core, machine)
                    .into_iter()
                    .map(|c| c.tapes)
                    .collect();
                out.starts
                    .retain(|t| t.values().all(|v| literal(v).is_some()));
                out.starts.dedup();
                if out.starts.is_empty() {
                    let columns: Vec<(String, Vec<Val>)> = machine
                        .tapes
                        .iter()
                        .map(|t| (t.name.clone(), samples(&t.ty)))
                        .collect();
                    if let Some((name, _)) = columns.iter().find(|(_, vals)| vals.is_empty()) {
                        return Err(format!(
                            "tape `{name}` has no generated value; add a `test` that starts the machine"
                        ));
                    }
                    out.starts = (0..SAMPLES_PER_TYPE)
                        .map(|i| {
                            columns
                                .iter()
                                .map(|(n, vals)| (n.clone(), vals[i % vals.len()].clone()))
                                .collect()
                        })
                        .collect();
                }
            }
            Subject::Source { lines, .. } => {
                let probe = source_trace(["\u{1}"]);
                out.rejected = spec
                    .outcomes(&[CompareLeg::CoreEval], &[probe])?
                    .concat()
                    .pop();
                let alone: Vec<Trace> = lines.iter().map(|l| source_trace([l.as_str()])).collect();
                let outcomes = spec.outcomes(&[CompareLeg::CoreEval], &alone)?.concat();
                for (line, outcome) in lines.iter().zip(&outcomes) {
                    let accepted = matches!(outcome, CanonicalOutcome::Finished { .. })
                        && Some(outcome) != out.rejected.as_ref();
                    if accepted {
                        out.templates.push(Template::parse(line));
                    }
                }
                if out.templates.is_empty() {
                    return Err("no corpus line is a complete input".to_owned());
                }
                for slot in out.templates.iter().flat_map(|t| &t.slots) {
                    let values = out.fresh.entry(slot_type(slot.quoted)).or_default();
                    ReusePool::push(values, &Val::Str(slot.text.clone()));
                }
            }
        }
        Ok(out)
    }

    /// One action and the pool entries of its arguments.
    fn action(&self, rng: &mut Rng, pool: &mut ReusePool) -> Option<(Step, Vec<Argument>)> {
        if let Subject::Machine { machine, .. } = &self.spec.subject {
            let rules: Vec<&RuleDecl> = machine.rules.iter().filter(|r| is_input_rule(r)).collect();
            let rule = rng.pick(&rules)?;
            let used = parameters(rule)
                .into_iter()
                .map(|(name, ty)| {
                    let val = pool.draw(rng, name, ty, &self.fresh[ty])?;
                    Some((name.clone(), ty.clone(), val))
                })
                .collect::<Option<Vec<_>>>()?;
            let step = Step {
                rule: rule.name.clone(),
                args: used.iter().map(|(.., v)| v.clone()).collect(),
            };
            return Some((step, used));
        }
        let template = rng.pick(&self.templates)?;
        let mut used = Vec::new();
        let mut slots = Vec::new();
        for (i, slot) in template.slots.iter().enumerate() {
            let ty = slot_type(slot.quoted);
            let name = format!("{}{i}", template.text[0].trim());
            let val = pool.draw(rng, &name, &ty, &self.fresh[&ty])?;
            let Val::Str(text) = &val else { return None };
            slots.push(text.clone());
            used.push((name, ty, val));
        }
        let step = Step {
            rule: APPEND.to_owned(),
            args: vec![Val::Str(template.render(&slots))],
        };
        Some((step, used))
    }

    fn trace(&self, rng: &mut Rng, len: usize, pool: &mut ReusePool) -> Option<Trace> {
        let core = &self.spec.core;
        let mut trace = Trace {
            init: rng.pick(&self.starts)?.clone(),
            steps: Vec::new(),
        };
        if let Subject::Machine { machine, .. } = &self.spec.subject {
            for tape in &machine.tapes {
                if let Some(v) = trace.init.get(&tape.name) {
                    pool.observe(core, &tape.ty, v);
                }
            }
        }
        for _ in 0..len * ATTEMPTS_PER_STEP {
            if trace.steps.len() == len {
                break;
            }
            let Some((step, used)) = self.action(rng, pool) else {
                continue;
            };
            trace.steps.push(step);
            match self.spec.last(&trace, self.rejected.as_ref()) {
                Ok(Last::Stepped { returned }) => {
                    for (name, ty, val) in &used {
                        pool.observe_argument(core, name, ty, val);
                    }
                    for (ty, val) in &returned {
                        pool.observe(core, ty, val);
                        if let (Subject::Source { .. }, Val::Str(s)) = (&self.spec.subject, val)
                            && s.bytes().all(|b| b.is_ascii_digit())
                        {
                            pool.observe(core, &slot_type(false), val);
                        }
                    }
                }
                Ok(Last::Refused) if rng.next().is_multiple_of(KEEP_REFUSAL) => break,
                Ok(Last::Refused) | Err(_) => {
                    trace.steps.pop();
                }
            }
        }
        (!trace.steps.is_empty()).then_some(trace)
    }

    fn run(&self, seed: u64, trials: usize, max: usize) -> Generated {
        let mut rng = Rng(seed);
        let min = MIN_STEPS.min(max);
        let mut out = Generated {
            traces: Vec::new(),
            draws: 0,
            reused: 0,
        };
        for _ in 0..trials {
            let len = min + rng.below(max - min + 1);
            let mut pool = ReusePool::default();
            out.traces.extend(self.trace(&mut rng, len, &mut pool));
            out.draws += pool.draws;
            out.reused += pool.reused;
        }
        out
    }
}

/// Removes steps, then shrinks values, while the failure stays in `key`.
///
/// Every occurrence of a value shrinks together, so that steps keep naming the same key.
fn reduce(adapter: &Adapter, spec: &Spec, trace: &Trace, key: &BucketKey) -> Trace {
    let fails =
        |t: &Trace| matches!(adapter.failure(spec, t), Ok(Some((found, _))) if found == *key);
    let steps = reduce_trace(&trace.steps, |steps| {
        !steps.is_empty() && fails(&trace.with_steps(steps.to_vec()))
    });
    let mut cur = trace.with_steps(steps);
    let mut budget = MAX_VALUE_REDUCTIONS;
    let mut values: Vec<Val> = Vec::new();
    for v in cur.steps.iter().flat_map(|s| &s.args) {
        ReusePool::push(&mut values, v);
    }
    for old in values {
        let replaced = |new: &Val| {
            let mut next = cur.clone();
            for arg in next.steps.iter_mut().flat_map(|s| &mut s.args) {
                if *arg == old {
                    arg.clone_from(new);
                }
            }
            next
        };
        let new = reduce_val(&old, |candidate| {
            if *candidate == old {
                return true;
            }
            if budget == 0 {
                return false;
            }
            budget -= 1;
            fails(&replaced(candidate))
        });
        cur = replaced(&new);
    }
    cur
}

/// Result of fuzzing one subject.
#[derive(Debug, Serialize)]
struct Campaign {
    /// Machine or evaluation function.
    subject: String,
    /// Generated traces.
    traces: usize,
    /// Actions in all traces.
    steps: usize,
    /// Traces without a difference.
    agreed: usize,
    /// Traces that could not be compared, by reason.
    inconclusive: BTreeMap<String, usize>,
    /// Arguments drawn.
    draws: usize,
    /// Arguments that repeat a value of an earlier step.
    reused: usize,
    /// Rules whose returned value was not compared.
    unobserved: Vec<String>,
    /// Failures by bucket.
    buckets: Vec<FailureBucket>,
    #[serde(skip)]
    findings: Vec<FuzzFinding>,
}

fn fuzz_subject(spec: &Spec, adapter: &Adapter, args: &FuzzArgs) -> Result<Campaign, String> {
    let generated = Generator::new(spec)?.run(args.seed, args.trials, args.steps);
    let traces = &generated.traces;
    let mut out = Campaign {
        subject: spec.name().to_owned(),
        traces: traces.len(),
        steps: traces.iter().map(|t| t.steps.len()).sum(),
        agreed: 0,
        inconclusive: BTreeMap::new(),
        draws: generated.draws,
        reused: generated.reused,
        unobserved: match (&spec.subject, adapter) {
            (Subject::Machine { unobserved, .. }, Adapter::Leg(_)) => unobserved.clone(),
            _ => Vec::new(),
        },
        buckets: Vec::new(),
        findings: Vec::new(),
    };
    // The outcome of a whole trace contains every state, so one batch finds the traces to step.
    let whole: Vec<Result<bool, String>> = match adapter {
        Adapter::Leg(leg) => {
            let outcomes = spec.outcomes(&[CompareLeg::CoreEval, *leg], traces)?;
            let [reference, other] = &outcomes[..] else {
                return Err("a leg returned no outcomes".to_owned());
            };
            let compare = |(a, b): (&CanonicalOutcome, &CanonicalOutcome)| match [a, b]
                .into_iter()
                .find(|o| !o.is_completed())
            {
                Some(outcome) => Err(format!("{outcome:?}")),
                None => Ok(a == b),
            };
            reference.iter().zip(other).map(compare).collect()
        }
        Adapter::InProcess(..) | Adapter::Command(_) => vec![Ok(false); traces.len()],
    };
    let mut failures: Vec<(BucketKey, &Trace)> = Vec::new();
    for (trace, whole) in traces.iter().zip(whole) {
        let failure = match whole {
            Ok(true) => Ok(None),
            Ok(false) => adapter.failure(spec, trace),
            Err(reason) => Err(reason),
        };
        match failure {
            Ok(None) => out.agreed += 1,
            Ok(Some((key, _))) => failures.push((key, trace)),
            Err(reason) => *out.inconclusive.entry(reason).or_default() += 1,
        }
    }
    let mut shortest: BTreeMap<&BucketKey, &Trace> = BTreeMap::new();
    for (key, trace) in &failures {
        let best = shortest.entry(key).or_insert(trace);
        if trace.steps.len() < best.steps.len() {
            *best = trace;
        }
    }
    let reduced: BTreeMap<BucketKey, Trace> = shortest
        .into_iter()
        .map(|(key, trace)| (key.clone(), reduce(adapter, spec, trace, key)))
        .collect();
    let witness = |trace: &Trace| spec.expression(trace).unwrap_or_default();
    out.buckets = bucket_failures(
        failures
            .iter()
            .map(|(key, _)| (key.clone(), witness(&reduced[key]))),
    );
    for bucket in &out.buckets {
        let trace = &reduced[&bucket.key];
        let (_, finding) = adapter.check(spec, trace)?;
        let id = FuzzFinding::derive_id(&bucket.key, &bucket.witness);
        out.findings.push(FuzzFinding {
            schema: FINDING_SCHEMA.to_owned(),
            source: spec
                .source(&id, trace)
                .ok_or("a value has no Kayo literal")?,
            id,
            kind: spec.kind(),
            subject: spec.name().to_owned(),
            adapter: adapter.label(),
            seed: args.seed,
            count: bucket.count,
            bucket: bucket.key.clone(),
            finding,
        });
    }
    Ok(out)
}

/// Lines of the single-file cases of `manifest`, without blank lines and repetitions.
fn corpus_lines(base: &Path, manifest: &KayoFlowManifest) -> Result<Vec<String>, CliError> {
    let mut seen = BTreeSet::new();
    let mut lines = Vec::new();
    for case in manifest
        .cases
        .iter()
        .filter(|c| !c.file.as_os_str().is_empty())
    {
        for line in std::fs::read_to_string(base.join(&case.file))?.lines() {
            if !line.trim().is_empty() && seen.insert(line.to_owned()) {
                lines.push(line.to_owned());
            }
        }
    }
    Ok(lines)
}

/// Makes the input rules of `machine` emit the value they return.
fn emit_returns(core: &CoreProgram, machine: &CoreMachine) -> Result<CoreProgram, LangError> {
    core.try_reseal(|d| {
        for m in d.machines.iter_mut().filter(|m| m.name == machine.name) {
            for rule in &mut m.rules {
                if is_input_rule(rule) && returns_value(rule) {
                    m.emits = m.emits.take().or_else(|| rule.ret_ty.clone());
                    rule.where_clauses
                        .extend(rule.ret_expr.clone().map(WhereClause::Emit));
                }
            }
        }
    })
}

fn machine_subject(core: &CoreProgram, machine: &CoreMachine) -> Result<Subject, CliError> {
    let returning: Vec<&RuleDecl> = machine
        .rules
        .iter()
        .filter(|r| is_input_rule(r) && returns_value(r))
        .collect();
    let types: BTreeSet<String> = returning
        .iter()
        .filter_map(|r| r.ret_ty.as_ref())
        .chain(&machine.emits)
        .map(|ty| format!("{ty:?}"))
        .collect();
    let unobserved = if types.len() > 1 {
        returning.iter().map(|r| r.name.clone()).collect()
    } else {
        Vec::new()
    };
    Ok(Subject::Machine {
        machine: Box::new(machine.clone()),
        observed: Box::new(emit_returns(core, machine)?),
        unobserved,
    })
}

/// Subjects of `target` and the directory that contains it.
fn load_specs(target: &Path) -> Result<(Vec<Spec>, PathBuf), CliError> {
    let resolved = resolve_hillclimb_manifest(target);
    let is_flow = resolved.is_file() && is_kayo_flow_manifest(&resolved)?;
    let base = if resolved.is_dir() {
        resolved.clone()
    } else {
        resolved.parent().map(Path::to_path_buf).unwrap_or_default()
    };
    let (entry, source) = if is_flow {
        let manifest = KayoFlowManifest::load(&resolved)?;
        let source = match manifest.spec.driver.as_str() {
            "source" => Some(Subject::Source {
                eval: manifest.primary_source_eval().to_owned(),
                lines: corpus_lines(&base, &manifest)?,
            }),
            "kayo-tests" => None,
            driver => {
                return Err(CliError::InvalidArgument(format!(
                    "kayo fuzz does not generate inputs for driver `{driver}`"
                )));
            }
        };
        (base.join(&manifest.spec.entry), source)
    } else {
        (resolved, None)
    };
    let package = load_package(&entry)?;
    let subjects = match source {
        Some(source) => vec![source],
        None => package
            .core
            .machines
            .iter()
            .filter(|m| m.generic_params.is_empty() && m.rules.iter().any(is_input_rule))
            .map(|m| machine_subject(&package.core, m))
            .collect::<Result<_, _>>()?,
    };
    if subjects.is_empty() {
        return Err(CliError::InvalidArgument(format!(
            "{} has no machine with an input rule",
            target.display()
        )));
    }
    let spec = |subject| Spec {
        program: package.program.clone(),
        core: package.core.clone(),
        subject,
    };
    Ok((subjects.into_iter().map(spec).collect(), base))
}

/// Report of `kayo fuzz`.
#[derive(Debug, Serialize)]
struct FuzzReport {
    schema: &'static str,
    /// `agreed`, `failed`, or `inconclusive`.
    verdict: &'static str,
    adapter: String,
    seed: u64,
    campaigns: Vec<Campaign>,
    /// Machines that were not fuzzed, with the reason.
    skipped: BTreeMap<String, String>,
    /// Persisted finding files.
    findings: Vec<PathBuf>,
    promoted: Vec<Promotion>,
    /// Findings that `--promote` refused, with the reason.
    not_promoted: BTreeMap<String, String>,
}

impl FuzzReport {
    fn render(&self) -> String {
        let mut out = format!(
            "fuzz [{}] seed={}: {}\n",
            self.adapter,
            self.seed,
            self.verdict.to_uppercase()
        );
        for c in &self.campaigns {
            let _ = writeln!(
                out,
                "  {}: {} trace(s), {} step(s), {} agreed, {}/{} argument(s) reused",
                c.subject, c.traces, c.steps, c.agreed, c.reused, c.draws
            );
            for (reason, n) in &c.inconclusive {
                let _ = writeln!(out, "    {n} not compared: {reason}");
            }
            for rule in &c.unobserved {
                let _ = writeln!(out, "    returned value of `{rule}` not compared");
            }
            for b in &c.buckets {
                let _ = writeln!(
                    out,
                    "    {} failure(s) [{} {} {} {}]: {}",
                    b.count,
                    b.key.phase,
                    b.key.leg_pair,
                    b.key.error_code,
                    b.key.ast_head,
                    b.witness
                );
            }
        }
        for (name, reason) in &self.skipped {
            let _ = writeln!(out, "  {name}: skipped, {reason}");
        }
        for path in &self.findings {
            let _ = writeln!(out, "  finding {}", path.display());
        }
        for p in &self.promoted {
            let _ = writeln!(
                out,
                "  promoted {} into {}",
                p.obligation.id,
                p.manifest.display()
            );
        }
        for (id, reason) in &self.not_promoted {
            let _ = writeln!(out, "  not promoted {id}: {reason}");
        }
        out
    }
}

fn fuzz(args: &FuzzArgs, adapter: &Adapter) -> Result<FuzzReport, CliError> {
    let (specs, base) = load_specs(&args.target)?;
    let mut report = FuzzReport {
        schema: "kayo-fuzz/1",
        verdict: "inconclusive",
        adapter: adapter.label(),
        seed: args.seed,
        campaigns: Vec::new(),
        skipped: BTreeMap::new(),
        findings: Vec::new(),
        promoted: Vec::new(),
        not_promoted: BTreeMap::new(),
    };
    let dir = base.join(".kayo-fuzz");
    for spec in &specs {
        let campaign = match fuzz_subject(spec, adapter, args) {
            Ok(campaign) => campaign,
            Err(reason) => {
                report.skipped.insert(spec.name().to_owned(), reason);
                continue;
            }
        };
        for finding in &campaign.findings {
            let path = persist_finding(&dir, finding)?;
            if args.export_debug_rust {
                std::fs::write(
                    path.with_extension("debug.rs"),
                    export_debug_rust_repro(finding),
                )?;
            }
            report.findings.push(path);
            if let Some(manifest) = &args.promote {
                let promoted = match spec.unpinnable(&finding.bucket) {
                    Some(reason) => Err(reason),
                    None => promote_finding(&resolve_hillclimb_manifest(manifest), finding)
                        .map_err(|e| e.to_string()),
                };
                match promoted {
                    Ok(promotion) => report.promoted.push(promotion),
                    Err(reason) => {
                        report.not_promoted.insert(finding.id.clone(), reason);
                    }
                }
            }
        }
        report.campaigns.push(campaign);
    }
    let all_compared = report.skipped.is_empty()
        && report
            .campaigns
            .iter()
            .all(|c| c.agreed > 0 && c.agreed == c.traces);
    report.verdict = if !report.findings.is_empty() {
        "failed"
    } else if all_compared {
        "agreed"
    } else {
        "inconclusive"
    };
    Ok(report)
}

fn replay(target: &Path, finding: &FuzzFinding, adapter: &Adapter) -> Result<(), CliError> {
    let stale = |e: StaleFinding| CliError::PolicyViolation(e.to_string());
    // A specification that no longer loads makes the finding stale, not unreadable.
    let specs = load_specs(target);
    replay_persisted_finding(
        finding,
        |finding| {
            let failed = |detail: String| LangError::Backend {
                backend: "fuzz",
                detail,
            };
            let (specs, _) = specs.map_err(|e| failed(e.to_string()))?;
            let spec = specs
                .into_iter()
                .find(|s| s.name() == finding.subject && s.kind() == finding.kind)
                .ok_or_else(|| {
                    failed(format!("the target has no subject `{}`", finding.subject))
                })?;
            let trace = spec.trace_of(finding)?;
            Ok((spec, trace))
        },
        |(spec, trace)| Ok(adapter.failure(&spec, &trace)?.map(|(key, _)| key)),
    )
    .map_err(stale)
}

/// Executes `kayo fuzz` and returns `(clean_exit, rendered_output)`.
///
/// A campaign exits cleanly only when every trace was compared and agreed.
/// A replay exits cleanly only when the recorded failure appears again.
///
/// # Errors
/// Returns [`CliError`] on an invalid target or adapter, and for a stale finding.
pub fn run(args: &FuzzArgs, json: bool) -> Result<(bool, String), CliError> {
    if let Some(path) = &args.replay {
        let finding = load_finding(path).map_err(|e| CliError::PolicyViolation(e.to_string()))?;
        let adapter = Adapter::parse(args.adapter.as_deref().unwrap_or(&finding.adapter))?;
        replay(&args.target, &finding, &adapter)?;
        if args.export_debug_rust {
            std::fs::write(
                path.with_extension("debug.rs"),
                export_debug_rust_repro(&finding),
            )?;
        }
        let out = if json {
            let mut out = serde_json::to_string_pretty(&json!({
                "schema": "kayo-fuzz-replay/1", "id": finding.id, "verdict": "reproduced",
            }))?;
            out.push('\n');
            out
        } else {
            format!(
                "replay {}: REPRODUCED\n  {}\n",
                finding.id,
                finding.source.trim_end()
            )
        };
        return Ok((true, out));
    }
    let adapter = Adapter::parse(
        args.adapter
            .as_deref()
            .unwrap_or(CompareLeg::Native.as_str()),
    )?;
    let report = fuzz(args, &adapter)?;
    let clean = report.verdict == "agreed" && report.not_promoted.is_empty();
    if json {
        let mut out = serde_json::to_string_pretty(&report)?;
        out.push('\n');
        return Ok((clean, out));
    }
    Ok((clean, report.render()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use kayo_dsl::lang::audit::load_flow_audit_metadata;
    use std::fs;

    const SPEC: &str = "machine Store {
    tapes { store: Map<U64, U64>, read: Option<U64> }
    rule put(k: U64, v: U64) { store: s => Map::insert(s, k, v) }
    rule delete(k: U64) { store: s => Map::remove(s, k) }
    rule get(k: U64) { store: s, read: _ => Map::get(s, k) }
    rule peek(k: U64) -> Option<U64> { store: s } where { Map::get(s, k) }
}
test empty { Store::init({ store: Map::empty(), read: Option::None }) }
";
    const MANIFEST: &str = "# Store regressions
[spec]
entry = \"main.kayo\"

[[subject]]
kind = \"core-eval\"

[[subject]]
kind = \"native\"

[[subject]]
kind = \"expected\"
role = \"oracle\"

[[case]]
id = \"empty\"
file = \"empty\"
";

    #[derive(Clone, Copy, PartialEq)]
    enum Bug {
        No,
        /// `get` reads a deleted entry.
        ReadsDeleted,
        /// `peek` returns a deleted entry.
        PeeksDeleted,
        /// The internal action has no last input.
        DropsInput,
    }

    struct Store {
        deleted: Vec<Value>,
        bug: Bug,
    }

    fn some(value: &Value) -> Value {
        json!({ "tag": "Some", "value": value })
    }

    impl StepAdapter for Store {
        type State = Value;
        type Action = ActionPayload;
        type Event = Value;

        fn decode_state(&self, state: &Value) -> Result<Value, String> {
            Ok(state.clone())
        }

        fn encode_state(&self, state: &Value) -> Result<Value, String> {
            Ok(state.clone())
        }

        fn decode_action(&self, action: &ActionPayload) -> Result<ActionPayload, String> {
            let mut action = action.clone();
            if self.bug == Bug::DropsInput {
                action.inputs.pop();
            }
            Ok(action)
        }

        fn encode_action(&self, action: &ActionPayload) -> Result<ActionPayload, String> {
            Ok(action.clone())
        }

        fn decode_event(&self, event: &Value) -> Result<Value, String> {
            Ok(event.clone())
        }

        fn encode_event(&self, event: &Value) -> Result<Value, String> {
            Ok(event.clone())
        }

        fn step(
            &mut self,
            state: &mut Value,
            action: &ActionPayload,
        ) -> Result<StepEffect<Value>, String> {
            let entries = state
                .pointer_mut("/store/#map")
                .and_then(Value::as_array_mut);
            let entries = entries.ok_or("state has no `store` map")?;
            let key = action.inputs[0].clone();
            let at = entries.iter().position(|e| e[0] == key);
            let mut events = Vec::new();
            match action.rule.as_str() {
                "put" => {
                    let entry = json!([key, action.inputs[1]]);
                    match at {
                        Some(i) => entries[i] = entry,
                        None => entries.push(entry),
                    }
                    entries.sort_by_key(|e| {
                        e[0]["#bigint"].as_str().and_then(|n| n.parse::<u64>().ok())
                    });
                }
                "delete" => self.deleted.extend(at.map(|i| entries.remove(i))),
                rule @ ("get" | "peek") => {
                    let bug = if rule == "get" {
                        Bug::ReadsDeleted
                    } else {
                        Bug::PeeksDeleted
                    };
                    let old = self
                        .deleted
                        .iter()
                        .rfind(|e| self.bug == bug && e[0] == key);
                    let found = at.map(|i| &entries[i]).or(old).map_or_else(
                        || json!({ "tag": "None", "value": { "#tup": [] } }),
                        |e| some(&e[1]),
                    );
                    if rule == "get" {
                        state["read"] = found;
                    } else {
                        events.push(found);
                    }
                }
                rule => return Err(format!("no rule `{rule}`")),
            }
            Ok(StepEffect {
                events,
                outcome: StepOutcome::Stepped,
            })
        }
    }

    fn store(bug: Bug) -> Adapter {
        let endpoint: Endpoint = Box::new(move || {
            Box::new(AdapterServer::new(Store {
                deleted: Vec::new(),
                bug,
            }))
        });
        Adapter::InProcess("store".to_owned(), endpoint)
    }

    fn flow() -> (tempfile::TempDir, FuzzArgs) {
        let dir = tempfile::tempdir().expect("tempdir");
        fs::write(dir.path().join("main.kayo"), SPEC).expect("spec");
        let target = dir.path().join("hillclimb.toml");
        fs::write(&target, MANIFEST).expect("manifest");
        let args = FuzzArgs {
            target,
            steps: 20,
            trials: 40,
            seed: 1,
            adapter: None,
            promote: None,
            replay: None,
            export_debug_rust: false,
        };
        (dir, args)
    }

    #[test]
    fn fuzz_promotes_the_smallest_key_reuse_trace_once() {
        let (dir, mut args) = flow();
        args.promote = Some(args.target.clone());
        args.export_debug_rust = true;
        let report = fuzz(&args, &store(Bug::ReadsDeleted)).expect("fuzz");
        assert_eq!(report.verdict, "failed", "{}", report.render());

        let [campaign] = &report.campaigns[..] else {
            panic!("{}", report.render());
        };
        let [bucket] = &campaign.buckets[..] else {
            panic!("{}", report.render());
        };
        assert!(bucket.count > 1, "{bucket:?}");
        assert_eq!(bucket.key.ast_head, "get");
        assert_eq!(
            bucket.witness,
            "Store::init({ read: Option::None, store: Map::empty() }).put(0, 0).delete(0).get(0)"
        );

        let [promotion] = &report.promoted[..] else {
            panic!("{}", report.render());
        };
        let meta = load_flow_audit_metadata(&args.target).expect("metadata");
        assert_eq!(meta.obligation, [promotion.obligation.clone()]);
        assert!(
            promotion.obligation.found_by.is_some() && promotion.obligation.rationale.is_some()
        );
        let manifest = KayoFlowManifest::load(&args.target).expect("manifest");
        assert_eq!(manifest.cases.len(), 2);
        assert_eq!(
            manifest.cases[1].expect.as_deref(),
            Some(promotion.expect.as_str())
        );
        let text = fs::read_to_string(&args.target).expect("text");
        assert!(
            text.starts_with(MANIFEST) && !text.contains("#[test]"),
            "{text}"
        );
        assert!(report.findings[0].starts_with(dir.path()));
        assert!(report.findings[0].with_extension("debug.rs").is_file());

        // The promoted test is part of the specification now, and the next campaign still runs.
        let again = fuzz(&args, &store(Bug::ReadsDeleted)).expect("fuzz");
        assert_eq!(again.not_promoted.len(), 1, "{}", again.render());
    }

    #[test]
    fn fuzz_does_not_promote_a_difference_that_a_test_cannot_show() {
        let (_dir, mut args) = flow();
        args.promote = Some(args.target.clone());
        let report = fuzz(&args, &store(Bug::PeeksDeleted)).expect("fuzz");
        let [bucket] = &report.campaigns[0].buckets[..] else {
            panic!("{}", report.render());
        };
        assert!(
            bucket.witness.ends_with(".put(0, 0).delete(0).peek(0)"),
            "{bucket:?}"
        );
        assert!(report.promoted.is_empty(), "{}", report.render());
        let reason = report.not_promoted.values().next().expect("reason");
        assert!(reason.contains("`peek` returns"), "{reason}");
        let text = fs::read_to_string(&args.target).expect("text");
        assert_eq!(text, MANIFEST);
    }

    #[test]
    fn fuzz_legs_compare_returned_values() {
        let (_dir, args) = flow();
        let (specs, _) = load_specs(&args.target).expect("specs");
        let val = |n: u8| Val::Int(kayo_dsl::lang::core_ir::IntWidth::U64, n.into());
        let step = |rule: &str, args: &[Val]| Step {
            rule: rule.to_owned(),
            args: args.to_vec(),
        };
        let trace = Trace {
            init: Tapes::from([
                ("store".to_owned(), Val::Map(BTreeMap::new().into())),
                ("read".to_owned(), Val::None),
            ]),
            steps: vec![step("put", &[val(1), val(2)]), step("peek", &[val(1)])],
        };
        let legs = [CompareLeg::CoreEval, CompareLeg::Native];
        for outcome in specs[0]
            .outcomes(&legs, &[trace])
            .expect("outcomes")
            .concat()
        {
            let CanonicalOutcome::Finished { value } = outcome else {
                panic!("{outcome:?}");
            };
            assert!(value.contains("event=some(some(int(2)))"), "{value}");
        }
    }

    #[test]
    fn fuzz_replay_of_a_stale_finding_fails() {
        let (dir, args) = flow();
        let report = fuzz(&args, &store(Bug::ReadsDeleted)).expect("fuzz");
        let finding = load_finding(&report.findings[0]).expect("finding");
        replay(&args.target, &finding, &store(Bug::ReadsDeleted)).expect("reproduces");

        let stale = |finding: &FuzzFinding, text: &str| {
            let err = replay(&args.target, finding, &store(Bug::No))
                .expect_err("stale")
                .to_string();
            assert!(err.contains("StaleFinding") && err.contains(text), "{err}");
        };
        stale(&finding, "reproduce");
        let mut broken = finding.clone();
        broken.source = broken.source.replace(".delete(", ".delete((");
        stale(&broken, "parse");
        let spec = SPEC.replace("rule delete(", "rule remove(");
        fs::write(dir.path().join("main.kayo"), spec).expect("spec");
        stale(&finding, "check");
    }

    #[test]
    fn fuzz_agrees_with_a_correct_store() {
        let (_dir, args) = flow();
        let report = fuzz(&args, &store(Bug::No)).expect("fuzz");
        assert_eq!(report.verdict, "agreed", "{}", report.render());
        let c = &report.campaigns[0];
        assert_eq!((c.traces, c.agreed), (args.trials, args.trials));
        assert!(c.steps >= MIN_STEPS * c.traces);
    }

    #[test]
    fn fuzz_compares_a_machine_with_the_native_leg() {
        let (_dir, args) = flow();
        let report = fuzz(&args, &Adapter::Leg(CompareLeg::Native)).expect("fuzz");
        assert_eq!(report.verdict, "agreed", "{}", report.render());
    }

    #[test]
    fn fuzz_blames_an_adapter_that_fails_the_echo_check() {
        let (_dir, mut args) = flow();
        args.promote = Some(args.target.clone());
        let report = fuzz(&args, &store(Bug::DropsInput)).expect("fuzz");
        assert_eq!(report.verdict, "failed", "{}", report.render());
        assert_eq!(report.campaigns[0].buckets[0].key.phase, "echo");
        assert!(
            report.promoted.is_empty() && report.not_promoted.len() == 1,
            "{}",
            report.render()
        );
    }

    #[test]
    fn fuzz_without_a_comparison_is_not_clean() {
        let (_dir, mut args) = flow();
        args.adapter = Some("/nonexistent/kayo-adapter".to_owned());
        args.trials = 2;
        let (clean, out) = run(&args, false).expect("run");
        assert!(!clean && out.contains("INCONCLUSIVE"), "{out}");
        for name in ["core-eval", " "] {
            args.adapter = Some(name.to_owned());
            assert!(run(&args, false).is_err(), "{name}");
        }
        assert!(positive("0").is_err());
    }

    #[test]
    fn fuzz_pool_reuses_seven_of_ten_arguments() {
        let core = elaborate_spec(SPEC).expect("core");
        let mut pool = ReusePool::default();
        let mut rng = Rng(3);
        pool.observe_argument(&core, "k", &TypeExpr::Int, &Val::Z(7.into()));
        let fresh = [Val::Z(1.into())];
        let reused = (0..10_000)
            .filter(|_| pool.draw(&mut rng, "k", &TypeExpr::Int, &fresh) == Some(Val::Z(7.into())))
            .count();
        assert!((6_800..7_200).contains(&reused), "{reused}");
        assert_eq!((pool.draws, pool.reused), (10_000, reused));
    }

    #[test]
    fn fuzz_template_keeps_the_text_around_literals() {
        let line = r#"match "a\"b" x86 12 "y"  // 3"#;
        let template = Template::parse(line);
        let slots: Vec<String> = template.slots.iter().map(|s| s.text.clone()).collect();
        assert_eq!(slots, [r#"a\"b"#, "12", "y", "3"]);
        assert_eq!(template.render(&slots), line);
    }

    #[test]
    fn fuzz_promotes_a_source_finding_as_a_corpus_file() {
        let dir = tempfile::tempdir().expect("tempdir");
        fs::create_dir(dir.path().join("corpus")).expect("corpus");
        fs::write(dir.path().join("corpus/a.txt"), "put 1\nget 1\n").expect("case");
        let spec = "fn eval_source(s: Str) -> Result<Str, Str> { Result::Ok(s) }";
        fs::write(dir.path().join("main.kayo"), spec).expect("spec");
        let target = dir.path().join("hillclimb.toml");
        let manifest = "[spec]
entry = \"main.kayo\"
driver = \"source\"

[[case]]
id = \"a\"
file = \"corpus/a.txt\"
expect = \"ok:put 1\\nget 1\\n\"
";
        fs::write(&target, manifest).expect("manifest");
        let (_store, mut args) = flow();
        args.promote = Some(target.clone());
        args.target = target;
        args.trials = 5;
        let lost = StepObservation {
            state: json!({ "outcome": "lost" }),
            events: Vec::new(),
            outcome: StepOutcome::Stepped,
        };
        let endpoint: Endpoint = Box::new(move || {
            let steps = vec![lost.clone(); 50].into_iter();
            Box::new(AdapterServer::new(LegAdapter { steps }))
        });
        let report = fuzz(&args, &Adapter::InProcess("lost".to_owned(), endpoint)).expect("fuzz");
        let [promotion] = &report.promoted[..] else {
            panic!("{}", report.render());
        };
        let finding = load_finding(&report.findings[0]).expect("finding");
        assert_eq!(finding.source.lines().count(), 1, "{finding:?}");
        let file = &promotion.corpus_file;
        assert_eq!(
            fs::read_to_string(dir.path().join(file)).expect("case"),
            finding.source
        );
        let meta = load_flow_audit_metadata(&args.target).expect("metadata");
        assert_eq!(meta.obligation, [promotion.obligation.clone()]);
    }

    fn package_agrees(name: &str) {
        let (_dir, mut args) = flow();
        let source = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../semantics")
            .join(name);
        let (specs, _) = load_specs(&source).expect("specs");
        args.trials = 10;
        args.steps = 5;
        let campaign =
            fuzz_subject(&specs[0], &Adapter::Leg(CompareLeg::Native), &args).expect("fuzz");
        assert_eq!((campaign.traces, campaign.agreed), (10, 10), "{campaign:?}");
        assert!(campaign.reused > 0, "{campaign:?}");
    }

    #[test]
    fn fuzz_varint_agrees_on_native() {
        package_agrees("kayo-varint");
    }

    #[test]
    fn fuzz_regex_agrees_on_native() {
        package_agrees("kayo-regex");
    }
}
