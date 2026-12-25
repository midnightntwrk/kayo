//! `kayo fuzz`: differential fuzzing of action sequences against a `kayo-adapter/1` adapter or a
//! Kayo leg.
//!
//! A machine is stepped through its input rules.
//! A `driver = "source"` specification is stepped through the lines of its corpus files.
//! Most arguments are values that an earlier step passed or returned, so that sequences such as
//! `put(k, v); delete(k); get(k)` name one key.
//!
//! `--cliffs` measures the cost growth of functions, and `--crash-dst` checks every
//! `refinement` with a `crash = { ... }` clause on the states that power losses leave.

use std::borrow::Cow;
use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::io::BufReader;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::time::Duration;

use clap::Args;
use kayo_dsl::lang::LangError;
use kayo_dsl::lang::ast::{self, Program, TopItem};
use kayo_dsl::lang::audit::buckets::{BucketKey, FailureBucket, bucket_failures};
use kayo_dsl::lang::audit::cliffs::{
    CliffConfig, CliffsReport, DEFAULT_CLIFFS_SEED, detect_cliffs,
};
use kayo_dsl::lang::audit::promote::{
    FINDING_SCHEMA, FindingKind, FuzzFinding, Promotion, StaleFinding, export_debug_rust_repro,
    load_finding, observer_name, persist_finding, promote_finding, reduce_trace, reduce_val,
    replay_persisted_finding,
};
use kayo_dsl::lang::builtin::BuiltinOp;
use kayo_dsl::lang::canonical::canonicalize_val;
use kayo_dsl::lang::check::check_and_elaborate;
use kayo_dsl::lang::compare::{
    CanonicalOutcome, CompareLeg, MutantSchemata, evaluate_core_leg_batch_with_hooks,
    evaluate_core_test_with_limits, evaluate_leg, supports_native_request,
};
use kayo_dsl::lang::compose::rule_is_guarded;
use kayo_dsl::lang::core_eval::{
    check_runtime_state_set,
    BarrierSite, CrashCoverageMode, CrashDiagnosis, CrashRefinementConfig, CrashRefinementFailure,
    CrashRefinementReport, CrashStatus, EvalOutcome, FiredStep, MachineSession,
    MachineTraceRecorder, NormativeLimits, PreparedProgram, SavedSession, TraceAction, TraceEnd,
    TypeGen, check_all_crash_refinements, check_crash_refinement,
};
use kayo_dsl::lang::core_ir::{
    CoreMachine, CoreProgram, CoreTy, DeclNamespace, Expr, FloatWidth, FnDecl, FnOrigin, IntWidth,
    RuleDecl, StatePat, TestDecl, TypeExpr, VariantDecl, VariantKind, WhereClause,
    for_each_child_mut,
};
use kayo_dsl::lang::flow::{
    KayoFlowManifest, is_kayo_flow_manifest, resolve_hillclimb_manifest, run_kayo_flow,
};
use kayo_dsl::lang::hillclimb::is_root_package_decl;
use kayo_dsl::lang::parser::parse_program;
use kayo_dsl::lang::resolve::member_type;
use kayo_dsl::lang::slice::SliceProfile;
use kayo_dsl::lang::stdlib_pure::eval_float_qual;
use kayo_dsl::lang::token::{TokenKind, lex};
use kayo_dsl::lang::u256::KayoU256;
use kayo_dsl::lang::val::{CtorStructVal, CtorVal, EvalFlow, StepVal, StructVal, Val};
use kayo_lang_verify::lang::adapter_proto::{
    ActionPayload, AdapterEndpoint, AdapterServer, AdapterTransport, DifferentialCase, Finding,
    InProcessTransport, JsonlTransport, StepAdapter, StepEffect, StepObservation, StepOutcome,
    run_differential,
};
use kayo_lang_verify::lang::itf_export::{
    CrashIncarnationInput, CrashItfMeta, export_crash_trace_to_itf_string, itf_values,
};
use kayo_process::{ProcessSpec, StreamingChild};
use serde::Serialize;
use serde_json::{Map, Value, json};

use crate::CliError;
use crate::refine_cmd::{Tapes, is_input_rule, test_runs};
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
/// Bucket error of a step whose returned value differs.
const RETURNED: &str = "return";
/// Bucket error of a step whose events differ.
const EMITTED: &str = "event";
/// ITF variable of the typestate.
const STATE_VAR: &str = "kayo::state";
/// State variable of a leg observation that holds the canonical steps before the last one.
const EARLIER_VAR: &str = "kayo::earlier";
const NO_CRASH_CLAUSE: &str = "no refinement with a `crash = { ... }` clause found";
const ITF_NOTE: &str = "each .itf.json file is for trace viewers only; the same `kayo fuzz --crash-dst` command reproduces every failure deterministically";
const PARTIAL_RECEIPT_NOTE: &str =
    "no campaign receipt recorded: `--refinement` leaves other crash refinements unchecked";
/// Failures of one crash refinement listed in text output.
const MAX_SHOWN_CRASHES: usize = 10;
/// Bucket summaries and cliffs that a campaign receipt previews.
const MAX_PREVIEW: usize = 5;
/// Longest counterexample in a bucket summary, in characters.
const MAX_PREVIEW_WITNESS: usize = 160;
/// Text that the string literal of a [`SourceEngine`] template holds.
const PLACEHOLDER: &str = "kayo::fuzz::line";
/// Rule that adds one line to the input of a source specification.
const APPEND: &str = "append";

/// Arguments for `kayo fuzz`.
#[derive(Debug, Args)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "direct CLI flag mapping for `kayo fuzz`"
)]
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
    ///
    /// A finding that names an adapter command needs `--adapter` or `--allow-finding-adapter`.
    #[arg(long, value_name = "FINDING_JSON")]
    pub replay: Option<PathBuf>,
    /// Let `--replay` run the adapter command that the finding file names.
    #[arg(long, requires = "replay")]
    pub allow_finding_adapter: bool,
    /// Also write a Rust snippet of each finding for a debugger. It is not a regression test.
    #[arg(long)]
    pub export_debug_rust: bool,
    /// Measure the cost growth of functions on inputs of size `n, 2n, 4n, 8n` instead of fuzzing.
    #[arg(long, conflicts_with_all = ["adapter", "promote", "replay", "export_debug_rust"])]
    pub cliffs: bool,
    /// Let `--cliffs` measure every function of the root package, not only the exports of the
    /// entry module.
    #[arg(long, requires = "cliffs", conflicts_with = "cliffs_entry")]
    pub all_fns: bool,
    /// Function that `--cliffs` measures, `pub` or private; without it, every function that the
    /// entry module declares `pub` or re-exports with `pub import`.
    #[arg(long, value_name = "FN", requires = "cliffs")]
    pub cliffs_entry: Option<String>,
    /// Crash every `refinement` that declares `crash = { persist = ...; ... };` at each step, and
    /// check that the recovered implementation still refines its specification, instead of fuzzing.
    ///
    /// Writes one `.itf.json` trace per failure to `.kayo-fuzz` next to the target, in place of the
    /// traces of an earlier run. The traces are for trace viewers; the check itself is
    /// deterministic, so the same command reproduces every failure.
    #[arg(
        long,
        conflicts_with_all = ["adapter", "promote", "replay", "export_debug_rust", "cliffs"]
    )]
    pub crash_dst: bool,
    /// Most crashes in one run of `--crash-dst`; 2 also crashes the recovery.
    #[arg(long, value_name = "N", default_value_t = 2, value_parser = positive, requires = "crash_dst")]
    pub crash_depth: usize,
    /// Only refinement that `--crash-dst` checks; without it, every one with a `crash` clause.
    ///
    /// Records no campaign receipt when it leaves out a refinement with a `crash` clause.
    #[arg(long, value_name = "NAME", requires = "crash_dst")]
    pub refinement: Option<String>,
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
        match (ty.unrestricted(), val) {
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
                for x in xs.iter() {
                    self.observe(core, t, x);
                }
            }
            (TypeExpr::Map(k, v), Val::Map(entries)) => {
                for (x, y) in entries.iter() {
                    self.observe(core, k, x);
                    self.observe(core, v, y);
                }
            }
            (TypeExpr::Named(name, args), Val::Struct(sv)) if args.is_empty() => {
                let fields = &sv.fields;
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

    fn actions(&self) -> Vec<TraceAction<'_>> {
        self.steps
            .iter()
            .map(|s| TraceAction::Invoke {
                rule: &s.rule,
                args: s.args.clone(),
            })
            .collect()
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
        Val::Struct(sv) => {
            let StructVal { name, fields: fs } = &**sv;
            format!("new {name} {{ {} }}", fields(fs)?)
        }
        Val::Ctor(cv) if cv.args.is_empty() => {
            let CtorVal { enum_name: ty, variant, .. } = &**cv;
            format!("{ty}::{variant}")
        }
        Val::Ctor(cv) => {
            let CtorVal { enum_name: ty, variant, args } = &**cv;
            format!("{ty}::{variant}({})", all(args)?)
        }
        Val::CtorStruct(csv) => {
            let CtorStructVal { enum_name: ty, variant, fields: fs } = &**csv;
            format!("{ty}::{variant} {{ {} }}", fields(fs)?)
        }
        Val::Unit => "()".to_owned(),
        Val::F32(x) => format!("F32::from_bits({})", x.to_bits()),
        Val::F64(x) => format!("F64::from_bits({})", x.to_bits()),
        Val::Bytes(bytes) if bytes.is_empty() => "Bytes::empty()".to_owned(),
        Val::Bytes(bytes) => {
            let bytes: Vec<String> = bytes.iter().map(u8::to_string).collect();
            format!("Bytes::from_list([{}])", bytes.join(", "))
        }
        Val::Step(_) => return None,
    })
}

/// Parts of `text` between occurrences of `separator` outside brackets and string literals.
fn split_top<'a>(text: &'a str, separator: &str) -> Vec<&'a str> {
    let mut parts = Vec::new();
    if text.is_empty() {
        return parts;
    }
    let (mut start, mut depth) = (0, 0_usize);
    let (mut quoted, mut escaped) = (false, false);
    for (i, c) in text.char_indices() {
        if quoted {
            quoted = escaped || c != '"';
            escaped = c == '\\' && !escaped;
            continue;
        }
        match c {
            '"' => quoted = true,
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            _ if depth == 0 && i >= start && text[i..].starts_with(separator) => {
                parts.push(&text[start..i]);
                start = i + separator.len();
            }
            _ => {}
        }
    }
    parts.push(&text[start..]);
    parts
}

fn between<'a>(text: &'a str, open: &str, close: &str) -> Option<&'a str> {
    text.strip_prefix(open)?.strip_suffix(close)
}

/// Text of a canonical string literal without its quotes.
fn unescape(text: &str) -> Option<String> {
    let mut out = String::new();
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        out.push(if c == '\\' {
            match chars.next()? {
                'n' => '\n',
                'r' => '\r',
                't' => '\t',
                '0' => '\0',
                'x' => {
                    let hex: String = chars.by_ref().take(2).collect();
                    char::from(u8::from_str_radix(&hex, 16).ok()?)
                }
                c => c,
            }
        } else {
            c
        });
    }
    Some(out)
}

fn itf_variant(tag: &str, value: &Value) -> Value {
    json!({ "tag": tag.rsplit("::").next().unwrap_or(tag), "value": value })
}

/// Value in canonical `kayo-val/1` text, in the encoding of [`itf_values`].
fn canonical_to_itf(text: &str) -> Option<Value> {
    match text {
        "unit" => return Some(json!({ "#tup": [] })),
        "none" => return Some(itf_variant("None", &json!({ "#tup": [] }))),
        _ => {}
    }
    let (head, body) = text.strip_suffix(')')?.split_once('(')?;
    let items = |text: &str| -> Option<Vec<Value>> {
        split_top(text, ", ")
            .into_iter()
            .map(canonical_to_itf)
            .collect()
    };
    Some(match head {
        "int" => json!({ "#bigint": body }),
        "bool" => Value::Bool(body.parse().ok()?),
        "str" => Value::String(unescape(between(body, "\"", "\"")?)?),
        "bytes" => {
            let mut hex = String::new();
            for byte in split_top(between(body, "[", "]")?, ", ") {
                let _ = write!(hex, "{:02x}", byte.parse::<u8>().ok()?);
            }
            itf_variant("Bytes", &Value::String(hex))
        }
        "f32" => json!({ "tag": "F32", "bits": body }),
        "f64" => json!({ "tag": "F64", "bits": body }),
        "some" => itf_variant("Some", &canonical_to_itf(body)?),
        "ok" => itf_variant("Ok", &canonical_to_itf(body)?),
        "err" => itf_variant("Err", &canonical_to_itf(body)?),
        "tuple" => json!({ "#tup": items(body)? }),
        "list" => Value::Array(items(between(body, "[", "]")?)?),
        "set" => json!({ "#set": items(between(body, "{", "}")?)? }),
        "map" => {
            let entry = |text: &str| match split_top(text, " => ")[..] {
                [k, v] => Some(json!([canonical_to_itf(k)?, canonical_to_itf(v)?])),
                _ => None,
            };
            let entries = split_top(between(body, "{", "}")?, ", ");
            json!({ "#map": entries.into_iter().map(entry).collect::<Option<Vec<_>>>()? })
        }
        "struct" => Value::Object(canonical_fields(
            body.strip_suffix('}')?.split_once('{')?.1,
        )?),
        "ctor_struct" => {
            let (name, fields) = body.strip_suffix('}')?.split_once('{')?;
            itf_variant(name, &Value::Object(canonical_fields(fields)?))
        }
        "ctor" => match body.split_once('(') {
            None => itf_variant(body, &json!({ "#tup": [] })),
            Some((name, args)) => {
                let mut args = items(args.strip_suffix(')')?)?;
                let value = if args.len() == 1 {
                    args.remove(0)
                } else {
                    json!({ "#tup": args })
                };
                itf_variant(name, &value)
            }
        },
        _ => return None,
    })
}

fn canonical_fields(text: &str) -> Option<Map<String, Value>> {
    split_top(text, ", ")
        .into_iter()
        .map(|field| {
            let (name, value) = field.split_once(": ")?;
            Some((name.to_owned(), canonical_to_itf(value)?))
        })
        .collect()
}

/// Last step of a trace in canonical text.
struct LastStep {
    /// Canonical text of the steps before it.
    earlier: String,
    /// Tapes and [`STATE_VAR`].
    state: Map<String, Value>,
    events: Vec<Value>,
}

impl LastStep {
    fn parse(trace: &str) -> Option<Self> {
        let steps = split_top(between(trace, "list([", "])")?, ", ");
        let (last, earlier) = steps.split_last()?;
        let [_, state, tapes, event] = split_top(between(last, "step(", ")")?, ", ")[..] else {
            return None;
        };
        let mut vars = canonical_fields(between(tapes, "tapes={", "}")?)?;
        let state = state.strip_prefix("state=")?;
        if state != "unit" {
            vars.insert(STATE_VAR.to_owned(), canonical_to_itf(state)?);
        }
        Some(Self {
            earlier: earlier.join(", "),
            state: vars,
            events: match event.strip_prefix("event=")? {
                "none" => Vec::new(),
                event => vec![canonical_to_itf(between(event, "some(", ")")?)?],
            },
        })
    }
}

fn float(width: FloatWidth, bits: u64) -> Result<Val, String> {
    let args = [Val::Int(IntWidth::U64, bits.into())];
    match eval_float_qual(BuiltinOp::FloatFromBits(width), &args) {
        Some(EvalFlow::Ok(val)) => Ok(val),
        _ => Err(format!("{bits:#x} is not a float")),
    }
}

/// Whether `text` has only hexadecimal digits; `from_str_radix` also accepts a sign.
fn is_hex(text: &str) -> bool {
    text.bytes().all(|b| b.is_ascii_hexdigit())
}

/// Reads a value of type `ty` back from the encoding of [`itf_values`].
#[expect(clippy::too_many_lines, reason = "one arm per type")]
fn decode(core: &CoreProgram, ty: &TypeExpr, value: &Value) -> Result<Val, String> {
    let mismatch = || format!("{value} is not a value of {ty:?}");
    let array = |value: &Value| value.as_array().cloned().ok_or_else(mismatch);
    let payload = || (value["tag"].as_str().unwrap_or(""), &value["value"]);
    let bits = || {
        let digits = value["bits"].as_str().and_then(|b| b.strip_prefix("0x"));
        digits
            .filter(|b| is_hex(b))
            .and_then(|b| u64::from_str_radix(b, 16).ok())
            .ok_or_else(mismatch)
    };
    let decimal = || value["#bigint"].as_str().ok_or_else(mismatch);
    Ok(match ty {
        TypeExpr::MachineStates(machine, _) => {
            let val = decode(core, machine, value)?;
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
            let bits = u32::try_from(bits()?).map_err(|_| mismatch())?;
            float(FloatWidth::F32, bits.into())?
        }
        TypeExpr::F64 => float(FloatWidth::F64, bits()?)?,
        TypeExpr::Str => Val::str(value.as_str().ok_or_else(mismatch)?.to_owned()),
        TypeExpr::Bytes => {
            let digits = value["value"].as_str().ok_or_else(mismatch)?;
            if !is_hex(digits) || !digits.len().is_multiple_of(2) {
                return Err(mismatch());
            }
            let bytes = (0..digits.len())
                .step_by(2)
                .map(|i| u8::from_str_radix(&digits[i..i + 2], 16).map_err(|_| mismatch()));
            Val::Bytes(bytes.collect::<Result<Vec<_>, _>>()?.into())
        }
        TypeExpr::Option(t) => match payload() {
            ("Some", v) => Val::Some(Box::new(decode(core, t, v)?)),
            ("None", _) => Val::None,
            _ => return Err(mismatch()),
        },
        TypeExpr::Result(t, e) => match payload() {
            ("Ok", v) => Val::Ok(Box::new(decode(core, t, v)?)),
            ("Err", v) => Val::Err(Box::new(decode(core, e, v)?)),
            _ => return Err(mismatch()),
        },
        TypeExpr::Tuple(a, b, _) => match &array(&value["#tup"])?[..] {
            [x, y] => Val::Tuple(Box::new(decode(core, a, x)?), Box::new(decode(core, b, y)?)),
            _ => return Err(mismatch()),
        },
        TypeExpr::List(t) => {
            let items = array(value)?;
            let items = items.iter().map(|v| decode(core, t, v));
            Val::List(items.collect::<Result<Vec<_>, _>>()?.into())
        }
        TypeExpr::Set(t) => {
            let items = array(&value["#set"])?;
            Val::set(
                items
                    .iter()
                    .map(|v| decode(core, t, v))
                    .collect::<Result<_, _>>()?,
            )
        }
        TypeExpr::Map(k, v) => {
            let entries = array(&value["#map"])?;
            let entry =
                |entry: &Value| Ok((decode(core, k, &entry[0])?, decode(core, v, &entry[1])?));
            let entries = entries.iter().map(entry);
            Val::Map(entries.collect::<Result<BTreeMap<_, _>, String>>()?.into())
        }
        TypeExpr::Named(name, args) => {
            if let Some(s) = core.structs.iter().find(|s| s.name == *name) {
                let params = s.generic_param_names();
                let field = |f: &str, ty: &TypeExpr| {
                    decode(core, &member_type(ty, &params, args), &value[f])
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
            decode_variant(core, name, &e.variants, (&e.generic_param_names(), args), value)?
        }
        _ => return Err(mismatch()),
    })
}

fn decode_variant(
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
    let member = |ty: &TypeExpr, v: &Value| decode(core, &member_type(ty, params, args), v);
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

/// What the adapter steps.
enum Subject {
    /// Input rules of a machine.
    Machine {
        machine: Box<CoreMachine>,
        /// Copy for the reference interpreter in which the events of the machine are the values
        /// that its input rules return.
        returning: Box<CoreProgram>,
        /// Input rules that an observer machine cannot call. The legs do not compare returned
        /// values of a trace with one of them.
        opaque: BTreeSet<String>,
    },
    /// Lines given to an evaluation function.
    Source {
        eval: String,
        lines: Vec<String>,
        engine: Box<SourceEngine>,
    },
}

/// Evaluation state that every candidate of one source subject shares.
#[derive(Default)]
struct SourceEngine {
    /// Checked call of the evaluation function on [`PLACEHOLDER`].
    template: OnceCell<Result<TestDecl, String>>,
    /// Compiled specification with its worker processes; `None` when it cannot be compiled so.
    native: OnceCell<Option<MutantSchemata>>,
}

impl SourceEngine {
    /// The call of `eval` on `input`, without elaborating `program` again.
    fn call(&self, program: &Program, eval: &str, input: &str) -> Result<TestDecl, String> {
        fn fill(e: &mut Expr, input: &str) -> bool {
            if let Expr::Str(value, _) = e
                && value == PLACEHOLDER
            {
                input.clone_into(value);
                return true;
            }
            let mut found = false;
            for_each_child_mut(e, &mut |child| found |= fill(child, input));
            found
        }
        let template = self.template.get_or_init(|| {
            let literal = string_literal(PLACEHOLDER);
            let source = format!("test fuzz_source {{ {eval}({literal}) }}");
            let core = check_source(program, &source).map_err(|e| e.to_string())?;
            let test = core.tests.first().cloned();
            test.ok_or_else(|| format!("no call of `{eval}`"))
        });
        let mut test = template.clone()?;
        if fill(&mut test.body, input) {
            Ok(test)
        } else {
            Err(format!("the call of `{eval}` has no literal argument"))
        }
    }

    /// Outcomes of the native leg on persistent workers; `None` when `tests` need a compilation of
    /// their own.
    ///
    /// The baseline of a [`MutantSchemata`] is the unchanged specification, here without the
    /// declarations that `eval` does not reach.
    fn native(
        &self,
        core: &CoreProgram,
        eval: &str,
        tests: &[&TestDecl],
    ) -> Option<Vec<CanonicalOutcome>> {
        const BASELINE: usize = 0;
        if !tests.iter().all(|t| supports_native_request(core, t)) {
            return None;
        }
        let runner = self.native.get_or_init(|| {
            let root = (DeclNamespace::Value, eval.to_owned());
            core.try_slice(&[root], SliceProfile::Native)
                .and_then(|sliced| MutantSchemata::build(&sliced, &[&sliced]))
                .unwrap_or_else(|e| {
                    let error = e.to_string();
                    let error = error.lines().next().unwrap_or_default();
                    eprintln!(
                        "persistent native runner unavailable, starting one per batch: {error}"
                    );
                    None
                })
        });
        let cases: Vec<_> = tests
            .iter()
            .map(|t| (BASELINE, *t, NormativeLimits::DEFAULT))
            .collect();
        runner.as_ref()?.batch(core, &cases).ok()
    }

    fn outcomes(
        &self,
        core: &CoreProgram,
        eval: &str,
        leg: CompareLeg,
        tests: &[&TestDecl],
    ) -> Result<Vec<CanonicalOutcome>, String> {
        let hooks = BTreeMap::new();
        if let (CompareLeg::CoreEval, [test]) = (leg, tests) {
            return evaluate_core_test_with_limits(core, test, &hooks, NormativeLimits::DEFAULT)
                .map(|outcome| vec![outcome])
                .map_err(|e| e.to_string());
        }
        let persistent = match leg {
            CompareLeg::Native => self.native(core, eval, tests),
            _ => None,
        };
        Ok(persistent
            .unwrap_or_else(|| evaluate_core_leg_batch_with_hooks(leg, core, tests, &hooks)))
    }
}

/// Checked specification and one subject of it.
struct Spec {
    program: Program,
    core: CoreProgram,
    subject: Subject,
    /// First soundness fault of any evaluation, which ends every campaign on this specification.
    fault: OnceCell<String>,
}

/// Outcome of the last step of a trace on the reference.
enum Last {
    Stepped { returned: Vec<(TypeExpr, Val)> },
    Refused,
}

/// Type of the value that a caller of `rule` gets, if any.
fn returned_type(rule: &RuleDecl) -> Option<&TypeExpr> {
    rule.ret_expr.as_ref()?;
    rule.ret_ty.as_ref().filter(|ty| **ty != TypeExpr::Unit)
}

/// Observer tape that holds the values returned by `rule`.
fn returned_tape(rule: &str) -> String {
    format!("returned_{rule}")
}

/// Kayo source text of `ty`.
fn type_text(ty: &TypeExpr) -> Option<String> {
    let generic = |name: &str, args: &[&TypeExpr]| -> Option<String> {
        let args = args.iter().map(|t| type_text(t));
        Some(format!(
            "{name}<{}>",
            args.collect::<Option<Vec<_>>>()?.join(", ")
        ))
    };
    Some(match ty {
        TypeExpr::Option(t) => generic("Option", &[t])?,
        TypeExpr::Result(t, e) => generic("Result", &[t, e])?,
        TypeExpr::List(t) => generic("List", &[t])?,
        TypeExpr::Set(t) => generic("Set", &[t])?,
        TypeExpr::Pool(t) => generic("Pool", &[t])?,
        TypeExpr::Trace(t) => generic("Trace", &[t])?,
        TypeExpr::Map(k, v) => generic("Map", &[k, v])?,
        TypeExpr::Tuple(a, b, flat) => {
            let rest = type_text(b)?;
            let rest = match **b {
                TypeExpr::Tuple(..) if *flat => between(&rest, "(", ")")?,
                _ => &rest,
            };
            format!("({}, {rest})", type_text(a)?)
        }
        TypeExpr::Named(name, args) if args.is_empty() => name.clone(),
        TypeExpr::Named(name, args) => generic(name, &args.iter().collect::<Vec<_>>())?,
        TypeExpr::MachineStates(machine, _) => type_text(machine)?,
        TypeExpr::ConstNat(_) => return None,
        TypeExpr::Unit
        | TypeExpr::Bool
        | TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::I64
        | TypeExpr::U256
        | TypeExpr::F32
        | TypeExpr::F64
        | TypeExpr::Int
        | TypeExpr::Str
        | TypeExpr::Bytes => format!("{ty:?}"),
    })
}

fn source_machine<'a>(program: &'a Program, name: &str) -> Option<&'a ast::MachineDecl> {
    program.items.iter().find_map(|item| match item {
        TopItem::Machine(m) if m.name == name => Some(m),
        _ => None,
    })
}

/// Pattern of every value in the typestate `name` of `machine`.
fn state_pattern(machine: &CoreMachine, name: &str) -> Option<String> {
    let state = machine.states.iter().find(|s| s.name == name)?;
    let payload = match &state.kind {
        VariantKind::Unit => String::new(),
        VariantKind::Tuple(tys) => format!("({})", vec!["_"; tys.len()].join(", ")),
        VariantKind::Struct(_) => " { .. }".to_owned(),
    };
    Some(format!("{}::{name}{payload}", machine.name))
}

/// Declaration of the machine `name`, which calls the rules of `steps` on an instance of `machine`
/// and keeps the values they return.
///
/// A `test` can chain the rules of a machine but cannot see what they return; only a machine that
/// owns an instance can write `let (next, value) = instance.rule(..)`.
/// The observer has no input rule, so it is never a subject itself.
fn observer(
    program: &Program,
    machine: &CoreMachine,
    name: &str,
    steps: &[Step],
) -> Option<String> {
    let source = source_machine(program, &machine.name)?;
    // Each binding has the machine type without states, so that every arm of the next `match` checks.
    let mut calls = String::new();
    let mut returned: BTreeMap<&str, (String, Vec<String>)> = BTreeMap::new();
    for (i, step) in steps.iter().enumerate() {
        let rule = machine.rules.iter().find(|r| r.name == step.rule)?;
        let guarded = source.items.iter().find_map(|item| match item {
            ast::MachineItem::Rule(r) if r.name == step.rule => Some(rule_is_guarded(r)),
            _ => None,
        })?;
        let args = step.args.iter().map(literal).collect::<Option<Vec<_>>>()?;
        let mut call = format!("s{i}.{}({})", step.rule, args.join(", "));
        match &rule.state_trans {
            Some(trans) if machine.states.len() > 1 => {
                let (StatePat::Unit(from) | StatePat::Tuple(from, _) | StatePat::Struct(from, _)) =
                    &trans.from;
                if !guarded {
                    call = format!("Option::Some({call})");
                }
                let from = state_pattern(machine, from)?;
                call = format!("(match (s{i}) {{ {from} => {call}, _ => Option::None }})?");
            }
            _ if guarded => call.push('?'),
            _ => {}
        }
        let next = i + 1;
        if let Some(ty) = returned_type(rule) {
            let ty = type_text(ty)?;
            let _ = writeln!(calls, "        let (s{next}, r{next}): ({}, {ty}) = {call};", machine.name);
            let (_, values) = returned.entry(&step.rule).or_insert((ty, Vec::new()));
            values.push(format!("r{next}"));
        } else {
            let _ = writeln!(calls, "        let s{next}: {} = {call};", machine.name);
        }
    }
    let mut tapes = format!("subject: {}", machine.name);
    let mut diffs = format!("subject: s0 => s{}", steps.len());
    for (rule, (ty, values)) in &returned {
        let tape = returned_tape(rule);
        let _ = write!(tapes, ", {tape}: List<{ty}>");
        let _ = write!(diffs, ", {tape}: _ => [{}]", values.join(", "));
    }
    Some(format!(
        "machine {name} {{
    tapes {{ {tapes} }}
    states {{ Start, terminal Done }}
    rule observe: Start -> Done {{ {diffs} }} where {{
{calls}    }}
}}
"
    ))
}

/// Input rules of `machine` that no observer can call, for example because a tape cannot hold the
/// type they return. Empty when no input rule returns a value.
fn opaque_rules(program: &Program, core: &CoreProgram, machine: &CoreMachine) -> BTreeSet<String> {
    let rules: Vec<&RuleDecl> = machine.rules.iter().filter(|r| is_input_rule(r)).collect();
    if rules.iter().all(|r| returned_type(r).is_none()) {
        return BTreeSet::new();
    }
    let types = TypeGen::new(core);
    let step = |rule: &&RuleDecl| -> Option<Step> {
        let args = parameters(rule).into_iter().map(|(_, ty)| {
            let samples = types.samples(ty, SAMPLE_DEPTH, SAMPLES_PER_TYPE);
            samples.into_iter().find(|v| literal(v).is_some())
        });
        Some(Step {
            rule: rule.name.clone(),
            args: args.collect::<Option<_>>()?,
        })
    };
    // The generator never calls a rule without argument values, so it needs no observer.
    let steps: Vec<Step> = rules.iter().filter_map(step).collect();
    let accepted = |steps: &[Step]| {
        observer(program, machine, "Observer_probe", steps)
            .is_some_and(|source| check_source(program, &source).is_ok())
    };
    if accepted(&steps) {
        return BTreeSet::new();
    }
    steps
        .iter()
        .filter(|s| !accepted(std::slice::from_ref(s)))
        .map(|s| s.rule.clone())
        .collect()
}

/// Checks the declarations and `test` blocks of `source` against `program`, without the tests and
/// the equally named declarations of `program`, which may contain an earlier promotion of `source`.
fn check_source(program: &Program, source: &str) -> Result<CoreProgram, LangError> {
    let added = parse_program(source)?;
    let mut program = program.clone();
    program.items.retain(|item| {
        !matches!(item, TopItem::Machine(m)
            if added.items.iter().any(|a| matches!(a, TopItem::Machine(a) if a.name == m.name)))
    });
    if !added.items.is_empty() {
        // Loading has resolved the names of every module, and an added declaration has no module.
        program.modules.clear();
        program.decl_modules = ast::DeclModules::default();
    }
    program.items.extend(added.items);
    program.tests = added.tests;
    check_and_elaborate(&program)
}

fn parameters(rule: &RuleDecl) -> Vec<&(String, TypeExpr)> {
    rule.input.iter().chain(&rule.extra_inputs).collect()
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
                let refused = self.wrong_state_step(machine, trace);
                for (i, step) in trace.steps.iter().enumerate() {
                    let args = step.args.iter().map(literal).collect::<Option<Vec<_>>>()?;
                    if refused == Some(i) {
                        // `Trace<M>` has every state, so the checker leaves this refusal to the run.
                        out = format!(
                            "{{ let steps: Trace<{}> = {out}; steps.{}({}) }}",
                            machine.name,
                            step.rule,
                            args.join(", ")
                        );
                        continue;
                    }
                    let _ = write!(out, ".{}({})", step.rule, args.join(", "));
                }
                Some(out)
            }
        }
    }

    /// Index of the step of `trace` whose rule does not start in the state that `machine` is in.
    fn wrong_state_step(&self, machine: &CoreMachine, trace: &Trace) -> Option<usize> {
        let run = self.record(&self.core, trace);
        let (last, before) = run.steps().split_last()?;
        let refused = before.len();
        let rule = &trace.steps.get(refused)?.rule;
        let (StatePat::Unit(from) | StatePat::Tuple(from, _) | StatePat::Struct(from, _)) =
            &machine.rules.iter().find(|r| r.name == *rule)?.state_trans.as_ref()?.from;
        let Val::Step(after) = &last.state_after else {
            return None;
        };
        let state = match &after.state {
            Val::Ctor(c) => &c.variant,
            Val::CtorStruct(c) => &c.variant,
            _ => return None,
        };
        (state != from).then_some(refused)
    }

    /// Text kept in a finding: a `test` block, or the corpus file.
    ///
    /// When a step returns a value, the test evaluates to `(trace, observer trace)`.
    fn source(&self, name: &str, trace: &Trace) -> Option<String> {
        let machine = match &self.subject {
            Subject::Source { .. } => return Some(trace.text()),
            Subject::Machine { machine, .. } => machine,
        };
        let expression = self.expression(trace)?;
        if !self.observes(trace) {
            return Some(format!("test {name} {{ {expression} }}"));
        }
        let observer_name = observer_name(name);
        let observer = observer(&self.program, machine, &observer_name, &trace.steps)?;
        let returning: BTreeSet<&str> = trace
            .steps
            .iter()
            .map(|s| s.rule.as_str())
            .filter(|rule| self.returned(rule).is_some())
            .collect();
        let mut tapes = format!("subject: {}", self.expression(&trace.prefix(0))?);
        for rule in returning {
            let _ = write!(tapes, ", {}: []", returned_tape(rule));
        }
        Some(format!(
            "{observer}test {name} {{ ({expression}, {observer_name}::run({{ {tapes} }})) }}"
        ))
    }

    /// Checks `test` blocks, and the observers they use, against the specification.
    fn check_tests(&self, source: &str) -> Result<CoreProgram, LangError> {
        check_source(&self.program, source)
    }

    /// Type of the value that input rule `name` returns.
    fn returned(&self, name: &str) -> Option<&TypeExpr> {
        let Subject::Machine { machine, .. } = &self.subject else {
            return None;
        };
        returned_type(machine.rules.iter().find(|r| r.name == name)?)
    }

    /// Whether the legs evaluate `trace` with an observer of its returned values.
    fn observes(&self, trace: &Trace) -> bool {
        let Subject::Machine { opaque, .. } = &self.subject else {
            return false;
        };
        trace.steps.iter().any(|s| self.returned(&s.rule).is_some())
            && trace.steps.iter().all(|s| !opaque.contains(&s.rule))
    }

    /// Input rules whose returned value the legs do not compare in every trace.
    fn unobserved(&self) -> Vec<String> {
        let Subject::Machine {
            machine, opaque, ..
        } = &self.subject
        else {
            return Vec::new();
        };
        let hides_others = opaque.iter().any(|rule| self.returned(rule).is_none());
        machine
            .rules
            .iter()
            .filter(|r| is_input_rule(r) && returned_type(r).is_some())
            .filter(|r| hides_others || opaque.contains(&r.name))
            .map(|r| r.name.clone())
            .collect()
    }

    /// Reads the outcome of `trace` that [`Self::source`] gives. The events of the last step end
    /// with the value it returned, when the trace has an observer.
    fn last_step(&self, trace: &Trace, value: &str) -> Option<LastStep> {
        if !self.observes(trace) {
            return LastStep::parse(value);
        }
        let [steps, observer] = split_top(between(value, "tuple(", ")")?, ", ")[..] else {
            return None;
        };
        let mut step = LastStep::parse(steps)?;
        let rule = &trace.steps.last()?.rule;
        if self.returned(rule).is_some() {
            let observer = LastStep::parse(observer)?;
            let values = observer.state.get(&returned_tape(rule))?.as_array()?;
            step.events.push(values.last()?.clone());
        }
        Some(step)
    }

    fn outcomes(
        &self,
        legs: &[CompareLeg],
        traces: &[Trace],
    ) -> Result<Vec<Vec<CanonicalOutcome>>, String> {
        self.outcomes_from(0, legs, traces)
    }

    /// Outcomes of `legs` on `traces` that begin in the typestate with index `start`.
    ///
    /// # Errors
    /// Returns why the traces were not evaluated, or the soundness fault of an outcome.
    fn outcomes_from(
        &self,
        start: usize,
        legs: &[CompareLeg],
        traces: &[Trace],
    ) -> Result<Vec<Vec<CanonicalOutcome>>, String> {
        let outcomes = self.evaluate_from(start, legs, traces)?;
        match outcomes.iter().flatten().find_map(|o| o.soundness_fault()) {
            Some(reason) => Err(self.note_fault(reason)),
            None => Ok(outcomes),
        }
    }

    /// Records a soundness fault and returns its message.
    fn note_fault(&self, reason: &str) -> String {
        self.fault.get_or_init(|| reason.to_owned());
        format!("soundness fault: {reason}")
    }

    fn evaluate_from(
        &self,
        start: usize,
        legs: &[CompareLeg],
        traces: &[Trace],
    ) -> Result<Vec<Vec<CanonicalOutcome>>, String> {
        if let Subject::Source { eval, engine, .. } = &self.subject {
            let tests = traces
                .iter()
                .map(|trace| engine.call(&self.program, eval, &trace.text()))
                .collect::<Result<Vec<_>, _>>()?;
            let tests: Vec<&TestDecl> = tests.iter().collect();
            #[cfg_attr(not(test), expect(unused_mut, reason = "tests inject faults"))]
            let mut outcomes = legs
                .iter()
                .map(|leg| engine.outcomes(&self.core, eval, *leg, &tests))
                .collect::<Result<Vec<_>, _>>()?;
            #[cfg(test)]
            tests::inject_fault(legs, &mut outcomes);
            return Ok(outcomes);
        }
        let mut source = String::new();
        for (i, trace) in traces.iter().enumerate() {
            let text = self.source(&format!("fuzz_trace_{i}"), trace);
            let _ = writeln!(source, "{}", text.ok_or("a value has no Kayo literal")?);
        }
        let program = start_in(self.program.clone(), self.name(), start);
        let core = check_source(&program, &source).map_err(|e| e.to_string())?;
        let tests: Vec<&TestDecl> = core.tests.iter().collect();
        let mut outcomes: Vec<Vec<CanonicalOutcome>> = legs
            .iter()
            .map(|leg| evaluate_core_leg_batch_with_hooks(*leg, &core, &tests, &BTreeMap::new()))
            .collect();
        #[cfg(test)]
        tests::inject_fault(legs, &mut outcomes);
        // The trace is evaluated before its observer, so a refusal that the trace alone does not
        // have is one of the observer and would hide the trace.
        for (i, trace) in traces.iter().enumerate() {
            let refused = |leg: &Vec<CanonicalOutcome>| {
                matches!(leg.get(i), Some(CanonicalOutcome::Refused { .. }))
            };
            if self.observes(trace)
                && outcomes.iter().any(refused)
                && *self.record(&core, trace).end() == TraceEnd::Ok
                && legs
                    .iter()
                    .zip(&outcomes)
                    .any(|(leg, o)| *leg == CompareLeg::CoreEval && refused(o))
            {
                for outcome in outcomes.iter_mut().filter_map(|leg| leg.get_mut(i)) {
                    *outcome = CanonicalOutcome::Incomplete {
                        reason: "the observer of returned values refuses a completed trace"
                            .to_owned(),
                    };
                }
            }
        }
        Ok(outcomes)
    }

    fn record(&self, core: &CoreProgram, trace: &Trace) -> MachineTraceRecorder {
        let run = MachineTraceRecorder::record(
            core,
            self.name(),
            trace.init.clone(),
            &trace.actions(),
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        );
        if let TraceEnd::SoundnessFault(reason) = run.end() {
            self.note_fault(reason);
        }
        run
    }

    /// Evaluates the last line of a source trace, alone.
    fn last_line(
        &self,
        trace: &Trace,
        rejected: Option<&CanonicalOutcome>,
    ) -> Result<Last, String> {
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
                    .map(|word| (TypeExpr::Str, Val::str(word)))
                    .collect(),
            }),
            Some(CanonicalOutcome::Refused { .. }) => Ok(Last::Refused),
            other => Err(format!("{other:?}")),
        }
    }

    /// The case of a completed `run` of `trace`. The events of each step end with the value that its
    /// rule returned.
    fn completed_case(
        &self,
        trace: &Trace,
        run: &MachineTraceRecorder,
    ) -> Result<DifferentialCase, String> {
        let mut case = DifferentialCase::from_trace(self.name(), run)?;
        if let Subject::Machine { returning, .. } = &self.subject
            && trace.steps.iter().any(|s| self.returned(&s.rule).is_some())
        {
            let returned =
                DifferentialCase::from_trace(self.name(), &self.record(returning, trace))?;
            let returned = returned.kayo.into_values().flatten();
            for (step, value) in case.kayo.values_mut().flatten().zip(returned) {
                step.events.extend(value.events);
            }
        }
        Ok(case)
    }

    /// The reference observations of `trace` in the state encoding of an external adapter.
    fn external_case(&self, trace: &Trace) -> Result<DifferentialCase, String> {
        let Subject::Machine { .. } = &self.subject else {
            return self.leg_case(&[CompareLeg::CoreEval], trace);
        };
        let run = self.record(&self.core, trace);
        if *run.end() == TraceEnd::Ok {
            return self.completed_case(trace, &run);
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
        let completed = trace.with_steps(completed.to_vec());
        let mut case = self.completed_case(&completed, &self.record(&self.core, &completed))?;
        case.actions.push(ActionPayload {
            rule: last.rule.clone(),
            inputs: itf_values(&last.args),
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

    /// Observations of `legs` on `trace`. A step of a machine has its tapes, typestate and events;
    /// the state of any other step is the canonical outcome of the trace up to it.
    fn leg_case(&self, legs: &[CompareLeg], trace: &Trace) -> Result<DifferentialCase, String> {
        let prefixes: Vec<Trace> = (1..=trace.steps.len()).map(|n| trace.prefix(n)).collect();
        let init = json!({ "outcome": "" });
        let kayo = legs
            .iter()
            .copied()
            .zip(self.outcomes(legs, &prefixes)?)
            .map(|(leg, outcomes)| {
                let mut state = init.clone();
                let steps = outcomes.into_iter().zip(&prefixes).map(|(out, trace)| {
                    let mut events = Vec::new();
                    let outcome = match out {
                        CanonicalOutcome::Finished { value } => {
                            let step = match self.subject {
                                Subject::Machine { .. } => self.last_step(trace, &value),
                                Subject::Source { .. } => None,
                            };
                            state = if let Some(mut step) = step {
                                let earlier = Value::String(step.earlier);
                                step.state.insert(EARLIER_VAR.to_owned(), earlier);
                                events = step.events;
                                Value::Object(step.state)
                            } else {
                                json!({ "outcome": value })
                            };
                            StepOutcome::Stepped
                        }
                        CanonicalOutcome::Refused { code, .. } => StepOutcome::Refused { code },
                        other => StepOutcome::Incomplete {
                            reason: format!("{other:?}"),
                        },
                    };
                    StepObservation {
                        state: state.clone(),
                        events,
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
                        inputs: itf_values(&s.args),
                    })
                })
                .collect::<Result<_, String>>()?,
            kayo,
            ..DifferentialCase::default()
        })
    }

    /// Reason why a case of the specification cannot show the failure of `finding`.
    fn unpinnable(&self, finding: &FuzzFinding) -> Option<String> {
        if finding.kind != FindingKind::KayoTest || finding.bucket.error_code != RETURNED {
            return None;
        }
        let shown = self.trace_of(finding).is_ok_and(|t| self.observes(&t));
        (!shown).then(|| {
            format!(
                "only the value that `{}` returns differs, and no observer machine can call every \
                 rule of the trace; write the value to a tape or emit it",
                finding.bucket.ast_head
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
                test_runs(&PreparedProgram::new(&core), machine)
                    .map_err(|reason| LangError::Backend {
                        backend: "fuzz",
                        detail: self.note_fault(&reason),
                    })?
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
                args: vec![Val::str(line)],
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
        let text = text.trim();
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
                Ok(Some((self.bucket(spec, &case, &finding), finding)))
            }
        }
    }

    fn bucket(&self, spec: &Spec, case: &DifferentialCase, finding: &Finding) -> BucketKey {
        let (step, evidence) = match finding {
            Finding::Blamed { step, evidence, .. } => (*step, Some(evidence)),
            Finding::Undetermined { step, evidence, .. } => (Some(*step), Some(evidence)),
            Finding::Agree { .. } | Finding::Inconclusive { .. } => (None, None),
        };
        let rule = step
            .and_then(|i| case.actions.get(i))
            .map_or("", |a| a.rule.as_str());
        let compared = evidence.and_then(|e| {
            let reference = e.kayo.get(&CompareLeg::CoreEval)?;
            let other = match self {
                Self::Leg(leg) => e.kayo.get(leg)?,
                Self::InProcess(..) | Self::Command(_) => e.external.as_ref()?,
            };
            let trace = Trace {
                init: Tapes::new(),
                steps: case.actions[..=step?]
                    .iter()
                    .map(|a| Step {
                        rule: a.rule.clone(),
                        args: Vec::new(),
                    })
                    .collect(),
            };
            let returns = spec.returned(rule).is_some()
                && (!matches!(self, Self::Leg(_)) || spec.observes(&trace));
            Some(difference(reference, other, returns))
        });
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

/// Observable parts in which two observations of one step differ, without their values:
/// `state a,b`, [`EMITTED`] and [`RETURNED`], joined by ` + `.
///
/// With `returns`, the last event of `reference` is the value that the rule returned.
fn difference(reference: &StepObservation, other: &StepObservation, returns: bool) -> String {
    let code = |outcome: &StepOutcome| match outcome {
        StepOutcome::Stepped => "stepped".to_owned(),
        StepOutcome::Refused { code } => format!("refused {code}"),
        StepOutcome::Incomplete { .. } => "incomplete".to_owned(),
    };
    if reference.outcome != other.outcome {
        return format!("{} / {}", code(&reference.outcome), code(&other.outcome));
    }
    let mut parts = Vec::new();
    if reference.state != other.state {
        let empty = Map::new();
        let fields = |v: &Value| v.as_object().unwrap_or(&empty).clone();
        let (a, b) = (fields(&reference.state), fields(&other.state));
        let names: BTreeSet<&str> = a
            .keys()
            .chain(b.keys())
            .filter(|k| a.get(*k) != b.get(*k))
            .map(String::as_str)
            .collect();
        parts.push(format!(
            "state {}",
            names.into_iter().collect::<Vec<_>>().join(",")
        ));
    }
    let emitted = reference.events.len() - usize::from(returns && !reference.events.is_empty());
    let split = |step: &StepObservation| {
        let (events, returned) = step.events.split_at(emitted.min(step.events.len()));
        (events.to_vec(), returned.to_vec())
    };
    let ((events, returned), (other_events, other_returned)) = (split(reference), split(other));
    if !returns && reference.events != other.events || events != other_events {
        parts.push(EMITTED.to_owned());
    }
    if returns && returned != other_returned {
        parts.push(RETURNED.to_owned());
    }
    parts.join(" + ")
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

/// Generated actions of one input rule.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize)]
struct RuleCount {
    /// Actions that the generator chose.
    attempted: usize,
    /// Chosen actions without an argument value, and actions that did not complete.
    skipped: usize,
    /// Completed steps in the generated traces.
    exercised: usize,
}

/// Generated traces of one subject.
struct Generated {
    traces: Vec<Trace>,
    /// Every input rule, also one without an attempt.
    rules: BTreeMap<String, RuleCount>,
    draws: usize,
    reused: usize,
}

/// Chooses actions of one subject.
struct Generator<'a> {
    spec: &'a Spec,
    prepared: PreparedProgram<'a>,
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
            prepared: PreparedProgram::new(&spec.core),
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
                out.starts = test_runs(&out.prepared, machine)
                    .map_err(|reason| spec.note_fault(&reason))?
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
                    ReusePool::push(values, &Val::str(slot.text.clone()));
                }
            }
        }
        Ok(out)
    }

    /// The arguments of one action of `rule` and their pool entries.
    fn arguments(
        &self,
        rule: &str,
        rng: &mut Rng,
        pool: &mut ReusePool,
    ) -> Option<(Step, Vec<Argument>)> {
        if let Subject::Machine { machine, .. } = &self.spec.subject {
            let rule = machine.rules.iter().find(|r| r.name == rule)?;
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
            slots.push(String::clone(text));
            used.push((name, ty, val));
        }
        let step = Step {
            rule: APPEND.to_owned(),
            args: vec![Val::str(template.render(&slots))],
        };
        Some((step, used))
    }

    fn input_rules(&self) -> Vec<String> {
        match &self.spec.subject {
            Subject::Machine { machine, .. } => machine
                .rules
                .iter()
                .filter(|r| is_input_rule(r))
                .map(|r| r.name.clone())
                .collect(),
            Subject::Source { .. } => vec![APPEND.to_owned()],
        }
    }

    /// Takes the last step of `trace`, whose earlier steps completed on `session`.
    ///
    /// A failed step is discarded, so `session` equals a replay of the completed steps alone.
    /// Source lines have no session, because each line is evaluated alone.
    fn last(
        &self,
        trace: &Trace,
        session: Option<&mut MachineSession<'_>>,
    ) -> Result<Last, String> {
        let (Subject::Machine { machine, .. }, Some(session), Some(step)) =
            (&self.spec.subject, session, trace.steps.last())
        else {
            return self.spec.last_line(trace, self.rejected.as_ref());
        };
        match session.try_fire(&step.rule, step.args.clone()) {
            Ok(fired) => {
                let events = machine.emits.iter().flat_map(|ty| {
                    let events = fired.events.iter().cloned();
                    events.map(move |v| (ty.clone(), v))
                });
                let returned = self.spec.returned(&step.rule).cloned().zip(fired.returned);
                Ok(Last::Stepped {
                    returned: events.chain(returned).collect(),
                })
            }
            Err(EvalOutcome::Incomplete { reason }) => Err(reason),
            Err(EvalOutcome::SoundnessFault { reason }) => Err(self.spec.note_fault(&reason)),
            Err(EvalOutcome::Refused(_) | EvalOutcome::Finished(_)) => Ok(Last::Refused),
        }
    }

    fn trace(
        &self,
        rng: &mut Rng,
        len: usize,
        pool: &mut ReusePool,
        rules: &mut [(String, RuleCount)],
    ) -> Option<Trace> {
        let core = &self.spec.core;
        let mut trace = Trace {
            init: rng.pick(&self.starts)?.clone(),
            steps: Vec::new(),
        };
        let mut session = None;
        if let Subject::Machine { machine, .. } = &self.spec.subject {
            for tape in &machine.tapes {
                if let Some(v) = trace.init.get(&tape.name) {
                    pool.observe(core, &tape.ty, v);
                }
            }
            let start = MachineSession::init(
                &self.prepared,
                &machine.name,
                trace.init.clone(),
                NormativeLimits::DEFAULT,
            );
            session = Some(
                start
                    .inspect_err(|end| {
                        if let EvalOutcome::SoundnessFault { reason } = end {
                            self.spec.note_fault(reason);
                        }
                    })
                    .ok()?,
            );
        }
        for _ in 0..len * ATTEMPTS_PER_STEP {
            if trace.steps.len() == len {
                break;
            }
            let chosen = rng.below(rules.len());
            let (rule, count) = rules.get_mut(chosen)?;
            count.attempted += 1;
            let Some((step, used)) = self.arguments(rule, rng, pool) else {
                count.skipped += 1;
                continue;
            };
            trace.steps.push(step);
            match self.last(&trace, session.as_mut()) {
                Ok(Last::Stepped { returned }) => {
                    count.exercised += 1;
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
                Ok(Last::Refused) if rng.next().is_multiple_of(KEEP_REFUSAL) => {
                    count.skipped += 1;
                    break;
                }
                Ok(Last::Refused) | Err(_) => {
                    count.skipped += 1;
                    trace.steps.pop();
                }
            }
        }
        (!trace.steps.is_empty()).then_some(trace)
    }

    fn run(&self, seed: u64, trials: usize, max: usize) -> Generated {
        let mut rng = Rng(seed);
        let min = MIN_STEPS.min(max);
        let mut rules: Vec<(String, RuleCount)> = self
            .input_rules()
            .into_iter()
            .map(|rule| (rule, RuleCount::default()))
            .collect();
        let mut out = Generated {
            traces: Vec::new(),
            rules: BTreeMap::new(),
            draws: 0,
            reused: 0,
        };
        for _ in 0..trials {
            let len = min + rng.below(max - min + 1);
            let mut pool = ReusePool::default();
            out.traces
                .extend(self.trace(&mut rng, len, &mut pool, &mut rules));
            out.draws += pool.draws;
            out.reused += pool.reused;
        }
        out.rules = rules.into_iter().collect();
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
    /// Requested traces.
    trials: usize,
    /// Generated traces with at least one step.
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
    /// Actions of every input rule.
    rules: BTreeMap<String, RuleCount>,
    /// Input rules that completed no step.
    unexercised: Vec<String>,
    /// Rules whose returned value was not compared in every trace.
    unobserved: Vec<String>,
    /// Failures by bucket.
    buckets: Vec<FailureBucket>,
    #[serde(skip)]
    findings: Vec<FuzzFinding>,
}

/// Whether the reference and `leg` agree on each whole trace, or why they cannot be compared.
///
/// A refusal has no states, events or returned values, so when both legs refuse a trace, the steps
/// before its last one are compared too.
fn compare_whole(
    spec: &Spec,
    leg: CompareLeg,
    traces: &[Trace],
) -> Result<Vec<Result<bool, String>>, String> {
    let mut whole = vec![Ok(true); traces.len()];
    let mut pending: Vec<(usize, Trace)> = traces.iter().cloned().enumerate().collect();
    while !pending.is_empty() {
        let (indices, batch): (Vec<usize>, Vec<Trace>) = pending.into_iter().unzip();
        let outcomes = spec.outcomes(&[CompareLeg::CoreEval, leg], &batch)?;
        let [reference, other] = &outcomes[..] else {
            return Err("a leg returned no outcomes".to_owned());
        };
        if reference.len() != batch.len() || other.len() != batch.len() {
            return Err("a leg returned no outcome for a trace".to_owned());
        }
        pending = Vec::new();
        for (((i, trace), a), b) in indices.into_iter().zip(batch).zip(reference).zip(other) {
            whole[i] = match [a, b].into_iter().find(|o| !o.is_completed()) {
                Some(outcome) => Err(format!("{outcome:?}")),
                None => Ok(a == b),
            };
            if a == b && matches!(a, CanonicalOutcome::Refused { .. }) && trace.steps.len() > 1 {
                pending.push((i, trace.prefix(trace.steps.len() - 1)));
            }
        }
    }
    Ok(whole)
}

/// Why [`fuzz_subject`] has no campaign.
#[derive(Debug)]
enum NoCampaign {
    /// The subject cannot be fuzzed.
    Skipped(String),
    /// An evaluation contradicted what the checker established.
    SoundnessFault(String),
}

/// Fuzzes `spec` with `adapter`. A soundness fault anywhere in the run replaces its result, because
/// neither agreement nor a finding is evidence then.
fn fuzz_subject(spec: &Spec, adapter: &Adapter, args: &FuzzArgs) -> Result<Campaign, NoCampaign> {
    let campaign = run_campaign(spec, adapter, args);
    match spec.fault.get() {
        Some(reason) => Err(NoCampaign::SoundnessFault(reason.clone())),
        None => campaign.map_err(NoCampaign::Skipped),
    }
}

fn run_campaign(spec: &Spec, adapter: &Adapter, args: &FuzzArgs) -> Result<Campaign, String> {
    let generated = Generator::new(spec)?.run(args.seed, args.trials, args.steps);
    let traces = &generated.traces;
    let mut out = Campaign {
        subject: spec.name().to_owned(),
        trials: args.trials,
        traces: traces.len(),
        steps: traces.iter().map(|t| t.steps.len()).sum(),
        agreed: 0,
        inconclusive: BTreeMap::new(),
        draws: generated.draws,
        reused: generated.reused,
        unexercised: generated
            .rules
            .iter()
            .filter(|(_, count)| count.exercised == 0)
            .map(|(rule, _)| rule.clone())
            .collect(),
        rules: generated.rules.clone(),
        unobserved: match adapter {
            Adapter::Leg(_) => spec.unobserved(),
            Adapter::InProcess(..) | Adapter::Command(_) => Vec::new(),
        },
        buckets: Vec::new(),
        findings: Vec::new(),
    };
    // The outcome of a whole trace contains every state, so one batch finds the traces to step.
    let whole: Vec<Result<bool, String>> = match adapter {
        Adapter::Leg(leg) => compare_whole(spec, *leg, traces)?,
        Adapter::InProcess(..) | Adapter::Command(_) => vec![Ok(false); traces.len()],
    };
    let mut failures: Vec<(BucketKey, &Trace)> = Vec::new();
    for (trace, whole) in traces.iter().zip(whole) {
        let failure = match whole {
            Ok(true) => Ok(None),
            Ok(false) => match (adapter.failure(spec, trace), adapter) {
                (Ok(None), Adapter::Leg(_)) => {
                    Err("the outcomes of the trace differ, but no step differs".to_owned())
                }
                (failure, _) => failure,
            },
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

/// `core` in which the events of `machine` are the values that its input rules return.
///
/// Only the reference interpreter runs it, beside the unchanged `core`: values of different types
/// can share the event of an interpreter, but not the event type of a compiled leg.
fn returning_core(core: &CoreProgram, machine: &CoreMachine) -> Result<CoreProgram, LangError> {
    core.try_reseal(|d| {
        for m in d.machines.iter_mut().filter(|m| m.name == machine.name) {
            for rule in &mut m.rules {
                rule.where_clauses
                    .retain(|w| !matches!(w, WhereClause::Emit(_)));
                if is_input_rule(rule)
                    && let Some(ty) = returned_type(rule)
                {
                    m.emits = Some(ty.clone());
                    let value = rule.ret_expr.clone().map(WhereClause::Emit);
                    rule.where_clauses.extend(value);
                }
            }
        }
    })
}

fn machine_subject(
    program: &Program,
    core: &CoreProgram,
    machine: &CoreMachine,
) -> Result<Subject, CliError> {
    Ok(Subject::Machine {
        machine: Box::new(machine.clone()),
        returning: Box::new(returning_core(core, machine)?),
        opaque: opaque_rules(program, core, machine),
    })
}

/// `program` with the typestate of index `start` of `machine` as its initial one.
fn start_in(mut program: Program, machine: &str, start: usize) -> Program {
    for item in &mut program.items {
        if let TopItem::Machine(m) = item
            && m.name == machine
        {
            for item in &mut m.items {
                if let ast::MachineItem::States(states, _) = item {
                    states.swap(0, start);
                }
            }
        }
    }
    program
}

/// Specification that a manifest, package or file names.
pub(crate) struct Target {
    /// Directory that contains the target.
    base: PathBuf,
    /// Entry file or package.
    pub(crate) entry: PathBuf,
    manifest: Option<KayoFlowManifest>,
}

pub(crate) fn resolve_target(target: &Path) -> Result<Target, CliError> {
    let resolved = resolve_hillclimb_manifest(target);
    let base = if resolved.is_dir() {
        resolved.clone()
    } else {
        resolved.parent().map(Path::to_path_buf).unwrap_or_default()
    };
    if resolved.is_file() && is_kayo_flow_manifest(&resolved)? {
        let manifest = KayoFlowManifest::load(&resolved)?;
        return Ok(Target {
            entry: base.join(&manifest.spec.entry),
            base,
            manifest: Some(manifest),
        });
    }
    Ok(Target {
        base,
        entry: resolved,
        manifest: None,
    })
}

/// Subjects of a target.
struct Loaded {
    specs: Vec<Spec>,
    base: PathBuf,
    /// Machines that cannot be fuzzed, with the reason.
    skipped: BTreeMap<String, String>,
    /// World-1 digest of the package that declares every subject.
    digest: String,
}

fn load_specs(target: &Path) -> Result<Loaded, CliError> {
    let Target {
        base,
        entry,
        manifest,
    } = resolve_target(target)?;
    let source = match &manifest {
        None => None,
        Some(manifest) => match manifest.spec.driver.as_str() {
            "source" => Some(Subject::Source {
                eval: manifest.primary_source_eval().to_owned(),
                lines: corpus_lines(&base, manifest)?,
                engine: Box::default(),
            }),
            "kayo-tests" => None,
            driver => {
                return Err(CliError::InvalidArgument(format!(
                    "kayo fuzz does not generate inputs for driver `{driver}`"
                )));
            }
        },
    };
    let package = load_package(&entry)?;
    let mut skipped = BTreeMap::new();
    let mut subjects = Vec::new();
    if let Some(source) = source {
        subjects.push(source);
    } else {
        let machines = package.core.machines.iter();
        for m in machines.filter(|m| m.rules.iter().any(is_input_rule)) {
            if m.generic_params.is_empty() {
                subjects.push(machine_subject(&package.program, &package.core, m)?);
            } else {
                skipped.insert(m.name.clone(), "the machine is generic".to_owned());
            }
        }
    }
    if subjects.is_empty() {
        return Err(CliError::InvalidArgument(format!(
            "{} has no machine with an input rule",
            target.display()
        )));
    }
    let spec = |subject| Spec {
        fault: OnceCell::new(),
        program: package.program.clone(),
        core: package.core.clone(),
        subject,
    };
    Ok(Loaded {
        specs: subjects.into_iter().map(spec).collect(),
        base,
        skipped,
        digest: package.core.semantic_digest.clone(),
    })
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
    /// Result of running every promoted finding again.
    reverified: BTreeMap<String, String>,
}

impl FuzzReport {
    /// `agreed` needs a comparison of every trace and returned value, and a completed step of every
    /// input rule.
    fn decide(&self) -> &'static str {
        let agreed = |c: &Campaign| {
            c.agreed > 0
                && c.agreed == c.traces
                && c.unexercised.is_empty()
                && c.unobserved.is_empty()
        };
        if self.campaigns.iter().any(|c| !c.buckets.is_empty()) {
            "failed"
        } else if self.skipped.is_empty()
            && !self.campaigns.is_empty()
            && self.campaigns.iter().all(agreed)
        {
            "agreed"
        } else {
            "inconclusive"
        }
    }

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
                "  {}: {} trace(s) of {} trial(s), {} step(s), {} agreed, {}/{} argument(s) reused",
                c.subject, c.traces, c.trials, c.steps, c.agreed, c.reused, c.draws
            );
            for (reason, n) in &c.inconclusive {
                let _ = writeln!(out, "    {n} not compared: {reason}");
            }
            for rule in &c.unexercised {
                let count = c.rules.get(rule).copied().unwrap_or_default();
                let _ = writeln!(
                    out,
                    "    rule `{rule}` not exercised: {} attempted, {} skipped",
                    count.attempted, count.skipped
                );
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
        for (id, result) in &self.reverified {
            let _ = writeln!(out, "  promoted {id} run again: {result}");
        }
        out
    }
}

/// Why the entry module of `program` cannot name a type or machine that `source` uses, with the
/// change that lets it.
fn unnameable(program: &Program, source: &str) -> Result<Option<String>, LangError> {
    let Some(entry) = program.modules.last() else {
        return Ok(None);
    };
    let imported: BTreeSet<&str> = program.items[entry.items.clone()]
        .iter()
        .filter_map(|item| match item {
            TopItem::Import { names, .. } => Some(names),
            _ => None,
        })
        .flatten()
        .map(String::as_str)
        .collect();
    let mut missing: BTreeSet<(&str, String)> = BTreeSet::new();
    let mut fixes = BTreeSet::new();
    let tokens = lex(source)?;
    for (i, token) in tokens.iter().enumerate() {
        let TokenKind::Ident(name) = &token.kind else {
            continue;
        };
        let is_member = i > 0 && matches!(tokens[i - 1].kind, TokenKind::ColonColon);
        let declared = [DeclNamespace::Type, DeclNamespace::Machine]
            .into_iter()
            .find_map(|ns| Some((ns, program.decl_modules.get(ns, name)?)));
        let Some((ns, owner)) = declared.filter(|(_, owner)| !is_member && **owner != entry.id)
        else {
            continue;
        };
        let spelling = program.decl_modules.source_name(name);
        if spelling != name.as_str() {
            fixes.insert(format!(
                "rename `{spelling}` of module `{owner}`, because another module declares the same name"
            ));
            continue;
        }
        if imported.contains(name.as_str()) {
            continue;
        }
        let is_pub = program
            .modules
            .iter()
            .any(|m| m.id == *owner && m.exports.contains(&(ns, name.clone())));
        if !is_pub {
            fixes.insert(format!("declare `{name}` as `pub` in module `{owner}`"));
        }
        missing.insert((owner, name.clone()));
    }
    for (owner, name) in missing {
        fixes.insert(format!(
            "add `import {owner}::{{{name}}};` to module `{}`",
            entry.id
        ));
    }
    let fixes: Vec<String> = fixes.into_iter().collect();
    Ok((!fixes.is_empty()).then(|| {
        format!(
            "module `{}` cannot name every declaration that the promoted case uses; {}",
            entry.id,
            fixes.join("; ")
        )
    }))
}

/// Adds a finding that still reproduces to `manifest`.
fn promote(
    args: &FuzzArgs,
    manifest: &Path,
    adapter: &Adapter,
    spec: &Spec,
    finding: &FuzzFinding,
) -> Result<Promotion, String> {
    if let Some(reason) = spec.unpinnable(finding) {
        return Err(reason);
    }
    replay(&args.target, finding, adapter).map_err(|e| e.to_string())?;
    if finding.kind == FindingKind::KayoTest {
        let entry = resolve_target(manifest).map_err(|e| e.to_string())?.entry;
        let program = load_package(&entry).map_err(|e| e.to_string())?.program;
        if let Some(reason) = unnameable(&program, &finding.source).map_err(|e| e.to_string())? {
            return Err(reason);
        }
    }
    promote_finding(manifest, finding).map_err(|e| e.to_string())
}

/// Runs a promoted finding again: a leg on the new case, any other adapter on the input.
fn reverify(
    args: &FuzzArgs,
    adapter: &Adapter,
    finding: &FuzzFinding,
    promotion: &Promotion,
) -> Result<(), String> {
    let Adapter::Leg(leg) = adapter else {
        return replay(&args.target, finding, adapter).map_err(|e| e.to_string());
    };
    let legs = [CompareLeg::CoreEval, *leg];
    let (_, _, report) =
        run_kayo_flow(&promotion.manifest, Some(&legs), None).map_err(|e| e.to_string())?;
    let case = report.cases.iter().find(|c| c.id == finding.id);
    let outcome = |leg: CompareLeg| case.and_then(|c| c.legs.get(leg.as_str()));
    match (outcome(CompareLeg::CoreEval), outcome(*leg)) {
        (Some(a), Some(b)) if a != b => Ok(()),
        (Some(a), Some(_)) => Err(format!("both legs give {a}")),
        _ => Err("a leg gave no outcome".to_owned()),
    }
}

/// One line with the shrunk counterexample of `bucket`.
fn bucket_preview(subject: &str, bucket: &FailureBucket) -> String {
    let key = &bucket.key;
    let mut witness: String = bucket.witness.chars().take(MAX_PREVIEW_WITNESS).collect();
    if witness.len() < bucket.witness.len() {
        witness.push('…');
    }
    let at = if key.ast_head.is_empty() {
        String::new()
    } else {
        format!(" at `{}`", key.ast_head)
    };
    format!(
        "`{subject}`{at}: {} [{}], {} failure(s), shrunk to {witness}",
        key.error_code, key.leg_pair, bucket.count
    )
}

fn fuzz(args: &FuzzArgs, adapter: &Adapter) -> Result<FuzzReport, CliError> {
    let Loaded {
        specs,
        base,
        skipped,
        digest,
    } = load_specs(&args.target)?;
    let mut report = FuzzReport {
        schema: "kayo-fuzz/1",
        verdict: "inconclusive",
        adapter: adapter.label(),
        seed: args.seed,
        campaigns: Vec::new(),
        skipped,
        findings: Vec::new(),
        promoted: Vec::new(),
        not_promoted: BTreeMap::new(),
        reverified: BTreeMap::new(),
    };
    let dir = base.join(".kayo-fuzz");
    for spec in &specs {
        let campaign = match fuzz_subject(spec, adapter, args) {
            Ok(campaign) => campaign,
            Err(NoCampaign::SoundnessFault(reason)) => {
                return Err(CliError::Lang(Box::new(LangError::Backend {
                    backend: "fuzz",
                    detail: format!("`{}` has a soundness fault: {reason}", spec.name()),
                })));
            }
            Err(NoCampaign::Skipped(reason)) => {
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
                let manifest = resolve_hillclimb_manifest(manifest);
                match promote(args, &manifest, adapter, spec, finding) {
                    Ok(promotion) => {
                        let result = match reverify(args, adapter, finding, &promotion) {
                            Ok(()) => "reproduced".to_owned(),
                            Err(reason) => format!("not reproduced: {reason}"),
                        };
                        report.reverified.insert(finding.id.clone(), result);
                        report.promoted.push(promotion);
                    }
                    Err(reason) => {
                        report.not_promoted.insert(finding.id.clone(), reason);
                    }
                }
            }
        }
        report.campaigns.push(campaign);
    }
    report.verdict = report.decide();
    let receipt = fuzz_receipt(args, &digest, &report);
    crate::cache_adapter::record_user_campaign_receipt(&args.target, &receipt);
    Ok(report)
}

fn fuzz_receipt(
    args: &FuzzArgs,
    digest: &str,
    report: &FuzzReport,
) -> kayo_dsl::lang::campaign::CampaignReceipt {
    let status = match report.verdict {
        "agreed" => kayo_dsl::lang::campaign::CampaignStatus::Clean,
        "failed" => kayo_dsl::lang::campaign::CampaignStatus::Findings {
            count: report.findings.len().max(1),
        },
        _ => kayo_dsl::lang::campaign::CampaignStatus::Inconclusive,
    };
    let total_traces: usize = report.campaigns.iter().map(|c| c.traces).sum();
    let mut findings_preview: Vec<String> = report
        .campaigns
        .iter()
        .flat_map(|c| c.buckets.iter().map(|b| bucket_preview(&c.subject, b)))
        .take(MAX_PREVIEW)
        .collect();
    let skipped = report
        .skipped
        .iter()
        .map(|(subject, reason)| format!("skipped `{subject}`: {reason}"));
    findings_preview.extend(skipped.take(MAX_PREVIEW.saturating_sub(findings_preview.len())));
    let subjects: Vec<String> = report
        .campaigns
        .iter()
        .map(|c| format!("`{}`", c.subject))
        .collect();
    kayo_dsl::lang::campaign::CampaignReceipt {
        schema: kayo_dsl::lang::campaign::CAMPAIGN_RECEIPT_SCHEMA.to_owned(),
        kind: kayo_dsl::lang::campaign::CampaignKind::Fuzz,
        spec_world1_digest: digest.to_owned(),
        subject_or_adapter: Some(report.adapter.clone()),
        status,
        trials: Some(args.trials),
        steps: Some(args.steps),
        seed: Some(args.seed),
        max_exponent_tenths: None,
        crash_depth: None,
        summary: format!(
            "{} trace(s) across {} subject(s) ({}), {} skipped, {} finding(s) [{}]",
            total_traces,
            subjects.len(),
            subjects.join(", "),
            report.skipped.len(),
            report.findings.len(),
            report.verdict
        ),
        findings_preview,
        recorded_at_unix: kayo_dsl::lang::campaign::now_unix_secs(),
    }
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
            let loaded = specs.map_err(|e| failed(e.to_string()))?;
            let spec = loaded
                .specs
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

/// Adapter that replays `finding`. A command that only the finding file names is not trusted.
fn replay_adapter(args: &FuzzArgs, finding: &FuzzFinding) -> Result<Adapter, CliError> {
    if let Some(adapter) = &args.adapter {
        return Adapter::parse(adapter);
    }
    let adapter = Adapter::parse(&finding.adapter)?;
    if matches!(adapter, Adapter::Command(_)) && !args.allow_finding_adapter {
        return Err(CliError::PolicyViolation(format!(
            "the finding names the adapter command {:?}, which is not run by default; pass \
             --adapter <COMMAND>, or --allow-finding-adapter to run the command of the finding",
            finding.adapter
        )));
    }
    Ok(adapter)
}

const PASSED: &str = "passed";
/// Hint of a `--cliffs` run on a package whose entry module exports no function.
const NO_PUB_FNS: &str = "the entry module exports no functions; pass --all-fns or --cliffs-entry <fn>";

/// Result of a function whose [`ScalingReport::vacuous_rejection`] is set.
///
/// [`ScalingReport::vacuous_rejection`]: kayo_dsl::lang::audit::cliffs::ScalingReport::vacuous_rejection
const VACUOUS: &str =
    "inconclusive (vacuous: every doubling returned Err/None at constant cost)";

/// Report of `kayo fuzz --cliffs`.
#[derive(Debug, Serialize)]
struct CliffsSummary {
    schema: &'static str,
    /// `passed`, `failed` for a cliff, or `inconclusive` when a function was skipped or measured
    /// only on vacuous rejections, or none was measured.
    verdict: &'static str,
    /// `pub-fns` for the exports of the entry module, `all-fns`, or the function that `--cliffs-entry` names.
    scope: String,
    /// How to select functions when the scope has none.
    #[serde(skip_serializing_if = "Option::is_none")]
    hint: Option<&'static str>,
    entries: Vec<CliffsReport>,
    /// Functions that were not measured, with the reason.
    skipped: BTreeMap<String, String>,
}

/// Literal of size `n`: the integer `n`, a string of `n` characters, or a list of `n` elements.
///
/// Elements of a list do not grow with `n`. `None` for any other type except `Bool`.
fn sized_literal(ty: &TypeExpr, n: usize) -> Option<Expr> {
    Some(match ty {
        TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::I64
        | TypeExpr::U256
        | TypeExpr::Int => {
            let max = match ty {
                TypeExpr::U8 => u8::MAX.into(),
                TypeExpr::U16 => u16::MAX.into(),
                TypeExpr::U32 => u32::MAX.into(),
                _ => i64::MAX.into(),
            };
            let n = i128::try_from(n).unwrap_or(max).min(max);
            Expr::Int(n, CoreTy::Int(IntWidth::from_type(ty)))
        }
        TypeExpr::Bool => Expr::Bool(true, CoreTy::Bool),
        TypeExpr::Str => Expr::Str("a".repeat(n), CoreTy::Str),
        TypeExpr::List(t) => {
            let nested = matches!(**t, TypeExpr::Str | TypeExpr::List(_));
            let items = (1..=n.max(1))
                .map(|i| sized_literal(t, if nested { 1 } else { i }))
                .collect::<Option<Vec<_>>>()?;
            let ty = CoreTy::List(Box::new(items.first()?.ty().clone()));
            Expr::List(items, ty)
        }
        _ => return None,
    })
}

fn unmeasurable(f: &FnDecl) -> Option<String> {
    if !f.generic_params.is_empty() {
        return Some("the function is generic".to_owned());
    }
    if f.params.is_empty() {
        return Some("the function has no parameter".to_owned());
    }
    let param = f
        .params
        .iter()
        .find(|p| sized_literal(&p.ty, 1).is_none())?;
    Some(format!("no input generator for parameter `{}`", param.name))
}

fn measure_cliffs(
    args: &FuzzArgs,
    record: impl FnOnce(&kayo_dsl::lang::campaign::CampaignReceipt),
) -> Result<CliffsSummary, CliError> {
    let package = load_package(&resolve_target(&args.target)?.entry)?;
    let core = &package.core;
    let mut hint = None;
    let entries: Vec<&FnDecl> = if let Some(name) = &args.cliffs_entry {
        let entry = core.fns.iter().find(|f| f.name == *name).ok_or_else(|| {
            CliError::InvalidArgument(format!("--cliffs-entry: no function `{name}`"))
        })?;
        if let Some(reason) = unmeasurable(entry) {
            return Err(CliError::InvalidArgument(format!(
                "--cliffs-entry {name}: {reason}"
            )));
        }
        vec![entry]
    } else {
        let exports = package.program.entry_exports();
        let in_scope = |name: &str| {
            if args.all_fns {
                is_root_package_decl(&core.decl_modules, DeclNamespace::Value, name)
            } else {
                exports.contains(&(DeclNamespace::Value, name.to_owned()))
            }
        };
        let mut selected: Vec<&FnDecl> = core
            .fns
            .iter()
            .filter(|f| f.origin == FnOrigin::Source && in_scope(&f.name))
            .collect();
        if selected.is_empty() && !args.all_fns {
            hint = Some(NO_PUB_FNS);
        }
        selected.retain(|f| !f.params.is_empty());
        selected
    };
    let config = CliffConfig {
        seed: DEFAULT_CLIFFS_SEED ^ args.seed,
        ..CliffConfig::default()
    };
    let mut out = CliffsSummary {
        schema: "kayo-fuzz-cliffs/1",
        verdict: "inconclusive",
        scope: match &args.cliffs_entry {
            Some(name) => name.clone(),
            None if args.all_fns => "all-fns".to_owned(),
            None => "pub-fns".to_owned(),
        },
        hint,
        entries: Vec::new(),
        skipped: BTreeMap::new(),
    };
    for f in entries {
        let generate = |n: usize| -> Vec<Expr> {
            f.params
                .iter()
                .filter_map(|p| sized_literal(&p.ty, n))
                .collect()
        };
        let report = match unmeasurable(f) {
            Some(reason) => Err(reason),
            None => detect_cliffs(core, &f.name, generate, &config).map_err(|e| e.to_string()),
        };
        match report {
            Ok(report) => out.entries.push(report),
            Err(reason) => {
                out.skipped.insert(f.name.clone(), reason);
            }
        }
    }
    if out.entries.iter().any(|e| e.scaling.has_cliff()) {
        out.verdict = "failed";
    } else if out.skipped.is_empty()
        && !out.entries.is_empty()
        && !out.entries.iter().any(|e| e.scaling.vacuous_rejection)
    {
        out.verdict = PASSED;
    }
    let cliff_count = out
        .entries
        .iter()
        .filter(|e| e.scaling.has_cliff())
        .count();
    if args.cliffs_entry.is_none() {
        record(&cliffs_receipt(args, &core.semantic_digest, &out, cliff_count));
    }
    Ok(out)
}

/// One line with the growth, or the exhausted limit, that makes `report` a cliff.
fn cliff_preview(report: &CliffsReport) -> String {
    let mut causes: Vec<String> = report
        .scaling
        .cliffs()
        .map(|t| {
            let exponent = t.exponents.last().copied().unwrap_or_default();
            format!(
                "{:?} grows {:?}, exponent {exponent:.2}",
                t.metric, t.growth
            )
        })
        .collect();
    if let Some(limit) = &report.scaling.exhausted {
        causes.push(format!("size {} reaches {}", limit.size, limit.reason));
    }
    format!(
        "CLIFF in `{}`: {} ({})",
        report.entry,
        causes.join("; "),
        report.scaling.budget_snippet
    )
}

fn cliffs_receipt(
    args: &FuzzArgs,
    digest: &str,
    out: &CliffsSummary,
    cliff_count: usize,
) -> kayo_dsl::lang::campaign::CampaignReceipt {
    let max_exp_tenths = out
        .entries
        .iter()
        .flat_map(|e| e.scaling.trends.iter())
        .flat_map(|t| t.exponents.iter())
        .copied()
        .filter(|e| e.is_finite() && *e >= 0.0)
        .fold(None, |acc: Option<f64>, v| Some(acc.map_or(v, |a| a.max(v))))
        .map(|v| {
            let scaled = (v * 10.0).round();
            if scaled <= 0.0 {
                0_u32
            } else if scaled >= f64::from(u32::MAX) {
                u32::MAX
            } else {
                #[expect(
                    clippy::cast_possible_truncation,
                    clippy::cast_sign_loss,
                    reason = "bounded in 0..=u32::MAX"
                )]
                {
                    scaled as u32
                }
            }
        });
    let status = match out.verdict {
        PASSED => kayo_dsl::lang::campaign::CampaignStatus::Clean,
        "failed" => kayo_dsl::lang::campaign::CampaignStatus::Findings {
            count: cliff_count.max(1),
        },
        _ => kayo_dsl::lang::campaign::CampaignStatus::Inconclusive,
    };
    let mut findings_preview: Vec<String> = out
        .entries
        .iter()
        .filter(|e| e.scaling.has_cliff())
        .take(MAX_PREVIEW)
        .map(cliff_preview)
        .collect();
    findings_preview.extend(out.hint.map(str::to_owned));
    let vacuous = out
        .entries
        .iter()
        .filter(|e| e.scaling.vacuous_rejection)
        .map(|e| format!("`{}`: {VACUOUS}", e.entry));
    let skipped = out
        .skipped
        .iter()
        .map(|(name, reason)| format!("skipped `{name}`: {reason}"));
    let unjudged = vacuous.chain(skipped);
    findings_preview.extend(unjudged.take(MAX_PREVIEW.saturating_sub(findings_preview.len())));
    kayo_dsl::lang::campaign::CampaignReceipt {
        schema: kayo_dsl::lang::campaign::CAMPAIGN_RECEIPT_SCHEMA.to_owned(),
        kind: kayo_dsl::lang::campaign::CampaignKind::Cliffs,
        spec_world1_digest: digest.to_owned(),
        subject_or_adapter: Some(out.scope.clone()),
        status,
        trials: None,
        steps: None,
        seed: Some(args.seed),
        max_exponent_tenths: max_exp_tenths,
        crash_depth: None,
        summary: format!(
            "{} function(s) measured, {} cliff(s), {} vacuous, {} skipped [{}]",
            out.entries.len(),
            cliff_count,
            out.entries.iter().filter(|e| e.scaling.vacuous_rejection).count(),
            out.skipped.len(),
            out.verdict
        ),
        findings_preview,
        recorded_at_unix: kayo_dsl::lang::campaign::now_unix_secs(),
    }
}

impl CliffsSummary {
    fn render(&self) -> String {
        let mut out = format!(
            "fuzz cliffs [{}]: {}\n",
            self.scope,
            self.verdict.to_uppercase()
        );
        if let Some(hint) = self.hint {
            let _ = writeln!(out, "  {hint}");
        }
        for e in &self.entries {
            let _ = writeln!(
                out,
                "  {}: {}, {}",
                e.entry,
                if e.scaling.has_cliff() {
                    "CLIFF"
                } else if e.scaling.vacuous_rejection {
                    VACUOUS
                } else {
                    "no cliff"
                },
                e.scaling.budget_snippet
            );
            for t in e.scaling.cliffs() {
                let _ = writeln!(
                    out,
                    "    {:?} grows {:?}, exponents {:.2?}",
                    t.metric, t.growth, t.exponents
                );
            }
            if let Some(limit) = &e.scaling.exhausted {
                let _ = writeln!(out, "    size {} reaches {}", limit.size, limit.reason);
            }
            if !e.scaling.uncounted_operations.is_empty() {
                let operations: Vec<&str> = e
                    .scaling
                    .uncounted_operations
                    .iter()
                    .map(String::as_str)
                    .collect();
                let _ = writeln!(out, "    only in wall time: {}", operations.join(", "));
            }
        }
        for (name, reason) in &self.skipped {
            let _ = writeln!(out, "  {name}: skipped, {reason}");
        }
        out
    }
}

/// One failing crash image of a refinement.
#[derive(Debug, Serialize)]
struct CrashFailureSummary {
    depth: usize,
    crash_step_index: usize,
    crash_rule: String,
    /// Canonical fault of the last crash for each persistent tape.
    faults: BTreeMap<String, String>,
    observed_mismatch: String,
    diagnosis: CrashDiagnosisSummary,
    /// ITF trace of every incarnation of the run.
    itf: PathBuf,
}

/// One barrier that the implementation needs.
#[derive(Debug, Serialize)]
struct BarrierSiteSummary {
    machine: String,
    before_rule: String,
    after_rule: Option<String>,
    barrier_tape: String,
    barrier_rule: String,
}

impl From<&BarrierSite> for BarrierSiteSummary {
    fn from(site: &BarrierSite) -> Self {
        let BarrierSite {
            machine,
            before_rule,
            after_rule,
            barrier_tape,
            barrier_rule,
        } = site.clone();
        Self {
            machine,
            before_rule,
            after_rule,
            barrier_tape,
            barrier_rule,
        }
    }
}

impl std::fmt::Display for BarrierSiteSummary {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "`{}.{}` in `{}` after `{}`",
            self.barrier_tape, self.barrier_rule, self.machine, self.before_rule
        )?;
        match &self.after_rule {
            Some(rule) => write!(f, " and before `{rule}`"),
            None => Ok(()),
        }
    }
}

#[derive(Debug, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum CrashDiagnosisSummary {
    MissingBarrier {
        /// Every barrier of the repair; no barrier can be left out.
        sites: Vec<BarrierSiteSummary>,
        verified_images: usize,
    },
    AtomicityOrRecovery {
        detail: String,
    },
    RecoveryFailed {
        detail: String,
    },
}

impl From<&CrashDiagnosis> for CrashDiagnosisSummary {
    fn from(diagnosis: &CrashDiagnosis) -> Self {
        match diagnosis {
            CrashDiagnosis::MissingBarrier {
                sites,
                verified_images,
            } => Self::MissingBarrier {
                sites: sites.iter().map(Into::into).collect(),
                verified_images: *verified_images,
            },
            CrashDiagnosis::AtomicityOrRecovery { detail } => Self::AtomicityOrRecovery {
                detail: detail.clone(),
            },
            CrashDiagnosis::RecoveryFailed { detail } => Self::RecoveryFailed {
                detail: detail.clone(),
            },
        }
    }
}

impl std::fmt::Display for CrashDiagnosisSummary {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::MissingBarrier {
                sites,
                verified_images,
            } => {
                f.write_str("MissingBarrier { insert ")?;
                if sites.len() > 1 {
                    write!(f, "all {} of ", sites.len())?;
                }
                for (i, site) in sites.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    if sites.len() > 1 {
                        write!(f, "({}) ", i + 1)?;
                    }
                    write!(f, "{site}")?;
                }
                write!(f, "; the repair passes {verified_images} image(s) }}")
            }
            Self::AtomicityOrRecovery { detail } => write!(f, "AtomicityOrRecovery {{ {detail} }}"),
            Self::RecoveryFailed { detail } => write!(f, "RecoveryFailed {{ {detail} }}"),
        }
    }
}

/// Crash check of one refinement.
#[derive(Debug, Serialize)]
struct CrashRefinementSummary {
    refinement: String,
    impl_machine: String,
    spec_machine: String,
    /// `passed`, `failed`, or `inconclusive`.
    status: &'static str,
    /// Whether every fault was applied at the crash points of the sampled schedules: `exhaustive`
    /// or `sampled`.
    coverage: &'static str,
    traces_checked: usize,
    images_checked: usize,
    depth1_images: usize,
    depth2_images: usize,
    images_pruned_duplicates: usize,
    /// Faults, crash points and images without a verdict.
    images_undecided: usize,
    failures: Vec<CrashFailureSummary>,
    /// Evaluation that contradicted what the checker established; the check then `failed`.
    #[serde(skip_serializing_if = "Option::is_none")]
    soundness_fault: Option<String>,
    skipped_reasons: Vec<String>,
}

/// Report of `kayo fuzz --crash-dst`.
#[derive(Debug, Serialize)]
struct CrashSummary {
    schema: &'static str,
    /// `passed`, `failed`, or `inconclusive`.
    verdict: &'static str,
    max_depth: usize,
    refinements: Vec<CrashRefinementSummary>,
    /// Refinements with a `crash` clause that `--refinement` leaves out.
    not_selected: Vec<String>,
    /// Whether the run speaks for the whole specification, so that it records a campaign receipt.
    records_receipt: bool,
    hint: Option<String>,
}

const fn crash_status_text(status: CrashStatus) -> &'static str {
    match status {
        CrashStatus::Passed => PASSED,
        CrashStatus::Failed => "failed",
        CrashStatus::Inconclusive => "inconclusive",
    }
}

const fn crash_diagnosis_kind(diagnosis: &CrashDiagnosis) -> &'static str {
    match diagnosis {
        CrashDiagnosis::MissingBarrier { .. } => "missing-barrier",
        CrashDiagnosis::AtomicityOrRecovery { .. } => "atomicity-or-recovery",
        CrashDiagnosis::RecoveryFailed { .. } => "recovery-failed",
    }
}

/// Specification and directory of the traces that `--crash-dst` saves.
struct CrashTraceStore<'a> {
    dir: PathBuf,
    entry: String,
    spec_world1_digest: &'a str,
}

/// File name of a crash trace of `refinement`, up to its index.
fn crash_trace_prefix(refinement: &str) -> String {
    let name: String = refinement
        .chars()
        .map(|c| {
            if c.is_alphanumeric() || c == '_' {
                c
            } else {
                '-'
            }
        })
        .collect();
    format!("crash-{name}-")
}

/// Deletes every trace of `refinement` that an earlier run saved in `dir`.
fn remove_crash_traces(dir: &Path, refinement: &str) -> Result<(), CliError> {
    let entries = match std::fs::read_dir(dir) {
        Ok(entries) => entries,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(e.into()),
    };
    let prefix = crash_trace_prefix(refinement);
    for entry in entries {
        let entry = entry?;
        let is_trace = entry.file_name().to_str().is_some_and(|name| {
            // The digits keep the traces of a refinement whose name extends this one.
            name.strip_prefix(&prefix)
                .and_then(|rest| rest.strip_suffix(".itf.json"))
                .is_some_and(|i| !i.is_empty() && i.bytes().all(|b| b.is_ascii_digit()))
        });
        if is_trace {
            std::fs::remove_file(entry.path())?;
        }
    }
    Ok(())
}

fn persist_crash_trace(
    store: &CrashTraceStore<'_>,
    index: usize,
    failure: &CrashRefinementFailure,
) -> Result<PathBuf, CliError> {
    let traces: Vec<MachineTraceRecorder> = failure
        .epochs
        .iter()
        .map(|e| MachineTraceRecorder::from_parts(e.steps.clone(), e.end.clone()))
        .collect();
    let incarnations: Vec<CrashIncarnationInput<'_>> = failure
        .epochs
        .iter()
        .zip(&traces)
        .map(|(e, trace)| CrashIncarnationInput {
            incarnation: e.incarnation,
            crash_faults: &e.crash_faults,
            trace,
        })
        .collect();
    let mut text = export_crash_trace_to_itf_string(
        &incarnations,
        &CrashItfMeta {
            entry: &store.entry,
            spec_world1_digest: store.spec_world1_digest,
            refinement: &failure.refinement,
            depth: failure.depth,
            diagnosis: crash_diagnosis_kind(&failure.diagnosis),
            observed_mismatch: &failure.observed_mismatch,
        },
    )?;
    text.push('\n');
    std::fs::create_dir_all(&store.dir)?;
    let prefix = crash_trace_prefix(&failure.refinement);
    let path = store.dir.join(format!("{prefix}{index}.itf.json"));
    std::fs::write(&path, text)?;
    Ok(path)
}

fn summarize_crash_report(
    store: &CrashTraceStore<'_>,
    report: CrashRefinementReport,
) -> Result<CrashRefinementSummary, CliError> {
    remove_crash_traces(&store.dir, &report.refinement)?;
    let failures = report
        .failures
        .iter()
        .enumerate()
        .map(|(i, f)| {
            Ok(CrashFailureSummary {
                depth: f.depth,
                crash_step_index: f.crash_step_index,
                crash_rule: f.crash_rule_name.clone(),
                faults: f
                    .faults
                    .iter()
                    .map(|(tape, fault)| (tape.clone(), canonicalize_val(fault)))
                    .collect(),
                observed_mismatch: f.observed_mismatch.clone(),
                diagnosis: (&f.diagnosis).into(),
                itf: persist_crash_trace(store, i, f)?,
            })
        })
        .collect::<Result<_, CliError>>()?;
    Ok(CrashRefinementSummary {
        refinement: report.refinement,
        impl_machine: report.impl_machine,
        spec_machine: report.spec_machine,
        status: crash_status_text(report.status),
        coverage: match report.coverage {
            CrashCoverageMode::Exhaustive => "exhaustive",
            CrashCoverageMode::Sampled => "sampled",
        },
        traces_checked: report.traces_checked,
        images_checked: report.images_checked,
        depth1_images: report.depth1_images,
        depth2_images: report.depth2_images,
        images_pruned_duplicates: report.images_pruned_duplicates,
        images_undecided: report.images_undecided,
        failures,
        soundness_fault: report.soundness_fault,
        skipped_reasons: report.skipped_reasons,
    })
}

/// Checks the crash refinements of the target, and passes the campaign receipt to `record` unless
/// `--refinement` leaves out a refinement with a `crash` clause.
fn check_crashes(
    args: &FuzzArgs,
    record: impl FnOnce(&kayo_dsl::lang::campaign::CampaignReceipt),
) -> Result<CrashSummary, CliError> {
    let target = resolve_target(&args.target)?;
    let package = load_package(&target.entry)?;
    let core = &package.core;
    let config = CrashRefinementConfig {
        max_depth: args.crash_depth,
        ..CrashRefinementConfig::default()
    };
    let mut not_selected = Vec::new();
    let mut hint = None;
    let reports = if let Some(name) = &args.refinement {
        let Some(selected) = core.refinements.iter().find(|r| r.name == *name) else {
            return Err(CliError::InvalidArgument(format!(
                "--refinement: no refinement `{name}`"
            )));
        };
        let others = core.refinements.iter().filter(|r| r.name != *name);
        not_selected.extend(others.filter(|r| r.crash.is_some()).map(|r| r.name.clone()));
        if selected.crash.is_some() {
            vec![check_crash_refinement(core, name, &config)]
        } else {
            hint = Some(format!("refinement `{name}` has no `crash` clause"));
            Vec::new()
        }
    } else {
        check_all_crash_refinements(core, &config)
    };
    let status = if reports.iter().any(|r| r.status == CrashStatus::Failed) {
        CrashStatus::Failed
    } else if !reports.is_empty() && reports.iter().all(|r| r.status == CrashStatus::Passed) {
        CrashStatus::Passed
    } else {
        CrashStatus::Inconclusive
    };
    let entry = target.entry.strip_prefix(&target.base);
    let store = CrashTraceStore {
        dir: target.base.join(".kayo-fuzz"),
        entry: entry.unwrap_or(&target.entry).display().to_string(),
        spec_world1_digest: &core.semantic_digest,
    };
    let refinements = reports
        .into_iter()
        .map(|r| summarize_crash_report(&store, r))
        .collect::<Result<Vec<_>, _>>()?;
    if refinements.is_empty() {
        hint.get_or_insert_with(|| NO_CRASH_CLAUSE.to_owned());
    }
    let out = CrashSummary {
        schema: "kayo-fuzz-crash/3",
        verdict: crash_status_text(status),
        max_depth: args.crash_depth,
        hint,
        refinements,
        records_receipt: not_selected.is_empty(),
        not_selected,
    };
    if out.records_receipt {
        record(&crash_receipt(&core.semantic_digest, status, &out));
    }
    Ok(out)
}

fn crash_receipt(
    digest: &str,
    status: CrashStatus,
    out: &CrashSummary,
) -> kayo_dsl::lang::campaign::CampaignReceipt {
    use kayo_dsl::lang::campaign::{
        CAMPAIGN_RECEIPT_SCHEMA, CampaignKind, CampaignReceipt, CampaignStatus, now_unix_secs,
    };
    let failures: usize = out
        .refinements
        .iter()
        .map(|r| r.failures.len() + usize::from(r.soundness_fault.is_some()))
        .sum();
    let images: usize = out.refinements.iter().map(|r| r.images_checked).sum();
    let status = match status {
        CrashStatus::Failed => CampaignStatus::Findings {
            count: failures.max(1),
        },
        CrashStatus::Passed => CampaignStatus::Clean,
        CrashStatus::Inconclusive => CampaignStatus::Inconclusive,
    };
    let failing = out.refinements.iter().flat_map(|r| {
        r.failures.iter().map(move |f| {
            format!(
                "{}: depth {} crash after `{}`: {}; {}",
                r.refinement, f.depth, f.crash_rule, f.observed_mismatch, f.diagnosis
            )
        })
    });
    let undecided = out
        .refinements
        .iter()
        .filter(|r| r.status == "inconclusive")
        .flat_map(|r| {
            r.skipped_reasons
                .iter()
                .map(move |reason| format!("{}: {reason}", r.refinement))
        });
    let faults = out.refinements.iter().filter_map(|r| {
        let reason = r.soundness_fault.as_ref()?;
        Some(format!("{}: soundness fault: {reason}", r.refinement))
    });
    let findings_preview = faults
        .chain(failing)
        .chain(undecided)
        .chain(out.hint.clone())
        .take(MAX_PREVIEW)
        .collect();
    let names: Vec<&str> = out
        .refinements
        .iter()
        .map(|r| r.refinement.as_str())
        .collect();
    CampaignReceipt {
        schema: CAMPAIGN_RECEIPT_SCHEMA.to_owned(),
        kind: CampaignKind::CrashDst,
        spec_world1_digest: digest.to_owned(),
        subject_or_adapter: (!names.is_empty()).then(|| names.join(", ")),
        status,
        trials: None,
        steps: None,
        seed: None,
        max_exponent_tenths: None,
        crash_depth: Some(out.max_depth),
        summary: format!(
            "{} refinement(s) to crash depth {}, {images} image(s), {failures} failure(s) [{}]",
            names.len(),
            out.max_depth,
            out.verdict
        ),
        findings_preview,
        recorded_at_unix: now_unix_secs(),
    }
}

impl CrashSummary {
    fn render(&self) -> String {
        let mut out = format!(
            "fuzz crash-dst [depth {}]: {}\n",
            self.max_depth,
            self.verdict.to_uppercase()
        );
        if let Some(hint) = &self.hint {
            let _ = writeln!(out, "  {hint}");
        }
        for r in &self.refinements {
            let faults = if r.coverage == "exhaustive" {
                format!(
                    "exhaustive faults over {} sampled schedules",
                    r.traces_checked
                )
            } else {
                format!("sampled faults over {} schedules", r.traces_checked)
            };
            let _ = writeln!(
                out,
                "  {} ({} => {}): {}, {faults}\n    {} image(s): {} at depth 1, {} at depth 2+, {} duplicate(s) pruned, {} undecided",
                r.refinement,
                r.impl_machine,
                r.spec_machine,
                r.status.to_uppercase(),
                r.images_checked,
                r.depth1_images,
                r.depth2_images,
                r.images_pruned_duplicates,
                r.images_undecided
            );
            if let Some(reason) = &r.soundness_fault {
                let _ = writeln!(out, "    SOUNDNESS FAULT: {reason}");
            }
            for f in r.failures.iter().take(MAX_SHOWN_CRASHES) {
                let faults: Vec<String> = f
                    .faults
                    .iter()
                    .map(|(tape, fault)| format!("{tape} = {fault}"))
                    .collect();
                let _ = writeln!(
                    out,
                    "    depth {}, crash after step {} `{}`, faults [{}]\n      {}\n      {}\n      itf: {}",
                    f.depth,
                    f.crash_step_index,
                    f.crash_rule,
                    faults.join(", "),
                    f.observed_mismatch,
                    f.diagnosis,
                    f.itf.display()
                );
            }
            let more = r.failures.len().saturating_sub(MAX_SHOWN_CRASHES);
            if more > 0 {
                let _ = writeln!(out, "    {more} more failure(s) in the --json report");
            }
            for reason in &r.skipped_reasons {
                let _ = writeln!(out, "    skipped: {reason}");
            }
        }
        for name in &self.not_selected {
            let _ = writeln!(out, "  {name}: not selected");
        }
        if !self.records_receipt {
            let _ = writeln!(out, "  note: {PARTIAL_RECEIPT_NOTE}");
        }
        if self.refinements.iter().any(|r| !r.failures.is_empty()) {
            let _ = writeln!(out, "  note: {ITF_NOTE}");
        }
        out
    }
}

/// Payload of the adapter protocol: decoded with a specification, or plain JSON without one.
#[derive(Clone)]
enum Payload<T> {
    Json(Value),
    Typed(T),
}

/// Tapes and typestate.
type MachineState = (Tapes, Val);

/// State of an adapter session and the steps that reached it.
#[derive(Clone)]
struct Session {
    tapes: Tapes,
    state: Val,
    /// Index of the initial typestate; `None` when that typestate has a payload.
    start: Option<usize>,
    trace: Trace,
    /// Reference evaluation of `trace`; `None` before its first step.
    reference: Option<Reference>,
}

/// Reference evaluation of a trace, or how it ended before the last step.
type Reference = Result<SavedSession, TraceEnd>;

/// `kayo-adapter/1` implementation that steps a machine of a specification on one Kayo leg.
struct KayoStepAdapter {
    leg: CompareLeg,
    spec: Option<Rc<Spec>>,
}

/// Endpoint of `kayo dsl adapter`. Without `target` it echoes payloads as plain JSON and serves
/// `run`, but no `step`.
///
/// # Errors
/// Returns [`CliError`] when `target` does not load or does not name one machine.
pub(crate) fn leg_endpoint(
    leg: CompareLeg,
    target: Option<&Path>,
    machine: Option<&str>,
) -> Result<Box<dyn AdapterEndpoint>, CliError> {
    let Some(target) = target else {
        return Ok(Box::new(AdapterServer::new(KayoStepAdapter {
            leg,
            spec: None,
        })));
    };
    let mut specs = load_specs(target)?.specs;
    specs.retain(|s| {
        matches!(s.subject, Subject::Machine { .. }) && machine.is_none_or(|m| m == s.name())
    });
    let names: Vec<&str> = specs.iter().map(Spec::name).collect();
    if names.len() != 1 {
        return Err(CliError::InvalidArgument(format!(
            "`kayo dsl adapter` steps one machine; --machine selects one of {names:?}"
        )));
    }
    Ok(Box::new(AdapterServer::new(KayoStepAdapter {
        leg,
        spec: specs.pop().map(Rc::new),
    })))
}

impl Spec {
    fn machine(&self) -> Result<&CoreMachine, String> {
        match &self.subject {
            Subject::Machine { machine, .. } => Ok(machine),
            Subject::Source { .. } => Err("the specification has no machine".to_owned()),
        }
    }

    /// Tapes and typestate of an encoded state.
    fn decode_state(&self, state: &Value) -> Result<MachineState, String> {
        let machine = self.machine()?;
        let tapes = machine
            .tapes
            .iter()
            .map(|t| Ok((t.name.clone(), decode(&self.core, &t.ty, &state[&t.name])?)))
            .collect::<Result<_, String>>()?;
        let typestate = if machine.states.is_empty() {
            Val::Unit
        } else {
            let none = (&[][..], &[][..]);
            decode_variant(
                &self.core,
                &machine.name,
                &machine.states,
                none,
                &state[STATE_VAR],
            )?
        };
        Ok((tapes, typestate))
    }

    /// Reads an event of the machine, or a returned value, which has the type of its rule.
    fn decode_event(&self, event: &Value) -> Result<Val, String> {
        let machine = self.machine()?;
        machine
            .emits
            .iter()
            .chain(machine.rules.iter().filter_map(returned_type))
            .filter_map(|ty| decode(&self.core, ty, event).ok())
            .find(|v| itf_values(std::slice::from_ref(v))[..] == [event.clone()])
            .ok_or_else(|| format!("{event} is not an event of `{}`", machine.name))
    }

    /// `core` with the typestate of index `start` of the machine as its initial one.
    fn core_from<'c>(
        &self,
        start: usize,
        core: &'c CoreProgram,
    ) -> Result<Cow<'c, CoreProgram>, String> {
        if start == 0 {
            return Ok(Cow::Borrowed(core));
        }
        core.try_reseal(|d| {
            for m in d.machines.iter_mut().filter(|m| m.name == self.name()) {
                m.states.swap(0, start);
            }
        })
        .map(Cow::Owned)
        .map_err(|e| e.to_string())
    }

    /// Steps the last action of `trace` on the reference, which evaluated the earlier ones.
    fn step_reference(
        &self,
        start: usize,
        trace: &Trace,
        earlier: Option<&Reference>,
    ) -> Result<(Reference, Option<FiredStep>), String> {
        let step = trace.steps.last().ok_or("the trace has no step")?;
        let core = self.core_from(start, &self.core)?;
        let prepared = PreparedProgram::new(&core);
        let limits = NormativeLimits::DEFAULT;
        let session = match earlier {
            Some(Err(end)) => return Ok((Err(end.clone()), None)),
            Some(Ok(saved)) => MachineSession::restore(&prepared, self.name(), saved, limits),
            None => MachineSession::init(&prepared, self.name(), trace.init.clone(), limits),
        };
        let fired = session.and_then(|mut session| {
            let fired = session.fire(&step.rule, step.args.clone())?;
            Ok((session.save(), fired))
        });
        Ok(match fired {
            Ok((saved, fired)) => (Ok(saved), Some(fired)),
            Err(EvalOutcome::SoundnessFault { reason }) => return Err(self.note_fault(&reason)),
            Err(end) => (Err(end.into()), None),
        })
    }

    /// Steps the last action of `trace` on `leg`; the state is `None` unless the step completed.
    /// `reference` and `fired` are those of [`Self::step_reference`].
    fn step_on(
        &self,
        leg: CompareLeg,
        start: usize,
        trace: &Trace,
        reference: &Reference,
        fired: Option<FiredStep>,
    ) -> Result<(StepEffect<Val>, Option<MachineState>), String> {
        let ended = |outcome| {
            let events = Vec::new();
            Ok((StepEffect { events, outcome }, None))
        };
        if leg == CompareLeg::CoreEval {
            return match (reference, fired) {
                (Ok(_), Some(fired)) => {
                    let Val::Step(after) = &fired.state_after else {
                        return Err("the step has no state".to_owned());
                    };
                    let StepVal { tapes, state, .. } = &**after;
                    let mut events = fired.events;
                    let rule = trace.steps.last().map(|s| s.rule.as_str());
                    if rule.is_some_and(|rule| self.returned(rule).is_some()) {
                        events.extend(fired.returned);
                    }
                    let effect = StepEffect {
                        events,
                        outcome: StepOutcome::Stepped,
                    };
                    Ok((effect, Some((tapes.clone(), state.clone()))))
                }
                (Err(TraceEnd::SoundnessFault(reason)), _) => Err(self.note_fault(reason)),
                (Err(TraceEnd::Refused(code)), _) => {
                    ended(StepOutcome::Refused { code: code.clone() })
                }
                (end, _) => ended(StepOutcome::Incomplete {
                    reason: format!("{:?}", end.as_ref().err().unwrap_or(&TraceEnd::Ok)),
                }),
            };
        }
        if let Some(step) = trace.steps.last()
            && self.returned(&step.rule).is_some()
            && !self.observes(trace)
        {
            return ended(StepOutcome::Incomplete {
                reason: format!(
                    "{} does not observe the value `{}` returns",
                    leg.as_str(),
                    step.rule
                ),
            });
        }
        let legs = [CompareLeg::CoreEval, leg];
        let outcomes = self
            .outcomes_from(start, &legs, std::slice::from_ref(trace))?
            .concat();
        let [expected, outcome] = &outcomes[..] else {
            return Err("a leg returned no outcome".to_owned());
        };
        match (outcome, reference) {
            (CanonicalOutcome::Finished { value }, _) => {
                let step = self
                    .last_step(trace, value)
                    .ok_or_else(|| format!("the outcome is not a trace: {value}"))?;
                let state = self.decode_state(&Value::Object(step.state))?;
                let events = step.events.iter().map(|e| self.decode_event(e));
                let effect = StepEffect {
                    events: events.collect::<Result<_, _>>()?,
                    outcome: StepOutcome::Stepped,
                };
                Ok((effect, Some(state)))
            }
            (CanonicalOutcome::Refused { .. }, Err(TraceEnd::Refused(code)))
                if outcome == expected =>
            {
                ended(StepOutcome::Refused { code: code.clone() })
            }
            (CanonicalOutcome::Refused { code, .. }, _) => {
                ended(StepOutcome::Refused { code: code.clone() })
            }
            (other, _) => ended(StepOutcome::Incomplete {
                reason: format!("{other:?}"),
            }),
        }
    }
}

impl StepAdapter for KayoStepAdapter {
    type State = Payload<Session>;
    type Action = (String, Payload<Vec<Val>>);
    type Event = Payload<Val>;

    fn decode_state(&self, state: &Value) -> Result<Self::State, String> {
        let Some(spec) = &self.spec else {
            return Ok(Payload::Json(state.clone()));
        };
        let (tapes, typestate) = spec.decode_state(state)?;
        let start = match &typestate {
            Val::Ctor(cv) if cv.args.is_empty() => {
                let name = &cv.variant;
                let machine = spec.machine()?;
                machine.states.iter().position(|s| s.name == *name)
            }
            Val::Unit => Some(0),
            _ => None,
        };
        Ok(Payload::Typed(Session {
            trace: Trace {
                init: tapes.clone(),
                steps: Vec::new(),
            },
            tapes,
            state: typestate,
            start,
            reference: None,
        }))
    }

    fn encode_state(&self, state: &Self::State) -> Result<Value, String> {
        let session = match state {
            Payload::Json(state) => return Ok(state.clone()),
            Payload::Typed(session) => session,
        };
        let contents: Vec<Val> = session.tapes.values().cloned().collect();
        let names = session.tapes.keys().cloned();
        let mut vars: Map<String, Value> = names.zip(itf_values(&contents)).collect();
        if session.state != Val::Unit {
            let state = itf_values(std::slice::from_ref(&session.state));
            vars.extend(state.into_iter().map(|v| (STATE_VAR.to_owned(), v)));
        }
        Ok(Value::Object(vars))
    }

    fn decode_action(&self, action: &ActionPayload) -> Result<Self::Action, String> {
        let rule = action.rule.clone();
        let Some(spec) = &self.spec else {
            return Ok((rule, Payload::Json(Value::Array(action.inputs.clone()))));
        };
        let machine = spec.machine()?;
        let decl = machine
            .rules
            .iter()
            .find(|r| r.name == rule && is_input_rule(r))
            .ok_or_else(|| format!("`{}` has no input rule `{rule}`", machine.name))?;
        let params = parameters(decl);
        if params.len() != action.inputs.len() {
            return Err(format!("`{rule}` takes {} argument(s)", params.len()));
        }
        let args = params
            .iter()
            .zip(&action.inputs)
            .map(|((_, ty), v)| decode(&spec.core, ty, v))
            .collect::<Result<_, _>>()?;
        Ok((rule, Payload::Typed(args)))
    }

    fn encode_action(&self, (rule, args): &Self::Action) -> Result<ActionPayload, String> {
        Ok(ActionPayload {
            rule: rule.clone(),
            inputs: match args {
                Payload::Json(args) => args.as_array().cloned().unwrap_or_default(),
                Payload::Typed(args) => itf_values(args),
            },
        })
    }

    fn decode_event(&self, event: &Value) -> Result<Self::Event, String> {
        self.spec.as_ref().map_or_else(
            || Ok(Payload::Json(event.clone())),
            |spec| spec.decode_event(event).map(Payload::Typed),
        )
    }

    fn encode_event(&self, event: &Self::Event) -> Result<Value, String> {
        match event {
            Payload::Json(event) => Ok(event.clone()),
            Payload::Typed(event) => itf_values(std::slice::from_ref(event))
                .pop()
                .ok_or_else(|| "the event has no encoding".to_owned()),
        }
    }

    fn step(
        &mut self,
        state: &mut Self::State,
        (rule, args): &Self::Action,
    ) -> Result<StepEffect<Self::Event>, String> {
        let (Some(spec), Payload::Typed(session), Payload::Typed(args)) = (&self.spec, state, args)
        else {
            return Err("`step` needs a specification: start the adapter with --spec".to_owned());
        };
        let start = session
            .start
            .ok_or("a session cannot start in a typestate with a payload")?;
        let mut trace = session.trace.clone();
        trace.steps.push(Step {
            rule: rule.clone(),
            args: args.clone(),
        });
        let (reference, fired) =
            spec.step_reference(start, &trace, session.reference.as_ref())?;
        let (effect, next) = spec.step_on(self.leg, start, &trace, &reference, fired)?;
        if let Some((tapes, state)) = next {
            session.tapes = tapes;
            session.state = state;
            session.trace = trace;
            session.reference = Some(reference);
        }
        Ok(StepEffect {
            events: effect.events.into_iter().map(Payload::Typed).collect(),
            outcome: effect.outcome,
        })
    }

    fn run(&mut self, _case: &str, input: &str) -> CanonicalOutcome {
        evaluate_leg(self.leg, input)
    }
}

/// Text of `report` as JSON, or `rendered`.
fn output(
    report: &impl Serialize,
    json: bool,
    rendered: impl FnOnce() -> String,
) -> Result<String, CliError> {
    if !json {
        return Ok(rendered());
    }
    let mut out = serde_json::to_string_pretty(report)?;
    out.push('\n');
    Ok(out)
}

/// Executes `kayo fuzz` and returns `(clean_exit, rendered_output)`.
///
/// A campaign exits cleanly only when every trace and returned value was compared and agreed, and
/// every input rule completed a step.
/// A replay exits cleanly only when the recorded failure appears again.
///
/// # Errors
/// Returns [`CliError`] on an invalid target or adapter, and for a stale finding.
pub fn run(args: &FuzzArgs, json: bool) -> Result<(bool, String), CliError> {
    if args.cliffs {
        let report = measure_cliffs(args, |receipt| {
            crate::cache_adapter::record_user_campaign_receipt(&args.target, receipt);
        })?;
        return Ok((
            report.verdict == PASSED,
            output(&report, json, || report.render())?,
        ));
    }
    if args.crash_dst {
        let report = check_crashes(args, |receipt| {
            crate::cache_adapter::record_user_campaign_receipt(&args.target, receipt);
        })?;
        return Ok((
            report.verdict == PASSED,
            output(&report, json, || report.render())?,
        ));
    }
    if let Some(path) = &args.replay {
        let finding = load_finding(path).map_err(|e| CliError::PolicyViolation(e.to_string()))?;
        let adapter = replay_adapter(args, &finding)?;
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
            .unwrap_or(kayo_dsl::lang::campaign::DEFAULT_FUZZ_ADAPTER.as_str()),
    )?;
    let report = fuzz(args, &adapter)?;
    let clean = report.verdict == "agreed" && report.not_promoted.is_empty();
    Ok((clean, output(&report, json, || report.render())?))
}

#[cfg(test)]
mod tests {
    use super::*;
    use kayo_dsl::lang::audit::load_flow_audit_metadata;
    use kayo_dsl::lang::elaborate_spec;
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
            allow_finding_adapter: false,
            export_debug_rust: false,
            cliffs: false,
            all_fns: false,
            cliffs_entry: None,
            crash_dst: false,
            crash_depth: 2,
            refinement: None,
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
        assert_eq!(meta.obligation, std::slice::from_ref(&promotion.obligation));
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

    /// Runs the promoted case of `report` on its manifest and returns whether it holds.
    fn promoted_case_holds(report: &FuzzReport) -> bool {
        let [promotion] = &report.promoted[..] else {
            panic!("{}", report.render());
        };
        let legs = [CompareLeg::CoreEval, CompareLeg::Native];
        let (_, _, flow) = run_kayo_flow(&promotion.manifest, Some(&legs), None).expect("flow");
        let case = flow.cases.iter().find(|c| c.id == promotion.obligation.id);
        case.expect("promoted case").holds
    }

    #[test]
    fn fuzz_promotes_a_returned_value_that_reproduces_the_bug() {
        let (dir, mut args) = flow();
        args.promote = Some(args.target.clone());
        let report = fuzz(&args, &store(Bug::PeeksDeleted)).expect("fuzz");
        let [bucket] = &report.campaigns[0].buckets[..] else {
            panic!("{}", report.render());
        };
        assert_eq!(bucket.key.error_code, RETURNED);
        assert!(
            bucket.witness.ends_with(".put(0, 0).delete(0).peek(0)"),
            "{bucket:?}"
        );
        assert!(report.not_promoted.is_empty(), "{}", report.render());
        let results: Vec<&str> = report.reverified.values().map(String::as_str).collect();
        assert_eq!(results, ["reproduced"], "{}", report.render());
        assert!(promoted_case_holds(&report));

        let entry = dir.path().join("main.kayo");
        let fixed = fs::read_to_string(&entry).expect("spec");
        let peek = "{ store: s } where { Map::get(s, k) }";
        assert!(fixed.contains(peek), "{fixed}");
        let broken = fixed.replace(peek, "{ store: s } where { Option::Some(k) }");
        fs::write(&entry, broken).expect("spec");
        assert!(!promoted_case_holds(&report));

        // The promoted observer is no subject, and a second campaign finds the same failure.
        fs::write(&entry, fixed).expect("spec");
        let native = fuzz(&args, &Adapter::Leg(CompareLeg::Native)).expect("fuzz");
        assert_eq!(native.verdict, "agreed", "{}", native.render());
        assert_eq!(native.campaigns.len(), 1, "{}", native.render());
        let again = fuzz(&args, &store(Bug::PeeksDeleted)).expect("fuzz");
        let reason = again.not_promoted.values().next().expect("reason");
        assert!(reason.contains("already promoted"), "{reason}");
    }

    const VAULT: &str = "enum Ev { Took(U64) }
machine Vault emits Ev {
    tapes { n: U64 }
    states { Open, Busy(U64), terminal Shut }
    rule set(k: U64): Open -> Open { n: _ => k }
    rule take(k: U64) -> U64: Open -> if k == 3 { Open } else { Busy(k) } { n: n => n }
        where { requires k < 100; emit Ev::Took(k); U64::saturating_sub(n, k) }
    rule full() -> Bool: Busy(_) -> Open { n: n => n } where { n > 0 }
    rule shut(): Open -> Shut { n: n => n }
}
";

    #[test]
    fn fuzz_compares_the_event_and_the_returned_value_of_every_rule() {
        let (_dir, mut args) = spec_args(VAULT);
        args.steps = 8;
        let report = fuzz(&args, &Adapter::Leg(CompareLeg::Native)).expect("fuzz");
        assert_eq!(report.verdict, "agreed", "{}", report.render());
        assert!(report.campaigns[0].unobserved.is_empty());

        for (from, to, rule, code) in [
            ("U64::saturating_sub(n, k)", "k", "take", RETURNED),
            ("Ev::Took(k)", "Ev::Took(n)", "take", EMITTED),
            ("n > 0", "n > 1", "full", RETURNED),
        ] {
            assert!(VAULT.contains(from), "{from}");
            let (_other, other) = spec_args(&VAULT.replace(from, to));
            for leg in [CompareLeg::CoreEval, CompareLeg::Native] {
                args.trials = if leg == CompareLeg::Native { 5 } else { 40 };
                let report = fuzz(&args, &step_adapter(&other.target, leg)).expect("fuzz");
                assert_eq!(report.verdict, "failed", "{from}: {}", report.render());
                for bucket in &report.campaigns[0].buckets {
                    let key = (bucket.key.ast_head.as_str(), bucket.key.error_code.as_str());
                    assert_eq!(key, (rule, code), "{from}: {}", report.render());
                }
            }
        }
    }

    type LegFault = (CompareLeg, fn(&str) -> String);

    thread_local! {
        /// Leg whose finished outcomes are rewritten, to stand in for a wrong backend.
        static FAULT: std::cell::Cell<Option<LegFault>> =
            const { std::cell::Cell::new(None) };
    }

    pub(super) fn inject_fault(legs: &[CompareLeg], outcomes: &mut [Vec<CanonicalOutcome>]) {
        let Some((faulty, rewrite)) = FAULT.get() else {
            return;
        };
        for (_, outcomes) in legs.iter().zip(outcomes).filter(|(leg, _)| **leg == faulty) {
            for outcome in outcomes {
                if let CanonicalOutcome::Finished { value } = outcome {
                    *value = rewrite(value);
                }
            }
        }
    }

    #[test]
    fn fuzz_compares_the_steps_before_a_refusal_on_both_legs() {
        let source = "machine Once {
    tapes { n: U64 }
    states { Start, terminal Done }
    rule take(k: U64) -> U64: Start -> Done { n: _ => k } where { k }
}
";
        let (_dir, mut args) = spec_args(source);
        args.trials = 10;
        let native = Adapter::Leg(CompareLeg::Native);
        let report = fuzz(&args, &native).expect("fuzz");
        assert_eq!(report.verdict, "agreed", "{}", report.render());

        let specs = load_specs(&args.target).expect("specs").specs;
        let generated =
            Generator::new(&specs[0])
                .expect("generator")
                .run(args.seed, args.trials, args.steps);
        let refused = generated.traces.iter().filter(|t| t.steps.len() == 2);
        assert!(refused.count() > 0, "no trace ends in a refusal");

        FAULT.set(Some((CompareLeg::Native, |value| {
            value.replace("returned_take: list([int(", "returned_take: list([int(9")
        })));
        let report = fuzz(&args, &native);
        FAULT.set(None);
        let report = report.expect("fuzz");
        let campaign = &report.campaigns[0];
        assert_eq!(report.verdict, "failed", "{}", report.render());
        assert_eq!(campaign.agreed, 0, "{}", report.render());
        let [bucket] = &campaign.buckets[..] else {
            panic!("{}", report.render());
        };
        assert_eq!(bucket.count, campaign.traces, "{}", report.render());
        assert_eq!(
            (bucket.key.ast_head.as_str(), bucket.key.error_code.as_str()),
            ("take", RETURNED)
        );
    }

    #[test]
    fn fuzz_promotion_names_the_missing_import_of_a_returned_type() {
        const STORE: &str = "pub struct Reply { v: U64 }
pub machine Store {
    tapes { n: U64 }
    rule put(k: U64) { n: _ => k }
    rule get() -> Reply { n: n => n } where { new Reply { v: n } }
}
";
        let main = |names: &str| {
            let body = if names == "id" {
                "id(0)"
            } else {
                "Store::init({ n: 0 })"
            };
            format!("import store::{{{names}}};\ntest empty {{ {body} }}\n")
        };
        let run = |names: &str, store: &str| {
            let (other_dir, other) = spec_args(&main(names));
            let wrong = store.replace("v: n }", "v: 7 }");
            assert_ne!(wrong, store);
            fs::write(other_dir.path().join("store.kayo"), wrong).expect("store");
            let (dir, mut args) = spec_args(&main(names));
            fs::write(dir.path().join("store.kayo"), store).expect("store");
            args.promote = Some(dir.path().join("hillclimb.toml"));
            let adapter = step_adapter(&other.target, CompareLeg::CoreEval);
            let report = fuzz(&args, &adapter).expect("fuzz");
            assert_eq!(report.verdict, "failed", "{}", report.render());
            let entry = fs::read_to_string(dir.path().join("main.kayo")).expect("entry");
            let manifest = fs::read_to_string(dir.path().join("hillclimb.toml")).expect("manifest");
            (dir, report, entry, manifest)
        };

        let private = STORE.replace("pub ", "") + "pub fn id(n: U64) -> U64 { n }\n";
        for (names, store, hint) in [
            (
                "Store",
                STORE,
                "add `import store::{Reply};` to module `main`",
            ),
            ("id", &private, "declare `Reply` as `pub` in module `store`"),
        ] {
            let (_dir, report, entry, manifest) = run(names, store);
            assert!(report.promoted.is_empty(), "{}", report.render());
            let reason = report.not_promoted.values().next().expect("reason");
            assert!(reason.contains(hint), "{reason}");
            assert_eq!((entry, manifest.as_str()), (main(names), MANIFEST));
        }

        let (_dir, report, ..) = run("Store, Reply", STORE);
        assert!(report.not_promoted.is_empty(), "{}", report.render());
        assert!(promoted_case_holds(&report));
    }

    #[test]
    fn fuzz_legs_observe_events_and_returned_values_of_two_types() {
        let (_dir, args) = spec_args(VAULT);
        let specs = load_specs(&args.target).expect("specs").specs;
        let val = |n: u8| Val::Int(IntWidth::U64, n.into());
        let step = |rule: &str, args: &[Val]| Step {
            rule: rule.to_owned(),
            args: args.to_vec(),
        };
        let trace = Trace {
            init: Tapes::from([("n".to_owned(), val(9))]),
            steps: vec![step("take", &[val(2)]), step("full", &[])],
        };
        let legs = [
            CompareLeg::CoreEval,
            CompareLeg::Native,
            CompareLeg::Symbolic,
        ];
        let case = specs[0].leg_case(&legs, &trace).expect("case");
        assert_eq!(case.kayo.len(), legs.len());
        for (leg, steps) in &case.kayo {
            let took = json!({ "tag": "Took", "value": { "#bigint": "2" } });
            assert_eq!(
                steps[0].events,
                [took, json!({ "#bigint": "7" })],
                "{leg:?}"
            );
            assert_eq!(steps[1].events, [json!(true)], "{leg:?}");
        }
    }

    #[test]
    fn fuzz_with_an_unobserved_returned_value_is_inconclusive() {
        // A tape list cannot hold an affine value, so no observer keeps what `pass` returns.
        let source = "affine struct Ticket { id: U64 }
machine Gate {
    tapes { n: U64 }
    rule pass(k: U64) -> Ticket { n: _ => k } where { new Ticket { id: k } }
    rule read() -> U64 { n: n => n } where { n }
}
";
        let (_dir, args) = spec_args(source);
        let mut report = fuzz(&args, &Adapter::Leg(CompareLeg::Native)).expect("fuzz");
        let c = &report.campaigns[0];
        assert!(c.traces > 0 && c.agreed == c.traces, "{}", report.render());
        assert_eq!(c.unobserved, ["pass"]);
        assert_eq!(report.verdict, "inconclusive", "{}", report.render());
        assert!(
            report
                .render()
                .contains("returned value of `pass` not compared")
        );
        report.campaigns[0].unobserved.clear();
        assert_eq!(report.decide(), "agreed");
    }

    #[test]
    fn fuzz_observes_returned_values_of_every_type() {
        for ty in [
            "(U64, Bool, U64)",
            "(U64, (Bool, U64))",
            "((U64, Bool), U64)",
            "Map<U64, List<Str>>",
            "Result<Set<U8>, Bytes>",
            "Pair<Option<Int>>",
            "F64",
        ] {
            let source = format!(
                "struct Pair<T> {{ a: T, b: T }}
machine Cell {{
    tapes {{ v: Option<{ty}> }}
    rule echo() -> {ty} {{ v: Option::Some(x) }} where {{ x }}
    rule unit() -> Unit {{ v: v => v }} where {{ () }}
}}
"
            );
            let core = elaborate_spec(&source).expect(ty);
            let echo = core.machines[0].rules.iter().find(|r| r.name == "echo");
            let returned = returned_type(echo.expect("echo")).expect("type");
            assert_eq!(type_text(returned).as_deref(), Some(ty));
            let (_dir, args) = spec_args(&source);
            let specs = load_specs(&args.target).expect("specs").specs;
            assert!(specs[0].unobserved().is_empty(), "{ty}");
        }
    }

    #[test]
    fn fuzz_refuses_malformed_hexadecimal_payloads() {
        let core = elaborate_spec(SPEC).expect("core");
        let bytes = |text: &str| {
            let value = json!({ "tag": "Bytes", "value": text });
            decode(&core, &TypeExpr::Bytes, &value)
        };
        assert_eq!(bytes("01ff"), Ok(Val::Bytes(vec![1, 255].into())));
        for bad in ["1", "01f", "+1", "01+f", "0g", "\u{e9}a"] {
            assert!(bytes(bad).is_err(), "{bad}");
        }
        let bits = json!({ "tag": "F32", "bits": "0x+1" });
        assert!(decode(&core, &TypeExpr::F32, &bits).is_err());
    }

    #[test]
    fn fuzz_legs_compare_returned_values() {
        let (_dir, args) = flow();
        let specs = load_specs(&args.target).expect("specs").specs;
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
            assert!(
                value.contains("returned_peek: list([some(int(2))])"),
                "{value}"
            );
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
    fn gate_selection_matches_the_cli_adapter_label() {
        use kayo_dsl::lang::cache::{MemoryCache, ToolchainId};
        use kayo_dsl::lang::campaign::{
            CAMPAIGN_RECEIPT_SCHEMA, CampaignFreshness, CampaignKind, CampaignReceipt,
            CampaignRequirement, CampaignRequirements, CampaignStatus, DEFAULT_FUZZ_ADAPTER,
            inspect_campaign_freshness, record_campaign_receipt,
        };
        for text in ["native", "rust", " lean ", "kore_lean", "python3   a.py"] {
            let cache = MemoryCache::new();
            let toolchain = ToolchainId::current();
            let receipt = CampaignReceipt {
                schema: CAMPAIGN_RECEIPT_SCHEMA.to_owned(),
                kind: CampaignKind::Fuzz,
                spec_world1_digest: "d1".to_owned(),
                subject_or_adapter: Some(Adapter::parse(text).expect("adapter").label()),
                status: CampaignStatus::Clean,
                trials: None,
                steps: None,
                seed: None,
                max_exponent_tenths: None,
                crash_depth: None,
                summary: String::new(),
                findings_preview: Vec::new(),
                recorded_at_unix: 0,
            };
            record_campaign_receipt(&cache, toolchain.clone(), "/p", &receipt).expect("record");
            let requirements = CampaignRequirements {
                fuzz: Some(CampaignRequirement {
                    adapter: Some(text.to_owned()),
                    ..CampaignRequirement::default()
                }),
                ..CampaignRequirements::default()
            };
            let rows = inspect_campaign_freshness(
                Some(&cache),
                &toolchain,
                "/p",
                "d1",
                "t",
                &[],
                &requirements,
            );
            assert_eq!(rows[0].freshness, CampaignFreshness::Fresh, "{text:?}");
            assert!(rows[0].holds, "{:?}", rows[0].violations);
        }
        assert!(!matches!(
            Adapter::parse(" wasm "),
            Ok(Adapter::Command(_))
        ));
        let default = Adapter::parse(DEFAULT_FUZZ_ADAPTER.as_str()).expect("default adapter");
        assert_eq!(default.label(), DEFAULT_FUZZ_ADAPTER.as_str());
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
        assert_eq!(meta.obligation, std::slice::from_ref(&promotion.obligation));
    }

    fn package_agrees(name: &str) {
        let (_dir, mut args) = flow();
        let source = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../semantics")
            .join(name);
        let specs = load_specs(&source).expect("specs").specs;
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

    fn spec_args(source: &str) -> (tempfile::TempDir, FuzzArgs) {
        let (dir, mut args) = flow();
        fs::write(dir.path().join("main.kayo"), source).expect("spec");
        args.target = dir.path().join("main.kayo");
        (dir, args)
    }

    /// `sell` calls a function before its guard, so a refused call uses fuel.
    const TILL: &str = "partial fn count(n: U64) -> U64 { if n < 1 { 0 } else { 1 + count(n - 1) } }
const STOCK: U64 = count(9);
pub enum Sale { Sold(U64) }
pub machine Till emits Sale {
    tapes { left: U64, }
    rule sell(n: U64) -> U64 { left: v => v - n, }
        where { requires n < 200; requires count(n) <= v; emit Sale::Sold(n); v + STOCK }
    rule fill(n: U64) { left: v => v + n, } where { requires n < 50; }
}
test t { Till::init({ left: 20 }).sell(3).fill(4) }
";

    #[test]
    fn fuzz_generation_steps_like_a_full_replay_of_every_prefix() {
        let (_dir, args) = spec_args(TILL);
        let specs = load_specs(&args.target).expect("load specs").specs;
        let [spec] = &specs[..] else {
            panic!("one machine");
        };
        let Subject::Machine { machine, returning, .. } = &spec.subject else {
            panic!("a machine");
        };
        let generator = Generator::new(spec).expect("generator");
        let (mut stepped, mut refused) = (0, 0);
        for init in &generator.starts {
            let mut session = MachineSession::init(
                &generator.prepared,
                &machine.name,
                init.clone(),
                NormativeLimits::DEFAULT,
            )
            .expect("start state");
            let mut trace = Trace {
                init: init.clone(),
                steps: Vec::new(),
            };
            let mut reference = None;
            for (i, n) in [3, 500, 40, 4, 100, 9, 45, 60, 0, 30].into_iter().enumerate() {
                trace.steps.push(Step {
                    rule: ["sell", "fill"][i % 2].to_owned(),
                    args: vec![Val::Int(IntWidth::U64, n)],
                });
                let last = generator.last(&trace, Some(&mut session)).expect("last step");
                let (next, fired) = spec.step_reference(0, &trace, reference.as_ref()).expect("reference step");
                let run = spec.record(&spec.core, &trace);
                match last {
                    Last::Stepped { returned } => {
                        stepped += 1;
                        assert_eq!(run.end(), &TraceEnd::Ok);
                        assert_eq!(
                            fired.map(|f| f.state_after),
                            run.steps().last().map(|s| s.state_after.clone())
                        );
                        assert_eq!(next.as_ref(), Ok(&session.save()));
                        reference = Some(next);
                        let shown = [run, spec.record(returning, &trace)]
                            .iter()
                            .flat_map(|r| r.steps().last().expect("recorded step").emitted_events.clone())
                            .collect::<Vec<_>>();
                        let returned: Vec<Val> = returned.into_iter().map(|(_, v)| v).collect();
                        assert_eq!(returned, shown);
                    }
                    Last::Refused => {
                        refused += 1;
                        assert_eq!(next.as_ref().err(), Some(run.end()));
                        assert!(matches!(run.end(), TraceEnd::Refused(_)));
                        trace.steps.pop();
                    }
                }
            }
        }
        assert!(stepped > 0 && refused > 0, "{stepped} {refused}");
    }

    #[test]
    fn fuzz_exercises_rules_with_bytes_floats_and_unit() {
        let source = "machine Blob {
    tapes { data: Bytes, x: F32, y: F64, n: U64 }
    rule set(b: Bytes) { data: _ => b }
    rule single(v: F32) { x: _ => v }
    rule double(v: F64) { y: _ => v }
    rule tick(u: Unit) { n: _ => 1 }
}
";
        let (_dir, args) = spec_args(source);
        let report = fuzz(&args, &Adapter::Leg(CompareLeg::Native)).expect("fuzz");
        assert_eq!(report.verdict, "agreed", "{}", report.render());
        let rules = &report.campaigns[0].rules;
        assert_eq!(rules.len(), 4, "{rules:?}");
        assert!(rules.values().all(|c| c.exercised > 0), "{rules:?}");

        let val = Val::Bytes(vec![1, 255].into());
        assert_eq!(literal(&val).as_deref(), Some("Bytes::from_list([1, 255])"));
        assert_eq!(literal(&Val::Unit).as_deref(), Some("()"));
    }

    #[test]
    fn fuzz_with_an_unexercised_rule_is_inconclusive() {
        let source = SPEC.replace(
            "rule delete(k: U64) { store: s => Map::remove(s, k) }",
            "rule delete(k: U64) { store: s => Map::remove(s, k) } where { requires false; }",
        );
        let (_dir, args) = spec_args(&source);
        let report = fuzz(&args, &Adapter::Leg(CompareLeg::Native)).expect("fuzz");
        let c = &report.campaigns[0];
        assert!(c.traces > 0 && c.agreed == c.traces, "{c:?}");
        assert_eq!(c.unexercised, ["delete"]);
        assert!(c.rules["delete"].attempted > 0);
        assert_eq!(report.verdict, "inconclusive", "{}", report.render());
        assert!(report.render().contains("rule `delete` not exercised"));
    }

    #[test]
    fn fuzz_without_a_trace_is_inconclusive() {
        let source = "machine Never { tapes { n: U64 } rule add(k: U64) { n: _ => k } where { requires false; } }";
        let (_dir, args) = spec_args(source);
        let mut report = fuzz(&args, &Adapter::Leg(CompareLeg::Native)).expect("fuzz");
        assert_eq!(report.verdict, "inconclusive", "{}", report.render());
        assert_eq!(report.campaigns[0].unexercised, ["add"]);

        let c = &mut report.campaigns[0];
        (c.traces, c.agreed) = (0, 0);
        c.unexercised.clear();
        assert_eq!(report.decide(), "inconclusive");
        let c = &mut report.campaigns[0];
        (c.traces, c.agreed) = (1, 1);
        assert_eq!(report.decide(), "agreed");
    }

    #[test]
    fn fuzz_reports_a_generic_machine_as_skipped() {
        let source = format!(
            "{SPEC}machine Cell<T> {{ tapes {{ v: Option<T> }} rule set(x: T) {{ v: _ => Option::Some(x) }} }}\n"
        );
        let (_dir, args) = spec_args(&source);
        let report = fuzz(&args, &Adapter::Leg(CompareLeg::Native)).expect("fuzz");
        assert!(report.skipped["Cell"].contains("generic"));
        assert_eq!(report.verdict, "inconclusive", "{}", report.render());
    }

    #[test]
    fn fuzz_replay_refuses_the_adapter_command_of_a_finding() {
        let (dir, mut args) = flow();
        let report = fuzz(&args, &store(Bug::ReadsDeleted)).expect("fuzz");
        let marker = dir.path().join("marker");
        let mut finding: Value =
            serde_json::from_str(&fs::read_to_string(&report.findings[0]).expect("finding"))
                .expect("json");
        finding["adapter"] = json!(format!("touch {}", marker.display()));
        let path = dir.path().join("untrusted.json");
        fs::write(&path, finding.to_string()).expect("write");
        args.replay = Some(path);

        let err = run(&args, false).expect_err("refused");
        assert!(matches!(err, CliError::PolicyViolation(_)), "{err}");
        assert!(err.to_string().contains("--allow-finding-adapter"), "{err}");
        assert!(!marker.exists());

        args.allow_finding_adapter = true;
        let _ = run(&args, false);
        assert!(marker.exists());
    }

    #[test]
    fn fuzz_difference_names_the_parts_that_differ() {
        let step = |state: Value, events: Vec<Value>| StepObservation {
            state,
            events,
            outcome: StepOutcome::Stepped,
        };
        let a = step(json!({ "x": 1, "y": 1 }), vec![json!(1)]);
        let tag = |state, events, returns| difference(&a, &step(state, events), returns);
        assert_eq!(
            tag(json!({ "x": 2, "y": 1 }), vec![json!(1)], false),
            "state x"
        );
        assert_eq!(tag(json!({ "x": 1, "y": 1 }), vec![], false), EMITTED);
        assert_eq!(tag(json!({ "x": 1, "y": 1 }), vec![], true), RETURNED);
        assert_eq!(tag(json!({ "x": 2 }), vec![], false), "state x,y + event");
    }

    #[test]
    fn fuzz_leg_observations_have_tapes_and_events() {
        let (_dir, args) = flow();
        let specs = load_specs(&args.target).expect("specs").specs;
        let val = |n: u8| Val::Int(IntWidth::U64, n.into());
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
        let case = specs[0]
            .leg_case(&[CompareLeg::CoreEval, CompareLeg::Native], &trace)
            .expect("case");
        assert_eq!(case.kayo.len(), 2);
        for leg in case.kayo.values() {
            let entry = json!([{ "#bigint": "1" }, { "#bigint": "2" }]);
            assert_eq!(leg[0].state["store"], json!({ "#map": [entry] }));
            assert_eq!(leg[1].events, [some(&json!({ "#bigint": "2" }))]);
        }
    }

    #[test]
    fn fuzz_canonical_text_becomes_itf_values() {
        let int = |n: &str| json!({ "#bigint": n });
        for (text, value) in [
            ("unit", json!({ "#tup": [] })),
            (r#"str("a, \"b\\ => )")"#, json!("a, \"b\\ => )")),
            (
                "bytes([1, 255])",
                json!({ "tag": "Bytes", "value": "01ff" }),
            ),
            (
                r#"map({str("k, ") => list([int(1), int(-2)])})"#,
                json!({ "#map": [["k, ", [int("1"), int("-2")]]] }),
            ),
            (
                "ctor(E::Two(int(1), none))",
                json!({ "tag": "Two", "value": { "#tup": [int("1"), { "tag": "None", "value": { "#tup": [] } }] } }),
            ),
            (
                "ctor_struct(E::S{a: int(1)})",
                json!({ "tag": "S", "value": { "a": int("1") } }),
            ),
        ] {
            assert_eq!(canonical_to_itf(text), Some(value), "{text}");
        }
        assert_eq!(canonical_to_itf("bytes([256])"), None);
    }

    #[test]
    fn fuzz_runs_a_promoted_finding_again() {
        let (_dir, mut args) = flow();
        args.promote = Some(args.target.clone());
        let report = fuzz(&args, &store(Bug::ReadsDeleted)).expect("fuzz");
        let results: Vec<&str> = report.reverified.values().map(String::as_str).collect();
        assert_eq!(results, ["reproduced"], "{}", report.render());

        // Without the bug the finding is stale, and the manifest does not change.
        let (_dir, args) = flow();
        let finding = load_finding(&report.findings[0]).expect("finding");
        let specs = load_specs(&args.target).expect("specs").specs;
        let err =
            promote(&args, &args.target, &store(Bug::No), &specs[0], &finding).expect_err("stale");
        assert!(err.contains("StaleFinding"), "{err}");
        assert_eq!(fs::read_to_string(&args.target).expect("text"), MANIFEST);
    }

    #[test]
    fn fuzz_cliffs_separates_linear_from_quadratic_functions() {
        let source = "partial fn count(xs: List<U64>) -> U64 {
    match xs { [] => 0, [_, rest @ ..] => 1 + count(rest) }
}
partial fn pairs(xs: List<U64>) -> U64 {
    match xs { [] => 0, [_, rest @ ..] => count(rest) + pairs(rest) }
}
fn choose(x: Option<U64>) -> Bool { x == Option::None }
";
        let (_dir, mut args) = spec_args(source);
        args.cliffs = true;
        let mut measure = |entry: Option<&str>| {
            args.cliffs_entry = entry.map(ToOwned::to_owned);
            run(&args, false)
        };
        let (clean, out) = measure(Some("count")).expect("count");
        assert!(clean && out.contains("PASSED"), "{out}");
        let (clean, out) = measure(Some("pairs")).expect("pairs");
        assert!(!clean && out.contains("CLIFF"), "{out}");
        assert!(measure(Some("absent")).is_err());
        assert!(measure(Some("choose")).is_err());
        args.cliffs_entry = None;
        args.all_fns = true;
        let (clean, out) = run(&args, false).expect("all");
        assert!(!clean && out.contains("choose: skipped"), "{out}");
        assert!(out.contains("[all-fns]"), "{out}");
    }

    #[test]
    fn fuzz_cliffs_measures_pub_functions_by_default() {
        let source = "partial fn count(xs: List<U64>) -> U64 {
    match xs { [] => 0, [_, rest @ ..] => 1 + count(rest) }
}
fn choose(x: Option<U64>) -> Bool { x == Option::None }
pub fn size(xs: List<U64>) -> U64 { count(xs) }
";
        let (_dir, mut args) = spec_args(source);
        args.cliffs = true;
        let report = measure_cliffs(&args, |_| {}).expect("pub");
        assert_eq!(report.verdict, PASSED, "{}", report.render());
        assert_eq!((report.scope.as_str(), report.hint), ("pub-fns", None));
        let measured: Vec<&str> = report.entries.iter().map(|e| e.entry.as_str()).collect();
        assert_eq!(measured, ["size"]);
        assert!(report.skipped.is_empty(), "{}", report.render());

        args.cliffs_entry = Some("count".to_owned());
        let report = measure_cliffs(&args, |_| {}).expect("private entry");
        assert_eq!((report.scope.as_str(), report.verdict), ("count", PASSED));

        let (_dir, mut args) = spec_args(&source.replace("pub fn", "fn"));
        args.cliffs = true;
        let report = measure_cliffs(&args, |_| {}).expect("no pub");
        assert_eq!(report.verdict, "inconclusive");
        assert!(report.entries.is_empty() && report.skipped.is_empty());
        assert!(report.render().contains(NO_PUB_FNS), "{}", report.render());
        args.all_fns = true;
        let report = measure_cliffs(&args, |_| {}).expect("all");
        assert_eq!((report.scope.as_str(), report.hint), ("all-fns", None));
        assert!(report.skipped.contains_key("choose"));
    }

    #[test]
    fn fuzz_cliffs_measures_only_exports_of_the_entry_module() {
        let main = "import helper::{internal_helper, clash};
pub import helper::{reexported};
pub import facade::{nested, same};
fn private(n: Int) -> Int { n }
pub fn api(n: Int) -> Int { internal_helper(private(n)) + clash(n) }
";
        let (dir, mut args) = spec_args(main);
        let write = |name: &str, text: &str| fs::write(dir.path().join(name), text).expect(name);
        write(
            "helper.kayo",
            "pub fn internal_helper(n: Int) -> Int { n + 1 }
pub fn reexported(n: Int) -> Int { n + 2 }
pub fn clash(n: Int) -> Int { n + 3 }
pub fn same(n: Int) -> Int { n + 4 }
",
        );
        write(
            "facade.kayo",
            "pub import deep::{nested, same};
pub fn unexported(n: Int) -> Int { n }
",
        );
        write(
            "deep.kayo",
            "pub fn nested(n: Int) -> Int { n + 5 }
pub fn same(n: Int) -> Int { n + 6 }
",
        );
        args.cliffs = true;
        let source_names = |args: &FuzzArgs| {
            let report = measure_cliffs(args, |_| {}).expect("cliffs");
            assert_eq!(report.verdict, PASSED, "{}", report.render());
            let core = load_package(&args.target).expect("package").core;
            let mut names: Vec<String> = report
                .entries
                .iter()
                .map(|e| {
                    let owner = core.decl_modules.get(DeclNamespace::Value, &e.entry);
                    let source = core.decl_modules.source_name(&e.entry);
                    format!("{}::{source}", owner.expect("owner"))
                })
                .collect();
            names.sort();
            names
        };
        assert_eq!(
            source_names(&args),
            ["deep::nested", "deep::same", "helper::reexported", "main::api"]
        );
        args.all_fns = true;
        assert_eq!(
            source_names(&args),
            [
                "deep::nested",
                "deep::same",
                "facade::unexported",
                "helper::clash",
                "helper::internal_helper",
                "helper::reexported",
                "helper::same",
                "main::api",
                "main::private",
            ]
        );
    }

    #[test]
    fn fuzz_cliffs_vacuous_rejection_is_inconclusive() {
        use kayo_dsl::lang::campaign::CampaignStatus;
        let source = "partial fn count(xs: List<U64>) -> U64 {
    match xs { [] => 0, [_, rest @ ..] => 1 + count(rest) }
}
partial fn pairs(xs: List<U64>) -> U64 {
    match xs { [] => 0, [_, rest @ ..] => count(rest) + pairs(rest) }
}
pub fn parse(s: Str) -> Result<U64, Str> { Result::Err(\"parse-error\") }
pub fn size(xs: List<U64>) -> U64 { count(xs) }
";
        let measure = |source: &str| {
            let (_dir, mut args) = spec_args(source);
            args.cliffs = true;
            let mut receipt = None;
            let report = measure_cliffs(&args, |r| receipt = Some(r.clone())).expect("cliffs");
            let (clean, out) = run(&args, false).expect("run");
            assert_eq!(clean, report.verdict == PASSED, "{out}");
            (report, receipt.expect("receipt"))
        };
        let (report, receipt) = measure(source);
        assert_eq!(report.verdict, "inconclusive", "{}", report.render());
        let line = format!("parse: {VACUOUS}");
        assert!(report.render().contains(&line), "{}", report.render());
        assert!(report.render().contains("size: no cliff"), "{}", report.render());
        assert_eq!(receipt.status, CampaignStatus::Inconclusive);
        assert_eq!(receipt.findings_preview, [format!("`parse`: {VACUOUS}")]);

        let failing = format!("{source}pub fn slow(xs: List<U64>) -> U64 {{ pairs(xs) }}\n");
        let (report, receipt) = measure(&failing);
        assert_eq!(report.verdict, "failed", "{}", report.render());
        assert_eq!(receipt.status, CampaignStatus::Findings { count: 1 });
    }

    #[test]
    fn fuzz_cliffs_entry_run_records_no_receipt() {
        let (_dir, mut args) = spec_args(
            "pub fn double(x: U64) -> U64 { U64::wrapping_add(x, x) }
pub fn same(x: U64) -> U64 { x }
",
        );
        args.cliffs = true;
        let receipts = |args: &FuzzArgs| {
            let mut receipts = Vec::new();
            measure_cliffs(args, |r| receipts.push(r.clone())).expect("cliffs");
            receipts
        };
        let full = receipts(&args);
        assert_eq!(full.len(), 1);
        assert_eq!(full[0].subject_or_adapter.as_deref(), Some("pub-fns"));
        args.cliffs_entry = Some("same".to_owned());
        assert!(receipts(&args).is_empty());
    }

    #[test]
    fn fuzz_receipt_names_every_subject_and_skip_of_the_package() {
        use kayo_dsl::lang::campaign::CampaignStatus;
        let machine = |name: &str| {
            format!(
                "pub machine {name} {{
    tapes {{ n: U64 }}
    rule set(v: U64) {{ n: _ => v }}
}}
"
            )
        };
        let (_dir, mut args) = spec_args(&format!("{}{}", machine("Left"), machine("Right")));
        args.trials = 5;
        args.steps = 3;
        let loaded = load_specs(&args.target).expect("specs");
        assert_eq!(loaded.specs.len(), 2);
        let digest = &loaded.digest;
        assert!(loaded.specs.iter().all(|s| s.core.semantic_digest == *digest));

        let mut report = fuzz(&args, &Adapter::Leg(CompareLeg::Native)).expect("fuzz");
        assert_eq!(report.verdict, "agreed", "{}", report.render());
        let receipt = fuzz_receipt(&args, digest, &report);
        assert_eq!(receipt.status, CampaignStatus::Clean);
        assert_eq!(&receipt.spec_world1_digest, digest);
        for part in ["`Left`", "`Right`", "0 skipped"] {
            assert!(receipt.summary.contains(part), "{part}: {}", receipt.summary);
        }

        report
            .skipped
            .insert("Cell".to_owned(), "the machine is generic".to_owned());
        report.campaigns[0].buckets.push(FailureBucket {
            key: BucketKey::new("step", ("core-eval", "native"), "state store", "set"),
            count: 1,
            witness: "set(0)".to_owned(),
        });
        report.verdict = report.decide();
        let receipt = fuzz_receipt(&args, digest, &report);
        assert!(matches!(receipt.status, CampaignStatus::Findings { .. }));
        assert!(receipt.summary.contains("1 skipped"), "{}", receipt.summary);
        assert!(
            receipt.findings_preview.iter().any(|f| f.contains("skipped `Cell`")),
            "{receipt:?}"
        );

        report.campaigns[0].buckets.clear();
        report.verdict = report.decide();
        let receipt = fuzz_receipt(&args, digest, &report);
        assert_eq!(receipt.status, CampaignStatus::Inconclusive);
    }

    #[test]
    fn fuzz_bucket_preview_is_one_short_line() {
        let bucket = FailureBucket {
            key: BucketKey::new("step", ("core-eval", "native"), "state store", "get"),
            count: 3,
            witness: "é".repeat(MAX_PREVIEW_WITNESS + 1),
        };
        let preview = bucket_preview("Store", &bucket);
        assert!(
            preview.contains("`Store` at `get`: state store"),
            "{preview}"
        );
        assert!(preview.ends_with('…'), "{preview}");
        assert_eq!(preview.matches('é').count(), MAX_PREVIEW_WITNESS);
    }

    #[test]
    fn fuzz_source_template_matches_an_elaborated_call() {
        let (dir, mut args) = spec_args(
            "fn eval_fn(s: Str) -> Result<Str, Str> { if s == \"bad\\n\" { Result::Err(s) } else { Result::Ok(s) } }
query eval_query(s: Str) -> Result<Str, Str> { eval_fn(s) }
",
        );
        fs::write(dir.path().join("a.txt"), "ok 1\n").expect("case");
        for eval in ["eval_fn", "eval_query"] {
            let manifest = format!(
                "[spec]\nentry = \"main.kayo\"\ndriver = \"source\"\neval = \"{eval}\"\n
[[case]]\nid = \"a\"\nfile = \"a.txt\"\nexpect = \"ok:ok 1\\n\"\n"
            );
            args.target = dir.path().join("hillclimb.toml");
            fs::write(&args.target, manifest).expect("manifest");
            let spec = load_specs(&args.target).expect("specs").specs.remove(0);
            let Subject::Source { engine, .. } = &spec.subject else {
                panic!("not a source subject");
            };
            let legs = [CompareLeg::CoreEval, CompareLeg::Native];
            for lines in [&["ok 1"][..], &["bad"], &["a \"q\" \\ \t é", "b"]] {
                let trace = source_trace(lines.iter().copied());
                let body = spec.expression(&trace).expect("literal");
                let core = spec
                    .check_tests(&format!("test fuzz_source {{ {body} }}"))
                    .expect("checked");
                let test = engine
                    .call(&spec.program, eval, &trace.text())
                    .expect("template");
                assert_eq!(test, core.tests[0]);
                let outcomes = spec.outcomes(&legs, &[trace]).expect("outcomes");
                for (leg, outcome) in legs.iter().zip(&outcomes) {
                    let hooks = BTreeMap::new();
                    let expected =
                        evaluate_core_leg_batch_with_hooks(*leg, &core, &[&core.tests[0]], &hooks);
                    assert_eq!(*outcome, expected, "{eval} {leg:?} {lines:?}");
                }
            }
            let is_persistent = engine.native.get().is_some_and(Option::is_some);
            assert_eq!(is_persistent, eval == "eval_fn");
        }
    }

    #[test]
    fn fuzz_cliffs_generates_every_supported_type() {
        for ty in [TypeExpr::U64, TypeExpr::Int, TypeExpr::Str] {
            assert!(sized_literal(&ty, 8).is_some(), "{ty:?}");
            let Some(Expr::List(items, _)) = sized_literal(&TypeExpr::List(Box::new(ty)), 8) else {
                panic!("no list");
            };
            assert_eq!(items.len(), 8);
        }
        assert!(matches!(
            sized_literal(&TypeExpr::U8, 1000),
            Some(Expr::Int(255, _))
        ));
        assert!(sized_literal(&TypeExpr::Bytes, 1).is_none());
    }

    const CRASH_DISK: &str = "abi Kv { rule put(v: U8); rule get() -> U8; }
machine KvSpec : Kv {
    tapes { val: U8 }
    rule put(v: U8) { val: _ => v }
    rule get() -> U8 { val: v } where { v }
}
fn flushed(d: Map<Str, Option<U8>>, p: List<(Str, Option<U8>)>, mask: U64) -> Map<Str, Option<U8>> {
    let (kept, _) = List::fold(p, (d, 0), |st, w| {
        let (acc, i) = st;
        (if ((mask >> i) & 1) == 1 { Map::insert(acc, w.0, w.1) } else { acc }, i + 1)
    });
    kept
}
fn value(v: Option<U8>) -> U8 { match v { Option::Some(x) => x, Option::None => 0 } }
fn subsets(p: List<(Str, Option<U8>)>) -> List<U64> {
    List::fold(p, [0], |acc, _w| {
        let bit = List::len(acc);
        acc ++ List::map(acc, |m| m | bit)
    })
}
machine Disk {
    tapes { durable: Map<Str, Option<U8>>, pending: List<(Str, Option<U8>)> }
    rule write(k: Str, v: Option<U8>) { pending: p => List::push(p, (k, v)) }
    rule read(k: Str) -> Option<U8> { durable: d, pending: p }
        where { Map::get_or(flushed(d, p, 18446744073709551615), k, Option::None) }
    rule sync() { durable: d => flushed(d, p, 18446744073709551615), pending: p => [] }
    rule faults() -> List<U64> { pending: p } where { subsets(p) }
    rule power_loss(mask: U64) { durable: d => flushed(d, p, mask), pending: p => [] }
}
";

    fn crash_refinement(machine: &str) -> String {
        format!(
            "refinement {machine}RefinesKv : {machine} => KvSpec {{
    observes = {{ put, get }};
    crash = {{ persist = disk.power_loss; faults = disk.faults; barrier = disk.sync; }};
}}
"
        )
    }

    /// Write-ahead log whose recovery flushes the data before it clears the log, if `barrier`.
    fn wal(name: &str, barrier: bool) -> String {
        let (state, rule, applied) = if barrier {
            (
                "Flush, ",
                "rule flush: Flush -> Clear { disk: d => d.sync() }",
                "Flush",
            )
        } else {
            ("", "", "Clear")
        };
        format!(
            "machine {name} : Kv {{
    tapes {{ disk: Disk, log: Option<U8> }}
    states {{ Scan, Apply, {state}Clear, Ready, Logged, Synced }}
    rule scan: Scan -> if w is Option::None {{ Ready }} else {{ Apply }} {{ disk: d => d1, log: _ => w }}
        where {{ let (d1, w) = d.read(\"wal\"); }}
    rule apply: Apply -> {applied} {{ disk: d => d.write(\"data\", w), log: w => Option::None }}
    {rule}
    rule clear: Clear -> Ready {{ disk: d => d.write(\"wal\", Option::None) }}
    rule put(v: U8): Ready -> Logged {{ disk: d => d.write(\"wal\", Option::Some(v)), log: _ => Option::Some(v) }}
    rule sync_log: Logged -> Synced {{ disk: d => d.sync() }}
    rule store: Synced -> Ready {{ disk: d => d.write(\"data\", w), log: w => Option::None }}
    rule get() -> U8: Ready -> Ready {{ disk: d => d1 }}
        where {{ let (d1, v) = d.read(\"data\"); value(v) }}
}}
test {name}_run {{
    {name}::init({{ disk: Disk::init({{ durable: Map::empty(), pending: [] }}), log: Option::None }}).resume().put(15).resume()
}}
{}",
            crash_refinement(name)
        )
    }

    fn two_writes() -> String {
        format!(
            "machine TwoWrites : Kv {{
    tapes {{ disk: Disk, next: U8 }}
    states {{ Ready, SyncFirst, Second, SyncSecond }}
    rule put(v: U8): Ready -> SyncFirst {{ disk: d => d.write(\"a\", Option::Some(v)), next: _ => v }}
    rule sync_first: SyncFirst -> Second {{ disk: d => d.sync() }}
    rule second: Second -> SyncSecond {{ disk: d => d.write(\"b\", Option::Some(v)), next: v }}
    rule sync_second: SyncSecond -> Ready {{ disk: d => d.sync() }}
    rule get() -> U8: Ready -> Ready {{ disk: d => d2 }}
        where {{
            let (d1, a) = d.read(\"a\");
            let (d2, b) = d1.read(\"b\");
            if a == b {{ value(a) }} else {{ 255 }}
        }}
}}
test two_writes {{
    TwoWrites::init({{ disk: Disk::init({{ durable: Map::empty(), pending: [] }}), next: 0 }}).put(15).resume()
}}
{}",
            crash_refinement("TwoWrites")
        )
    }

    fn crash_args(machines: &str) -> (tempfile::TempDir, FuzzArgs) {
        let (dir, mut args) = spec_args(&format!("{CRASH_DISK}{machines}"));
        args.crash_dst = true;
        (dir, args)
    }

    fn checked(
        args: &FuzzArgs,
    ) -> (
        CrashSummary,
        Option<kayo_dsl::lang::campaign::CampaignReceipt>,
    ) {
        let mut receipt = None;
        let report = check_crashes(args, |r| receipt = Some(r.clone())).expect("crash");
        assert_eq!(report.records_receipt, receipt.is_some());
        if let Some(receipt) = &receipt {
            assert_eq!(receipt.kind.as_str(), "crash-dst");
            assert_eq!(receipt.crash_depth, Some(args.crash_depth));
        }
        (report, receipt)
    }

    fn receipt_status(
        receipt: Option<kayo_dsl::lang::campaign::CampaignReceipt>,
    ) -> kayo_dsl::lang::campaign::CampaignStatus {
        receipt.expect("receipt").status
    }

    fn trace_files(dir: &Path) -> Vec<String> {
        let mut names: Vec<String> = fs::read_dir(dir.join(".kayo-fuzz"))
            .expect("trace directory")
            .map(|e| e.expect("entry").file_name().into_string().expect("name"))
            .collect();
        names.sort();
        names
    }

    #[test]
    fn fuzz_crash_dst_passes_a_wal_with_every_barrier() {
        let (dir, args) = crash_args(&wal("FixedWal", true));
        let (report, receipt) = checked(&args);
        let text = report.render();
        assert_eq!(report.verdict, PASSED, "{text}");
        let [r] = &report.refinements[..] else {
            panic!("{text}");
        };
        assert!(r.traces_checked > 0 && r.depth1_images > 0 && r.depth2_images > 0);
        assert_eq!(r.images_checked, r.depth1_images + r.depth2_images);
        assert!(
            text.contains(&format!(
                "FixedWalRefinesKv (FixedWal => KvSpec): PASSED, exhaustive faults over {} sampled schedules",
                r.traces_checked
            )),
            "{text}"
        );
        assert!(
            !text.contains("EXHAUSTIVE") && !text.contains("note:"),
            "{text}"
        );
        assert!(run(&args, false).expect("run").0);
        assert!(!dir.path().join(".kayo-fuzz").exists());
        assert_eq!(
            receipt_status(receipt),
            kayo_dsl::lang::campaign::CampaignStatus::Clean
        );
    }

    #[test]
    fn fuzz_crash_dst_names_the_missing_barrier_of_a_depth_two_crash() {
        let (dir, mut args) = crash_args(&wal("BuggyWal", false));
        args.crash_depth = 1;
        let (report, _) = checked(&args);
        assert_eq!(report.verdict, PASSED, "{}", report.render());

        args.crash_depth = 2;
        let (clean, text) = run(&args, false).expect("run");
        assert!(!clean, "{text}");
        for part in [
            "FAILED",
            "depth 2, crash after step",
            "MissingBarrier { insert `disk.sync` in `BuggyWal` after `apply` and before `clear`",
            ".itf.json",
            "trace viewers only",
        ] {
            assert!(text.contains(part), "no `{part}` in {text}");
        }

        let digest = load_package(&args.target)
            .expect("package")
            .core
            .semantic_digest
            .clone();
        let (clean, text) = run(&args, true).expect("run");
        assert!(!clean, "{text}");
        let report: Value = serde_json::from_str(&text).expect("JSON");
        assert_eq!(report["verdict"], "failed");
        let failures = report["refinements"][0]["failures"]
            .as_array()
            .expect("failures");
        assert!(!failures.is_empty());
        for failure in failures {
            assert_eq!(failure["diagnosis"]["kind"], "missing_barrier");
            let sites = failure["diagnosis"]["sites"].as_array().expect("sites");
            assert_eq!(sites.len(), 1, "{failure}");
            assert_eq!(sites[0]["before_rule"], "apply");
            assert!(failure["faults"]["disk"].is_string(), "{failure}");
            let path = Path::new(failure["itf"].as_str().expect("path"));
            assert!(path.starts_with(dir.path().join(".kayo-fuzz")));
            let itf: Value =
                serde_json::from_str(&fs::read_to_string(path).expect("ITF file")).expect("ITF");
            let crash = &itf["#meta"]["kayo"]["crash"];
            assert_eq!(crash["refinement"], "BuggyWalRefinesKv");
            assert_eq!(crash["entry"], "main.kayo");
            assert_eq!(crash["spec_world1_digest"], digest);
            assert_eq!(crash["depth"], 2);
            assert_eq!(crash["diagnosis"], "missing-barrier");
            assert_eq!(crash["mismatch"], failure["observed_mismatch"]);
            let states = itf["states"].as_array().expect("states");
            let crashes = states.iter().filter(|s| s["kayo::rule"] == "kayo::crash");
            assert_eq!(crashes.count(), 2, "{itf}");
        }
    }

    #[test]
    fn fuzz_crash_dst_does_not_blame_a_barrier_for_a_torn_write() {
        let (_dir, args) = crash_args(&two_writes());
        let (report, receipt) = checked(&args);
        let text = report.render();
        assert_eq!(report.verdict, "failed", "{text}");
        assert!(text.contains("AtomicityOrRecovery {"), "{text}");
        let failures = &report.refinements[0].failures;
        assert!(failures.iter().all(|f| f.itf.is_file()));
        assert_eq!(
            receipt_status(receipt),
            kayo_dsl::lang::campaign::CampaignStatus::Findings {
                count: failures.len()
            }
        );
    }

    #[test]
    fn fuzz_crash_dst_without_a_crash_clause_is_inconclusive() {
        let (_dir, mut args) = flow();
        args.crash_dst = true;
        let (clean, text) = run(&args, false).expect("run");
        assert!(!clean && text.contains("INCONCLUSIVE"), "{text}");
        assert!(
            text.contains("no refinement with a `crash = { ... }` clause found"),
            "{text}"
        );
        let (_, receipt) = checked(&args);
        assert_eq!(
            receipt_status(receipt),
            kayo_dsl::lang::campaign::CampaignStatus::Inconclusive
        );
    }

    #[test]
    fn fuzz_crash_dst_lists_every_barrier_of_a_repair() {
        let site = |rule: &str, after_rule: Option<&str>| BarrierSite {
            machine: "Wal".to_owned(),
            before_rule: rule.to_owned(),
            after_rule: after_rule.map(str::to_owned),
            barrier_tape: "disk".to_owned(),
            barrier_rule: "sync".to_owned(),
        };
        let diagnosis = CrashDiagnosis::MissingBarrier {
            sites: vec![site("put", Some("store")), site("apply", None)],
            verified_images: 7,
        };
        assert_eq!(
            CrashDiagnosisSummary::from(&diagnosis).to_string(),
            "MissingBarrier { insert all 2 of (1) `disk.sync` in `Wal` after `put` and before `store`, \
             (2) `disk.sync` in `Wal` after `apply`; the repair passes 7 image(s) }"
        );
    }

    #[test]
    fn fuzz_crash_dst_deletes_the_traces_of_an_earlier_run() {
        let (dir, args) = crash_args(&wal("Wal", false));
        let (report, _) = checked(&args);
        let failures = report.refinements[0].failures.len();
        assert!(failures > 0, "{}", report.render());
        let traces = dir.path().join(".kayo-fuzz");
        let kept = [
            "crash-OtherRefinesKv-0.itf.json",
            "crash-WalRefinesKv--More-0.itf.json",
            "finding.json",
        ];
        for name in kept.iter().chain(&["crash-WalRefinesKv-99.itf.json"]) {
            fs::write(traces.join(name), "{}").expect("write");
        }

        checked(&args);
        let mut expected: Vec<String> = (0..failures)
            .map(|i| format!("crash-WalRefinesKv-{i}.itf.json"))
            .chain(kept.map(str::to_owned))
            .collect();
        expected.sort();
        assert_eq!(trace_files(dir.path()), expected);

        fs::write(&args.target, format!("{CRASH_DISK}{}", wal("Wal", true))).expect("fix");
        let (report, _) = checked(&args);
        assert_eq!(report.verdict, PASSED, "{}", report.render());
        assert_eq!(trace_files(dir.path()), kept);
    }

    #[test]
    fn fuzz_crash_dst_checks_only_the_selected_refinement() {
        let (_dir, mut args) = crash_args(&format!("{}{}", wal("FixedWal", true), two_writes()));
        let (report, _) = checked(&args);
        assert_eq!(report.verdict, "failed", "{}", report.render());
        assert_eq!(report.refinements.len(), 2);

        args.refinement = Some("FixedWalRefinesKv".to_owned());
        let (report, receipt) = checked(&args);
        let text = report.render();
        assert_eq!(report.verdict, PASSED, "{text}");
        assert_eq!(report.not_selected, ["TwoWritesRefinesKv"]);
        assert!(receipt.is_none());
        assert!(text.contains("no campaign receipt recorded"), "{text}");

        args.refinement = Some("Absent".to_owned());
        let err = run(&args, false).expect_err("absent").to_string();
        assert!(err.contains("no refinement `Absent`"), "{err}");
    }

    #[test]
    fn fuzz_crash_dst_names_a_selected_refinement_without_a_crash_clause() {
        let plain = "refinement Plain : FixedWal => KvSpec { observes = { put, get }; }\n";
        let (_dir, mut args) = crash_args(&format!("{}{plain}", wal("FixedWal", true)));
        args.refinement = Some("Plain".to_owned());
        let (report, receipt) = checked(&args);
        let text = report.render();
        assert_eq!(report.verdict, "inconclusive", "{text}");
        assert!(
            text.contains("refinement `Plain` has no `crash` clause"),
            "{text}"
        );
        assert!(!text.contains(NO_CRASH_CLAUSE), "{text}");
        assert!(receipt.is_none());
    }

    #[test]
    fn fuzz_crash_dst_partial_run_keeps_the_receipt_of_a_full_run() {
        use kayo_dsl::lang::cache::{MemoryCache, ToolchainId};
        use kayo_dsl::lang::campaign::{
            CampaignFreshness, CampaignRequirement, CampaignRequirements, CampaignStatus,
            inspect_campaign_freshness, record_campaign_receipt,
        };
        let (_dir, mut args) = crash_args(&format!("{}{}", wal("Left", true), wal("Right", true)));
        let digest = load_package(&args.target)
            .expect("package")
            .core
            .semantic_digest
            .clone();
        let cache = MemoryCache::new();
        let toolchain = ToolchainId::current();
        let record = |args: &FuzzArgs| {
            check_crashes(args, |receipt| {
                record_campaign_receipt(&cache, toolchain.clone(), "/p", receipt).expect("record");
            })
            .expect("crash")
        };
        let gate = || {
            let requirements = CampaignRequirements {
                crash_dst: Some(CampaignRequirement::default()),
                ..CampaignRequirements::default()
            };
            inspect_campaign_freshness(
                Some(&cache),
                &toolchain,
                "/p",
                &digest,
                "main.kayo",
                &[],
                &requirements,
            )
            .remove(0)
        };

        assert_eq!(record(&args).verdict, PASSED);
        let full = gate();
        assert!(full.holds, "{full:?}");
        assert_eq!(full.freshness, CampaignFreshness::Fresh);
        assert_eq!(
            full.receipt.as_ref().map(|r| &r.status),
            Some(&CampaignStatus::Clean)
        );

        args.refinement = Some("LeftRefinesKv".to_owned());
        args.crash_depth = 1;
        assert!(!record(&args).records_receipt);
        assert_eq!(gate(), full);

        args.refinement = None;
        assert!(record(&args).records_receipt);
        let shallow = gate();
        assert!(!shallow.holds, "{shallow:?}");
    }

    fn step_adapter(target: &Path, leg: CompareLeg) -> Adapter {
        let target = target.to_owned();
        let endpoint: Endpoint =
            Box::new(move || leg_endpoint(leg, Some(&target), None).expect("adapter"));
        Adapter::InProcess(leg.as_str().to_owned(), endpoint)
    }

    const ITEMS: &str = "struct Pair { a: U64, b: Str }
enum Item { Empty, One(F32), Two(U8, Bytes), Rec { p: Pair } }
machine Items emits Item {
    tapes { items: List<Item>, seen: Set<U8>, last: Result<Unit, Int> }
    states { Idle, Busy(U64), terminal Done }
    rule start(n: U64): Idle -> Busy(n) { items: s => s }
    rule put(x: Item): Busy(n) -> Busy(n) { items: s => List::push(s, x) } where { emit x; }
    rule mark(k: U8): Busy(n) -> Idle { seen: s => Set::insert(s, k), last: _ => Result::Err(3) }
}
";

    fn agrees_with_step_adapter(source: &str, leg: CompareLeg) {
        let (_dir, mut args) = spec_args(source);
        args.trials = 5;
        args.steps = 5;
        let report = fuzz(&args, &step_adapter(&args.target, leg)).expect("fuzz");
        let c = &report.campaigns[0];
        assert!(c.buckets.is_empty(), "{}", report.render());
        assert_eq!(c.agreed, c.traces, "{}", report.render());
        assert!(c.agreed > 0, "{}", report.render());
    }

    #[test]
    fn fuzz_agrees_with_the_core_eval_step_adapter() {
        agrees_with_step_adapter(SPEC, CompareLeg::CoreEval);
        agrees_with_step_adapter(ITEMS, CompareLeg::CoreEval);
    }

    #[test]
    fn fuzz_agrees_with_the_native_step_adapter_on_maps() {
        agrees_with_step_adapter(SPEC, CompareLeg::Native);
    }

    #[test]
    fn fuzz_agrees_with_the_native_step_adapter_on_typestates() {
        agrees_with_step_adapter(ITEMS, CompareLeg::Native);
    }

    #[test]
    fn fuzz_step_adapter_finds_a_changed_rule() {
        let (_dir, args) = spec_args(SPEC);
        let changed = SPEC.replace("Map::remove(s, k)", "s");
        let (_other, other) = spec_args(&changed);
        let adapter = step_adapter(&other.target, CompareLeg::CoreEval);
        let report = fuzz(&args, &adapter).expect("fuzz");
        assert_eq!(report.verdict, "failed", "{}", report.render());
        let key = &report.campaigns[0].buckets[0].key;
        assert_eq!(key.ast_head, "delete");
        assert!(key.error_code.contains("state store"), "{key:?}");
    }

    #[test]
    fn fuzz_adapter_without_a_specification_runs_but_does_not_step() {
        let mut endpoint = leg_endpoint(CompareLeg::CoreEval, None, None).expect("adapter");
        let request = json!({
            "protocol": "kayo-adapter/1", "id": 1, "op": "run", "case": "a", "input": "test a { 1 + 1 }",
        });
        let mut out = Vec::new();
        let input = format!("{request}\n");
        kayo_lang_verify::lang::adapter_proto::serve_jsonl(
            &mut *endpoint,
            input.as_bytes(),
            &mut out,
        )
        .expect("serve");
        let out = String::from_utf8(out).expect("utf8");
        assert!(out.contains("int(2)"), "{out}");
        let (_dir, args) = spec_args(&format!(
            "{SPEC}machine Other {{ tapes {{ n: U64 }} rule set(k: U64) {{ n: _ => k }} }}\n"
        ));
        assert!(leg_endpoint(CompareLeg::CoreEval, Some(&args.target), None).is_err());
        assert!(leg_endpoint(CompareLeg::CoreEval, Some(&args.target), Some("Other")).is_ok());
    }
}
