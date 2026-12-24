//! `kayo fuzz`: differential fuzzing of action sequences against a `kayo-adapter/1` adapter or a
//! Kayo leg.
//!
//! A machine is stepped through its input rules.
//! A `driver = "source"` specification is stepped through the lines of its corpus files.
//! Most arguments are values that an earlier step passed or returned, so that sequences such as
//! `put(k, v); delete(k); get(k)` name one key.
//!
//! `--cliffs` measures the cost growth of functions, and `--crash-dst` checks recovery code on the
//! crash images of a disk log.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::io::BufReader;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::time::Duration;

use clap::Args;
use kayo_dsl::lang::ast::Program;
use kayo_dsl::lang::audit::buckets::{BucketKey, FailureBucket, bucket_failures};
use kayo_dsl::lang::audit::cliffs::{
    CliffConfig, CliffsReport, DEFAULT_CLIFFS_SEED, detect_cliffs,
};
use kayo_dsl::lang::audit::promote::{
    FINDING_SCHEMA, FindingKind, FuzzFinding, Promotion, StaleFinding, export_debug_rust_repro,
    load_finding, persist_finding, promote_finding, reduce_trace, reduce_val,
    replay_persisted_finding,
};
use kayo_dsl::lang::builtin::BuiltinOp;
use kayo_dsl::lang::check::check_and_elaborate;
use kayo_dsl::lang::compare::{
    CanonicalOutcome, CompareLeg, evaluate_core_leg_batch_with_hooks, evaluate_leg,
};
use kayo_dsl::lang::core_eval::crash_dst::{
    DiskOp, RecoveryTarget, core_eval_check, disk_ops_from_trace, run_crash_images, validate_log,
};
use kayo_dsl::lang::core_eval::{
    EvalOutcome, MachineTraceRecorder, NormativeLimits, TraceAction, TraceEnd, TypeGen,
    eval_program_all_tests,
};
use kayo_dsl::lang::core_ir::{
    CoreMachine, CoreProgram, CoreTy, DeclNamespace, Expr, FloatWidth, FnDecl, FnOrigin, IntWidth,
    RuleDecl, TestDecl, TypeExpr, VariantDecl, VariantKind, WhereClause, for_each_child,
};
use kayo_dsl::lang::flow::{
    KayoFlowManifest, is_kayo_flow_manifest, resolve_hillclimb_manifest, run_kayo_flow,
};
use kayo_dsl::lang::hillclimb::is_root_package_decl;
use kayo_dsl::lang::parser::parse_program;
use kayo_dsl::lang::resolve::member_type;
use kayo_dsl::lang::stdlib_pure::eval_float_qual;
use kayo_dsl::lang::u256::KayoU256;
use kayo_dsl::lang::val::{EvalFlow, Val};
use kayo_dsl::lang::{LangError, elaborate_spec};
use kayo_lang_verify::lang::adapter_proto::{
    ActionPayload, AdapterEndpoint, AdapterServer, AdapterTransport, DifferentialCase, Finding,
    InProcessTransport, JsonlTransport, StepAdapter, StepEffect, StepObservation, StepOutcome,
    run_differential,
};
use kayo_lang_verify::lang::itf_export::export_trace_to_itf_json;
use kayo_process::{ProcessSpec, StreamingChild};
use serde::Serialize;
use serde_json::{Map, Value, json};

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
/// Bucket error of a step whose returned value differs.
const RETURNED: &str = "return";
/// Bucket error of a step whose events differ.
const EMITTED: &str = "event";
/// ITF variable of the typestate.
const STATE_VAR: &str = "kayo::state";
/// State variable of a leg observation that holds the canonical steps before the last one.
const EARLIER_VAR: &str = "kayo::earlier";
/// Event type of a machine that writes a disk log.
const DISK_OP: &str = "DiskOp";
/// Failing disk logs listed in text output.
const MAX_SHOWN_LOGS: usize = 10;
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
    /// Function that `--cliffs` measures; without it, every function of the root package.
    #[arg(long, value_name = "FN", requires = "cliffs")]
    pub cliffs_entry: Option<String>,
    /// Check recovery on every crash image of the disk logs that `DiskOp` machines emit, instead of
    /// fuzzing.
    #[arg(
        long,
        conflicts_with_all = ["adapter", "promote", "replay", "export_debug_rust", "cliffs"]
    )]
    pub crash_dst: bool,
    /// Recovery code for `--crash-dst`: a function `(Map<Str, Bytes>, List<U64>) -> Bool`, or
    /// `Machine::AcceptState`. Without it, the only function of that type.
    #[arg(long, value_name = "FN|MACHINE::STATE", requires = "crash_dst")]
    pub crash_recovery: Option<String>,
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
        Val::Struct(name, fs) => format!("new {name} {{ {} }}", fields(fs)?),
        Val::Ctor(ty, variant, args) if args.is_empty() => format!("{ty}::{variant}"),
        Val::Ctor(ty, variant, args) => format!("{ty}::{variant}({})", all(args)?),
        Val::CtorStruct(ty, variant, fs) => format!("{ty}::{variant} {{ {} }}", fields(fs)?),
        Val::Unit => "()".to_owned(),
        Val::F32(x) => format!("F32::from_bits({})", x.to_bits()),
        Val::F64(x) => format!("F64::from_bits({})", x.to_bits()),
        Val::Bytes(bytes) if bytes.is_empty() => "Bytes::empty()".to_owned(),
        Val::Bytes(bytes) => {
            let bytes: Vec<String> = bytes.iter().map(u8::to_string).collect();
            format!("Bytes::from_list([{}])", bytes.join(", "))
        }
        Val::Step { .. } => return None,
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

/// Value in canonical `kayo-val/1` text, in the encoding of [`export_trace_to_itf_json`].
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

/// Reads a value of type `ty` back from the encoding of [`export_trace_to_itf_json`].
#[expect(clippy::too_many_lines, reason = "one arm per type")]
fn decode(core: &CoreProgram, ty: &TypeExpr, value: &Value) -> Result<Val, String> {
    let mismatch = || format!("{value} is not a value of {ty:?}");
    let array = |value: &Value| value.as_array().cloned().ok_or_else(mismatch);
    let payload = || (value["tag"].as_str().unwrap_or(""), &value["value"]);
    let bits = || {
        let digits = value["bits"].as_str().and_then(|b| b.strip_prefix("0x"));
        digits
            .and_then(|b| u64::from_str_radix(b, 16).ok())
            .ok_or_else(mismatch)
    };
    let decimal = || value["#bigint"].as_str().ok_or_else(mismatch);
    Ok(match ty {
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
        TypeExpr::Str => Val::Str(value.as_str().ok_or_else(mismatch)?.to_owned()),
        TypeExpr::Bytes => {
            let digits: Vec<char> = value["value"]
                .as_str()
                .ok_or_else(mismatch)?
                .chars()
                .collect();
            let bytes = digits.chunks(2).map(|pair| {
                let pair: String = pair.iter().collect();
                u8::from_str_radix(&pair, 16).map_err(|_| mismatch())
            });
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
            Val::Set(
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
                return Ok(Val::Struct(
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
        VariantKind::Unit => Val::Ctor(owner, name, Vec::new()),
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
            Val::Ctor(owner, name, items)
        }
        VariantKind::Struct(fields) => {
            let fields = fields
                .iter()
                .map(|f| Ok((f.name.clone(), member(&f.ty, &payload[&f.name])?)));
            Val::CtorStruct(owner, name, fields.collect::<Result<_, String>>()?)
        }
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

    /// Whether the event of rule `name` carries its returned value.
    fn returns(&self, name: &str) -> bool {
        let Subject::Machine { machine, .. } = &self.subject else {
            return false;
        };
        machine
            .rules
            .iter()
            .any(|r| r.name == name && returns_value(r))
    }

    fn outcomes(
        &self,
        legs: &[CompareLeg],
        traces: &[Trace],
    ) -> Result<Vec<Vec<CanonicalOutcome>>, String> {
        self.outcomes_from(0, legs, traces)
    }

    /// Outcomes of `legs` on `traces` that begin in the typestate with index `start`.
    fn outcomes_from(
        &self,
        start: usize,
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
        let core = start_in(core, self.name(), start)?;
        let tests: Vec<&TestDecl> = core.tests.iter().collect();
        Ok(legs
            .iter()
            .map(|leg| evaluate_core_leg_batch_with_hooks(*leg, &core, &tests, &BTreeMap::new()))
            .collect())
    }

    fn record(&self, observed: &CoreProgram, trace: &Trace) -> MachineTraceRecorder {
        MachineTraceRecorder::record(
            observed,
            self.name(),
            trace.init.clone(),
            &trace.actions(),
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
                let steps = outcomes.into_iter().map(|out| {
                    let mut events = Vec::new();
                    let outcome = match out {
                        CanonicalOutcome::Finished { value } => {
                            let step = match self.subject {
                                Subject::Machine { .. } => LastStep::parse(&value),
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
            Some(difference(reference, other, spec.returns(rule)))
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
/// `state a,b`, [`EMITTED`] or [`RETURNED`], joined by ` + `.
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
    if reference.events != other.events {
        parts.push(if returns { RETURNED } else { EMITTED }.to_owned());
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
            slots.push(text.clone());
            used.push((name, ty, val));
        }
        let step = Step {
            rule: APPEND.to_owned(),
            args: vec![Val::Str(template.render(&slots))],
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
            let chosen = rng.below(rules.len());
            let (rule, count) = rules.get_mut(chosen)?;
            count.attempted += 1;
            let Some((step, used)) = self.arguments(rule, rng, pool) else {
                count.skipped += 1;
                continue;
            };
            trace.steps.push(step);
            match self.spec.last(&trace, self.rejected.as_ref()) {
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

/// `core` with the typestate of index `start` of `machine` as its initial one.
fn start_in(core: CoreProgram, machine: &str, start: usize) -> Result<CoreProgram, String> {
    if start == 0 {
        return Ok(core);
    }
    core.try_reseal(|d| {
        if let Some(m) = d.machines.iter_mut().find(|m| m.name == machine) {
            m.states.swap(0, start);
        }
    })
    .map_err(|e| e.to_string())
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
                subjects.push(machine_subject(&package.core, m)?);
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
        program: package.program.clone(),
        core: package.core.clone(),
        subject,
    };
    Ok(Loaded {
        specs: subjects.into_iter().map(spec).collect(),
        base,
        skipped,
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
    /// `agreed` needs a comparison of every trace and a completed step of every input rule.
    fn decide(&self) -> &'static str {
        let agreed =
            |c: &Campaign| c.agreed > 0 && c.agreed == c.traces && c.unexercised.is_empty();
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

/// Adds a finding that still reproduces to `manifest`.
fn promote(
    args: &FuzzArgs,
    manifest: &Path,
    adapter: &Adapter,
    spec: &Spec,
    finding: &FuzzFinding,
) -> Result<Promotion, String> {
    if let Some(reason) = spec.unpinnable(&finding.bucket) {
        return Err(reason);
    }
    replay(&args.target, finding, adapter).map_err(|e| e.to_string())?;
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

fn fuzz(args: &FuzzArgs, adapter: &Adapter) -> Result<FuzzReport, CliError> {
    let Loaded {
        specs,
        base,
        skipped,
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

/// Report of `kayo fuzz --cliffs`.
#[derive(Debug, Serialize)]
struct CliffsSummary {
    schema: &'static str,
    /// `passed`, `failed` for a cliff, or `inconclusive`.
    verdict: &'static str,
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

fn measure_cliffs(args: &FuzzArgs) -> Result<CliffsSummary, CliError> {
    let core = load_package(&resolve_target(&args.target)?.entry)?.core;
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
        core.fns
            .iter()
            .filter(|f| {
                f.origin == FnOrigin::Source
                    && !f.params.is_empty()
                    && is_root_package_decl(&core.decl_modules, DeclNamespace::Value, &f.name)
            })
            .collect()
    };
    let config = CliffConfig {
        seed: DEFAULT_CLIFFS_SEED ^ args.seed,
        ..CliffConfig::default()
    };
    let mut out = CliffsSummary {
        schema: "kayo-fuzz-cliffs/1",
        verdict: "inconclusive",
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
            None => detect_cliffs(&core, &f.name, generate, &config).map_err(|e| e.to_string()),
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
    } else if out.skipped.is_empty() && !out.entries.is_empty() {
        out.verdict = PASSED;
    }
    Ok(out)
}

impl CliffsSummary {
    fn render(&self) -> String {
        let mut out = format!("fuzz cliffs: {}\n", self.verdict.to_uppercase());
        for e in &self.entries {
            let _ = writeln!(
                out,
                "  {}: {}, {}",
                e.entry,
                if e.scaling.has_cliff() {
                    "CLIFF"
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

/// First failing crash image of one disk log.
#[derive(Debug, Serialize)]
struct CrashLogFailure {
    /// Test, or generated trace, that wrote the log.
    source: String,
    /// Operations in the log.
    operations: usize,
    /// Failing images of the log.
    failures: usize,
    /// Operations before the crash of the first failing image.
    crash_point: usize,
    persisted: Vec<u64>,
    omitted: Vec<u64>,
    reason: String,
    /// `Sync` operations that every failure of the log is missing.
    missing_syncs: BTreeSet<String>,
}

/// Report of `kayo fuzz --crash-dst`.
#[derive(Debug, Serialize)]
struct CrashSummary {
    schema: &'static str,
    /// `passed`, `failed`, or `inconclusive`.
    verdict: &'static str,
    recovery: String,
    logs: usize,
    images: usize,
    failures: Vec<CrashLogFailure>,
    /// Tests and machines without a checked log, with the reason.
    skipped: BTreeMap<String, String>,
}

fn is_recovery_fn(f: &FnDecl) -> bool {
    let disk = TypeExpr::Map(Box::new(TypeExpr::Str), Box::new(TypeExpr::Bytes));
    let acked = TypeExpr::List(Box::new(TypeExpr::U64));
    f.generic_params.is_empty()
        && f.ret_ty == TypeExpr::Bool
        && matches!(&f.params[..], [a, b] if a.ty == disk && b.ty == acked)
}

fn recovery_target(core: &CoreProgram, name: Option<&str>) -> Result<RecoveryTarget, CliError> {
    let invalid = |detail: String| Err(CliError::InvalidArgument(detail));
    let candidates: Vec<&str> = core
        .fns
        .iter()
        .filter(|f| is_recovery_fn(f))
        .map(|f| f.name.as_str())
        .collect();
    match (name, &candidates[..]) {
        (Some(name), _) => {
            if let Some((machine, state)) = name.split_once("::") {
                return Ok(RecoveryTarget::Machine {
                    name: machine.to_owned(),
                    tapes: BTreeMap::new(),
                    accept_state: state.to_owned(),
                });
            }
            if !candidates.contains(&name) {
                return invalid(format!(
                    "--crash-recovery: no function `{name}(Map<Str, Bytes>, List<U64>) -> Bool`"
                ));
            }
            Ok(RecoveryTarget::Function {
                name: name.to_owned(),
            })
        }
        (None, [only]) => Ok(RecoveryTarget::Function {
            name: (*only).to_owned(),
        }),
        (None, []) => invalid(
            "--crash-dst needs a function `(Map<Str, Bytes>, List<U64>) -> Bool` or \
             --crash-recovery <MACHINE::STATE>"
                .to_owned(),
        ),
        (None, many) => invalid(format!(
            "--crash-dst: select the recovery code with --crash-recovery: {}",
            many.join(", ")
        )),
    }
}

fn runs_machine(e: &Expr, names: &BTreeSet<&str>) -> bool {
    if let Expr::MachineInit { machine, .. } | Expr::MachineRun { machine, .. } = e
        && names.contains(machine.as_str())
    {
        return true;
    }
    let mut found = false;
    for_each_child(e, &mut |c| found |= runs_machine(c, names));
    found
}

/// Disk log of a test that returns the trace of a machine.
fn test_log(outcome: &EvalOutcome) -> Result<Vec<DiskOp>, String> {
    let steps: Vec<Val> = match outcome {
        EvalOutcome::Finished(Val::List(steps)) => steps.iter().cloned().collect(),
        EvalOutcome::Finished(_) => return Err("the test does not return a trace".to_owned()),
        EvalOutcome::Refused(code) => return Err(format!("the test is refused: {code}")),
        EvalOutcome::Incomplete { reason } => return Err(reason.clone()),
    };
    let log = disk_ops_from_trace(&steps).map_err(|e| e.to_string())?;
    validate_log(&log).map_err(|e| e.to_string())?;
    Ok(log)
}

/// Disk logs of generated traces, each cut before an operation that makes it malformed.
fn generated_logs(spec: &Spec, args: &FuzzArgs) -> Result<Vec<Vec<DiskOp>>, String> {
    let generated = Generator::new(spec)?.run(args.seed, args.trials, args.steps);
    let mut logs = Vec::new();
    for trace in &generated.traces {
        let mut actions = trace.actions();
        actions.push(TraceAction::Resume { handle_arms: &[] });
        let run = MachineTraceRecorder::record(
            &spec.core,
            spec.name(),
            trace.init.clone(),
            &actions,
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        );
        let steps: Vec<Val> = run.steps().iter().map(|s| s.state_after.clone()).collect();
        let mut log = disk_ops_from_trace(&steps).map_err(|e| e.to_string())?;
        while validate_log(&log).is_err() {
            log.pop();
        }
        logs.push(log);
    }
    Ok(logs)
}

/// Disk logs of the tests and generated traces of `writers`, with their source.
fn disk_logs(
    args: &FuzzArgs,
    program: &Program,
    core: &CoreProgram,
    writers: &[&CoreMachine],
    skipped: &mut BTreeMap<String, String>,
) -> Result<Vec<(String, Vec<DiskOp>)>, CliError> {
    let mut logs: Vec<(String, Vec<DiskOp>)> = Vec::new();
    let names: BTreeSet<&str> = writers.iter().map(|m| m.name.as_str()).collect();
    for (test, (name, outcome)) in core.tests.iter().zip(eval_program_all_tests(core)) {
        if runs_machine(&test.body, &names) {
            match test_log(&outcome) {
                Ok(log) => logs.push((format!("test {name}"), log)),
                Err(reason) => {
                    skipped.insert(format!("test {name}"), reason);
                }
            }
        }
    }
    for m in writers.iter().filter(|m| m.rules.iter().any(is_input_rule)) {
        let generated = if m.generic_params.is_empty() {
            let spec = Spec {
                program: program.clone(),
                core: core.clone(),
                subject: machine_subject(core, m)?,
            };
            generated_logs(&spec, args)
        } else {
            Err("the machine is generic".to_owned())
        };
        match generated {
            Ok(generated) => logs.extend(
                generated
                    .into_iter()
                    .enumerate()
                    .map(|(i, log)| (format!("machine {} trace {i}", m.name), log)),
            ),
            Err(reason) => {
                skipped.insert(format!("machine {}", m.name), reason);
            }
        }
    }
    Ok(logs)
}

fn check_crashes(args: &FuzzArgs) -> Result<CrashSummary, CliError> {
    let package = load_package(&resolve_target(&args.target)?.entry)?;
    let core = &package.core;
    let disk_op = TypeExpr::Named(DISK_OP.to_owned(), Vec::new());
    let writers: Vec<&CoreMachine> = core
        .machines
        .iter()
        .filter(|m| m.emits.as_ref() == Some(&disk_op))
        .collect();
    if writers.is_empty() {
        return Err(CliError::InvalidArgument(format!(
            "--crash-dst: no machine emits `{DISK_OP}`"
        )));
    }
    let target = recovery_target(core, args.crash_recovery.as_deref())?;
    let invalid =
        |e: &dyn std::fmt::Display| CliError::InvalidArgument(format!("--crash-dst: {e}"));
    let _ = core_eval_check(core, &target).map_err(|e| invalid(&e))?;

    let mut out = CrashSummary {
        schema: "kayo-fuzz-crash/1",
        verdict: "inconclusive",
        recovery: match &target {
            RecoveryTarget::Function { name } => name.clone(),
            RecoveryTarget::Machine {
                name, accept_state, ..
            } => format!("{name}::{accept_state}"),
        },
        logs: 0,
        images: 0,
        failures: Vec::new(),
        skipped: BTreeMap::new(),
    };
    let logs = disk_logs(args, &package.program, core, &writers, &mut out.skipped)?;
    let mut seen: Vec<Vec<DiskOp>> = Vec::new();
    for (source, log) in logs {
        if !log.iter().any(|op| matches!(op, DiskOp::Write { .. })) || seen.contains(&log) {
            continue;
        }
        let check = core_eval_check(core, &target).map_err(|e| invalid(&e))?;
        let report = run_crash_images(&log, check).map_err(|e| invalid(&e))?;
        out.logs += 1;
        out.images += report.images;
        if let Some(first) = report.failures.first() {
            out.failures.push(CrashLogFailure {
                source,
                operations: log.len(),
                failures: report.failures.len(),
                crash_point: first.image.crash_point,
                persisted: first.image.persisted.clone(),
                omitted: first.image.omitted.clone(),
                reason: first.reason.clone(),
                missing_syncs: report
                    .failures
                    .iter()
                    .flat_map(|f| &f.missing_syncs)
                    .map(ToString::to_string)
                    .collect(),
            });
        }
        seen.push(log);
    }
    out.failures.sort_by_key(|f| f.operations);
    if !out.failures.is_empty() {
        out.verdict = "failed";
    } else if out.logs > 0 && out.skipped.is_empty() {
        out.verdict = PASSED;
    }
    Ok(out)
}

impl CrashSummary {
    fn render(&self) -> String {
        let mut out = format!(
            "fuzz crash-dst [{}]: {}\n  {} disk log(s), {} crash image(s), {} log(s) failed\n",
            self.recovery,
            self.verdict.to_uppercase(),
            self.logs,
            self.images,
            self.failures.len()
        );
        for f in self.failures.iter().take(MAX_SHOWN_LOGS) {
            let _ = writeln!(
                out,
                "  {}: {} failing image(s); crash after {} of {} operation(s), persisted {:?}, lost {:?}: {}",
                f.source, f.failures, f.crash_point, f.operations, f.persisted, f.omitted, f.reason
            );
            for sync in &f.missing_syncs {
                let _ = writeln!(out, "    {sync}");
            }
        }
        if let Some(more) = self
            .failures
            .len()
            .checked_sub(MAX_SHOWN_LOGS)
            .filter(|n| *n > 0)
        {
            let _ = writeln!(out, "  {more} more failing log(s) in the --json report");
        }
        for (name, reason) in &self.skipped {
            let _ = writeln!(out, "  {name}: skipped, {reason}");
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
}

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
    fn machine(&self) -> Result<(&CoreMachine, &CoreProgram, &[String]), String> {
        match &self.subject {
            Subject::Machine {
                machine,
                observed,
                unobserved,
            } => Ok((machine, observed, unobserved)),
            Subject::Source { .. } => Err("the specification has no machine".to_owned()),
        }
    }

    /// Tapes and typestate of an encoded state.
    fn decode_state(&self, state: &Value) -> Result<MachineState, String> {
        let (machine, ..) = self.machine()?;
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
        let (machine, ..) = self.machine()?;
        let returned = machine.rules.iter().filter(|r| returns_value(r));
        machine
            .emits
            .iter()
            .chain(returned.filter_map(|r| r.ret_ty.as_ref()))
            .filter_map(|ty| decode(&self.core, ty, event).ok())
            .find(|v| encode(std::slice::from_ref(v)).is_ok_and(|e| e[..] == [event.clone()]))
            .ok_or_else(|| format!("{event} is not an event of `{}`", machine.name))
    }

    /// Steps the last action of `trace` on `leg`; the state is `None` unless the step completed.
    fn step_on(
        &self,
        leg: CompareLeg,
        start: usize,
        trace: &Trace,
    ) -> Result<(StepEffect<Val>, Option<MachineState>), String> {
        let (machine, observed, unobserved) = self.machine()?;
        let ended = |outcome| {
            let events = Vec::new();
            Ok((StepEffect { events, outcome }, None))
        };
        let run = self.record(&start_in(observed.clone(), &machine.name, start)?, trace);
        if leg == CompareLeg::CoreEval {
            return match (run.end(), run.steps().last()) {
                (TraceEnd::Ok, Some(step)) => {
                    let Val::Step { tapes, state, .. } = &step.state_after else {
                        return Err("the step has no state".to_owned());
                    };
                    let effect = StepEffect {
                        events: step.emitted_events.clone(),
                        outcome: StepOutcome::Stepped,
                    };
                    Ok((effect, Some((tapes.clone(), (**state).clone()))))
                }
                (TraceEnd::Refused(code), _) => ended(StepOutcome::Refused { code: code.clone() }),
                (end, _) => ended(StepOutcome::Incomplete {
                    reason: format!("{end:?}"),
                }),
            };
        }
        if let Some(step) = trace.steps.last()
            && unobserved.contains(&step.rule)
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
        let [reference, outcome] = &outcomes[..] else {
            return Err("a leg returned no outcome".to_owned());
        };
        match (outcome, run.end()) {
            (CanonicalOutcome::Finished { value }, _) => {
                let step = LastStep::parse(value)
                    .ok_or_else(|| format!("the outcome is not a trace: {value}"))?;
                let state = self.decode_state(&Value::Object(step.state))?;
                let events = step.events.iter().map(|e| self.decode_event(e));
                let effect = StepEffect {
                    events: events.collect::<Result<_, _>>()?,
                    outcome: StepOutcome::Stepped,
                };
                Ok((effect, Some(state)))
            }
            (CanonicalOutcome::Refused { .. }, TraceEnd::Refused(code)) if outcome == reference => {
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
            Val::Ctor(_, name, args) if args.is_empty() => {
                let (machine, ..) = spec.machine()?;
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
        }))
    }

    fn encode_state(&self, state: &Self::State) -> Result<Value, String> {
        let session = match state {
            Payload::Json(state) => return Ok(state.clone()),
            Payload::Typed(session) => session,
        };
        let contents: Vec<Val> = session.tapes.values().cloned().collect();
        let names = session.tapes.keys().cloned();
        let mut vars: Map<String, Value> = names.zip(encode(&contents)?).collect();
        if session.state != Val::Unit {
            let state = encode(std::slice::from_ref(&session.state))?;
            vars.extend(state.into_iter().map(|v| (STATE_VAR.to_owned(), v)));
        }
        Ok(Value::Object(vars))
    }

    fn decode_action(&self, action: &ActionPayload) -> Result<Self::Action, String> {
        let rule = action.rule.clone();
        let Some(spec) = &self.spec else {
            return Ok((rule, Payload::Json(Value::Array(action.inputs.clone()))));
        };
        let (machine, ..) = spec.machine()?;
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
                Payload::Typed(args) => encode(args)?,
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
            Payload::Typed(event) => encode(std::slice::from_ref(event))?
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
        let (effect, next) = spec.step_on(self.leg, start, &trace)?;
        if let Some((tapes, state)) = next {
            session.tapes = tapes;
            session.state = state;
            session.trace = trace;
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
/// A campaign exits cleanly only when every trace was compared and agreed, and every input rule
/// completed a step.
/// A replay exits cleanly only when the recorded failure appears again.
///
/// # Errors
/// Returns [`CliError`] on an invalid target or adapter, and for a stale finding.
pub fn run(args: &FuzzArgs, json: bool) -> Result<(bool, String), CliError> {
    if args.cliffs {
        let report = measure_cliffs(args)?;
        return Ok((
            report.verdict == PASSED,
            output(&report, json, || report.render())?,
        ));
    }
    if args.crash_dst {
        let report = check_crashes(args)?;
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
            .unwrap_or(CompareLeg::Native.as_str()),
    )?;
    let report = fuzz(args, &adapter)?;
    let clean = report.verdict == "agreed" && report.not_promoted.is_empty();
    Ok((clean, output(&report, json, || report.render())?))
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
            allow_finding_adapter: false,
            export_debug_rust: false,
            cliffs: false,
            cliffs_entry: None,
            crash_dst: false,
            crash_recovery: None,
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
        let (clean, out) = measure(None).expect("all");
        assert!(!clean && out.contains("choose: skipped"), "{out}");
        assert!(measure(Some("absent")).is_err());
        assert!(measure(Some("choose")).is_err());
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

    fn wal(sync: bool) -> String {
        let (rule, ready) = if sync {
            (
                "rule sync_wal: Logged -> Synced { n: v => v } where { emit DiskOp::Sync { up_to_write: 0 }; }",
                "Synced",
            )
        } else {
            ("", "Logged")
        };
        format!(
            "enum DiskOp {{
    Write {{ id: U64, key: Str, bytes: Bytes }},
    Sync {{ up_to_write: U64 }},
    Ack {{ write_id: U64 }},
}}
machine Writer emits DiskOp {{
    tapes {{ n: U64 }}
    states {{ Start, Logged, Synced, Written, DataSynced, terminal Done }}
    rule log: Start -> Logged {{ n: v => v }}
        where {{ emit DiskOp::Write {{ id: 0, key: \"wal\", bytes: Bytes::from_list([1]) }}; }}
    {rule}
    rule write: {ready} -> Written {{ n: v => v }}
        where {{ emit DiskOp::Write {{ id: 1, key: \"a\", bytes: Bytes::from_list([1]) }}; }}
    rule sync_data: Written -> DataSynced {{ n: v => v }}
        where {{ emit DiskOp::Sync {{ up_to_write: 1 }}; }}
    rule ack: DataSynced -> Done {{ n: v => v }}
        where {{ emit DiskOp::Ack {{ write_id: 0 }}; }}
}}
fn recovers(disk: Map<Str, Bytes>, acked: List<U64>) -> Bool {{
    match ((Map::get(disk, \"wal\"), Map::get(disk, \"a\"))) {{
        (Option::None, Option::Some(_)) => false,
        (Option::None, Option::None) => List::len(acked) == 0,
        _ => true,
    }}
}}
test writer {{ Writer::run({{ n: 0 }}) }}
"
        )
    }

    #[test]
    fn fuzz_crash_dst_finds_a_missing_wal_sync() {
        for (sync, verdict) in [(true, "PASSED"), (false, "FAILED")] {
            let (_dir, mut args) = spec_args(&wal(sync));
            args.crash_dst = true;
            let (clean, out) = run(&args, false).expect("crash");
            assert_eq!(clean, sync, "{out}");
            assert!(out.contains(verdict), "{out}");
            assert_eq!(out.contains("missing Sync: write 0"), !sync, "{out}");
        }
    }

    #[test]
    fn fuzz_crash_dst_without_a_log_or_recovery_is_not_clean() {
        let source = wal(true);
        let (source, _) = source.split_once("test writer").expect("test");
        let (_dir, mut args) = spec_args(source);
        args.crash_dst = true;
        let (clean, out) = run(&args, false).expect("crash");
        assert!(!clean && out.contains("INCONCLUSIVE"), "{out}");

        let second = source.replace("fn recovers(", "fn also(");
        let second = &second[second.find("fn also(").expect("fn")..];
        let (_dir, mut args) = spec_args(&format!("{source}{second}"));
        args.crash_dst = true;
        let err = run(&args, false).expect_err("two functions").to_string();
        assert!(err.contains("--crash-recovery"), "{err}");
        args.crash_recovery = Some("absent".to_owned());
        assert!(run(&args, false).is_err());

        let (_dir, mut args) = flow();
        args.crash_dst = true;
        assert!(run(&args, false).is_err());
    }

    #[test]
    fn fuzz_crash_dst_checks_generated_logs() {
        let source = "enum DiskOp {
    Write { id: U64, key: Str, bytes: Bytes },
    Sync { up_to_write: U64 },
    Ack { write_id: U64 },
}
machine Log emits DiskOp {
    tapes { next: U64 }
    rule append(b: U8) { next: n => n + 1 }
        where { emit DiskOp::Write { id: n, key: \"log\", bytes: Bytes::from_list([b]) }; }
}
fn recovers(disk: Map<Str, Bytes>, acked: List<U64>) -> Bool { disk == Map::empty() }
";
        let (_dir, mut args) = spec_args(source);
        args.crash_dst = true;
        args.trials = 5;
        args.steps = 4;
        let report = check_crashes(&args).expect("crash");
        assert!(report.logs > 0 && report.images > 0, "{}", report.render());
        assert_eq!(report.verdict, "failed", "{}", report.render());
        assert!(report.failures[0].source.starts_with("machine Log trace"));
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
