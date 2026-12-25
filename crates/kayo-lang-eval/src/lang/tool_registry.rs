#![forbid(unsafe_code)]
//! Discovery, selection, and `CoreEval` dispatch for `[tools]` effect handler machines.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::Path;
use std::sync::Arc;

use kayo_budget::NormativeLimits;
use kayo_lang_core::lang::core_ir::{CoreMachine, CoreProgram, IntWidth, RuleDecl, TypeExpr, VariantKind};
use kayo_lang_core::lang::span::{LangError, Span};
use kayo_lang_core::lang::tool_contract::{ToolHandlerInfo, extract_tool_handlers};
use kayo_lang_core::lang::u256::KayoU256;
use kayo_lang_core::lang::val::{EvalOutcome, Val};
use serde_json::{Map as JsonMap, Value as JsonValue};

use crate::lang::core_eval::{MachineSession, PreparedProgram};
use crate::lang::ide_provider::json_to_val_for_type;
use crate::lang::project::{load_all_tool_projects, load_tool_project};

/// A discovered `[tools]` handler bundled with the sealed [`CoreProgram`] that defines it.
#[derive(Debug, Clone)]
pub struct DiscoveredToolHandler {
    /// Extracted handler metadata, effects, and callable rules.
    pub info: ToolHandlerInfo,
    /// Sealed Core-IR program of the `[tools]` entry that exported this handler.
    pub core: Arc<CoreProgram>,
}

impl DiscoveredToolHandler {
    /// Returns `true` when this handler implements `effect_name` (either bare effect name or
    /// `<package>::<effect>`).
    #[must_use]
    pub fn implements_effect(&self, effect_name: &str) -> bool {
        self.info.effects.iter().any(|eff| {
            eff.effect == effect_name
                || format!("{}::{}", eff.package, eff.effect) == effect_name
        })
    }

    /// Qualified `<tool>::<handler>` display name.
    #[must_use]
    pub fn qualified_name(&self) -> String {
        format!("{}::{}", self.info.tool, self.info.handler)
    }

    fn matches_explicit_handler(&self, explicit: &str) -> bool {
        self.info.handler == explicit
            || self.core.decl_modules.source_name(&self.info.handler) == explicit
            || self.qualified_name() == explicit
            || format!(
                "{}::{}",
                self.info.tool,
                self.core.decl_modules.source_name(&self.info.handler)
            ) == explicit
    }
}

/// Error returned when selecting a tool handler for an effect.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ToolSelectError {
    /// No discovered handler matches the requested effect (and optional explicit handler name).
    NotFound {
        /// Requested effect name.
        effect: String,
        /// Optional explicit handler selector supplied by the caller.
        explicit_handler: Option<String>,
    },
    /// Multiple discovered handlers match and no unambiguous explicit handler was given.
    Ambiguous {
        /// Requested effect name.
        effect: String,
        /// Matching `<tool>::<handler>` candidates.
        candidates: Vec<String>,
    },
}

impl fmt::Display for ToolSelectError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotFound {
                effect,
                explicit_handler: Some(handler),
            } => write!(
                f,
                "no tool handler `{handler}` implementing effect `{effect}` was found"
            ),
            Self::NotFound {
                effect,
                explicit_handler: None,
            } => write!(f, "no tool handler implementing effect `{effect}` was found"),
            Self::Ambiguous { effect, candidates } => write!(
                f,
                "multiple tool handlers implement effect `{effect}` ({}); specify one explicitly",
                candidates.join(", ")
            ),
        }
    }
}

impl std::error::Error for ToolSelectError {}

/// Outcome of invoking a rule on a stateful (or guarded) tool handler machine.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StatefulToolCallResult {
    /// Return value of the rule (`Val::Unit` when the rule returns no value).
    pub returned: Val,
    /// Updated tape values after firing the rule.
    pub next_tapes: BTreeMap<String, Val>,
    /// Updated machine typestate after firing the rule.
    pub next_state: Val,
    /// Events emitted by the rule, if any.
    pub events: Vec<Val>,
}

/// Discovers `pub` effect-implementing handler machines across the `[tools]` entries of the
/// project at `path` (or only `only_tool` when specified).
///
/// Strictly loads `[tools]` entries in [`crate::lang::LoadMode::Tool`] and never scans the
/// World-1 `[package] entry`.
///
/// # Errors
///
/// Returns [`LangError`] if the manifest or any selected `[tools]` entry fails to load or
/// elaborate, or if `only_tool` is not declared under `[tools]`.
pub fn discover_project_tools(
    path: &Path,
    only_tool: Option<&str>,
) -> Result<Vec<DiscoveredToolHandler>, LangError> {
    let mut handlers = Vec::new();
    if let Some(tool_name) = only_tool {
        let loaded = load_tool_project(path, tool_name)?;
        let core = Arc::new(loaded.core);
        for info in extract_tool_handlers(tool_name, &loaded.program, &core) {
            handlers.push(DiscoveredToolHandler {
                info,
                core: Arc::clone(&core),
            });
        }
    } else {
        let all = load_all_tool_projects(path)?;
        for (tool_name, loaded) in all {
            let core = Arc::new(loaded.core);
            for info in extract_tool_handlers(&tool_name, &loaded.program, &core) {
                handlers.push(DiscoveredToolHandler {
                    info,
                    core: Arc::clone(&core),
                });
            }
        }
    }
    Ok(handlers)
}

/// Selects the unique discovered handler implementing `effect_name`, optionally narrowed by
/// `explicit_handler` (`<Handler>` or `<tool>::<Handler>`).
///
/// # Errors
///
/// Returns [`ToolSelectError::NotFound`] when zero handlers match or
/// [`ToolSelectError::Ambiguous`] when multiple handlers match.
pub fn select_handler_for_effect<'a>(
    handlers: &'a [DiscoveredToolHandler],
    effect_name: &str,
    explicit_handler: Option<&str>,
) -> Result<&'a DiscoveredToolHandler, ToolSelectError> {
    let matches: Vec<&'a DiscoveredToolHandler> = handlers
        .iter()
        .filter(|h| h.implements_effect(effect_name))
        .filter(|h| explicit_handler.is_none_or(|exp| h.matches_explicit_handler(exp)))
        .collect();
    match matches.as_slice() {
        [] => Err(ToolSelectError::NotFound {
            effect: effect_name.to_owned(),
            explicit_handler: explicit_handler.map(str::to_owned),
        }),
        [only] => Ok(only),
        many => Err(ToolSelectError::Ambiguous {
            effect: effect_name.to_owned(),
            candidates: many
                .iter()
                .map(|h| h.qualified_name())
                .collect(),
        }),
    }
}

/// Invokes `rule_name` on `handler` in `core` using `CoreEval`.
///
/// Stateless handlers with a synthesized `__tool__<Handler>__<rule>` function execute directly via
/// `PreparedProgram::eval_fn`; stateful (or guarded) handlers initialize default tapes and fire
/// `rule_name` via [`call_stateful_tool_rule_core`].
///
/// # Errors
///
/// Returns [`LangError`] if the handler or rule does not exist, tape initialization fails, or
/// `CoreEval` refuses, exhausts limits, or encounters a soundness fault.
pub fn call_tool_rule_core(
    core: &CoreProgram,
    handler: &ToolHandlerInfo,
    rule_name: &str,
    args: &[Val],
    limits: NormativeLimits,
) -> Result<Val, LangError> {
    let Some(rule_info) = handler.rules.iter().find(|r| r.name == rule_name) else {
        return Err(LangError::refusal(
            "unknown-tool-rule",
            Span::default(),
            format!(
                "tool handler `{}` has no callable rule `{rule_name}`",
                handler.handler
            ),
        ));
    };
    if let Some(synth_fn) = &rule_info.synthetic_fn {
        let prepared = PreparedProgram::new(core);
        let outcome = prepared.eval_fn(synth_fn, args.to_vec(), limits);
        return outcome_to_val(outcome, &handler.handler, rule_name);
    }
    let result =
        call_stateful_tool_rule_core(core, handler, rule_name, args, None, None, limits)?;
    Ok(result.returned)
}

/// Invokes `rule_name` on a stateful (or guarded) tool handler machine, initializing default
/// tapes when `tapes` is `None` and the initial typestate when `state` is `None`.
///
/// # Errors
///
/// Returns [`LangError`] if the handler or rule does not exist, default/provided tape values fail
/// validation, or `CoreEval` refuses, exhausts limits, or encounters a soundness fault.
pub fn call_stateful_tool_rule_core(
    core: &CoreProgram,
    handler: &ToolHandlerInfo,
    rule_name: &str,
    args: &[Val],
    tapes: Option<BTreeMap<String, Val>>,
    state: Option<Val>,
    limits: NormativeLimits,
) -> Result<StatefulToolCallResult, LangError> {
    let machine = find_handler_machine(core, handler)?;
    let _rule = find_callable_rule(machine, rule_name)?;
    let init_tapes = match tapes {
        Some(provided) => provided,
        None => default_tapes_for_machine(core, machine)?,
    };
    let prepared = PreparedProgram::new(core);
    let mut session = match state {
        Some(st) => MachineSession::from_state(&prepared, &machine.name, init_tapes, st, limits),
        None => MachineSession::init(&prepared, &machine.name, init_tapes, limits),
    }
    .map_err(|outcome| outcome_to_error(outcome, &handler.handler, rule_name))?;
    let fired = session
        .fire(rule_name, args.to_vec())
        .map_err(|outcome| outcome_to_error(outcome, &handler.handler, rule_name))?;
    Ok(StatefulToolCallResult {
        returned: fired.returned.unwrap_or(Val::Unit),
        next_tapes: session.tapes().clone(),
        next_state: session.state().clone(),
        events: fired.events,
    })
}

/// Decodes positional JSON arguments into typed [`Val`]s matching `rule_name`'s parameter types.
///
/// # Errors
///
/// Returns [`LangError`] if the handler or rule is unknown, argument arity mismatches, or any
/// JSON argument cannot be decoded to the rule's declared parameter type.
pub fn json_args_to_vals(
    core: &CoreProgram,
    handler: &ToolHandlerInfo,
    rule_name: &str,
    json_args: &[JsonValue],
) -> Result<Vec<Val>, LangError> {
    let machine = find_handler_machine(core, handler)?;
    let rule = find_callable_rule(machine, rule_name)?;
    let params: Vec<(&str, &TypeExpr)> = rule
        .input
        .iter()
        .chain(&rule.extra_inputs)
        .map(|(n, ty)| (n.as_str(), ty))
        .collect();
    if json_args.len() != params.len() {
        return Err(LangError::refusal(
            "tool-arg-arity-mismatch",
            Span::default(),
            format!(
                "tool rule `{}::{rule_name}` expects {} argument(s), got {}",
                handler.handler,
                params.len(),
                json_args.len()
            ),
        ));
    }
    let mut vals = Vec::with_capacity(params.len());
    for ((pname, pty), jval) in params.into_iter().zip(json_args) {
        let val = json_to_val_for_type(core, pty, jval).map_err(|e| {
            LangError::refusal(
                "invalid-tool-arg",
                Span::default(),
                format!(
                    "invalid JSON argument `{pname}` for `{}::{rule_name}`: {e}",
                    handler.handler
                ),
            )
        })?;
        vals.push(val);
    }
    Ok(vals)
}

/// Decodes a JSON object of tape initializers into typed tape [`Val`]s for `handler`.
///
/// Omitted tapes are filled with their type defaults so callers may override a subset of tapes.
///
/// # Errors
///
/// Returns [`LangError`] if `handler` is unknown, an unknown tape key is provided, or a tape
/// value fails JSON decoding.
pub fn json_tapes_to_vals(
    core: &CoreProgram,
    handler: &ToolHandlerInfo,
    json_tapes: &JsonMap<String, JsonValue>,
) -> Result<BTreeMap<String, Val>, LangError> {
    let machine = find_handler_machine(core, handler)?;
    for key in json_tapes.keys() {
        if !machine.tapes.iter().any(|t| t.name == *key) {
            return Err(LangError::refusal(
                "unknown-tool-tape",
                Span::default(),
                format!("tool handler `{}` has no tape `{key}`", handler.handler),
            ));
        }
    }
    let mut out = BTreeMap::new();
    for tape in &machine.tapes {
        let val = match json_tapes.get(&tape.name) {
            Some(raw) => json_to_val_for_type(core, &tape.ty, raw).map_err(|e| {
                LangError::refusal(
                    "invalid-tool-tape",
                    Span::default(),
                    format!(
                        "invalid JSON tape `{}` for `{}`: {e}",
                        tape.name, handler.handler
                    ),
                )
            })?,
            None => default_val_for_type(core, &tape.ty)?,
        };
        out.insert(tape.name.clone(), val);
    }
    Ok(out)
}

/// Converts a runtime [`Val`] produced by a tool rule into [`serde_json::Value`].
#[must_use]
pub fn val_to_json(val: &Val) -> JsonValue {
    crate::lang::ide_provider::val_to_json(val)
}

/// Decodes `json_args`, invokes `rule_name` via [`call_tool_rule_core`], and encodes the result
/// as JSON.
///
/// # Errors
///
/// Returns [`LangError`] on argument decoding failure or tool evaluation failure.
pub fn call_tool_rule_json(
    core: &CoreProgram,
    handler: &ToolHandlerInfo,
    rule_name: &str,
    json_args: &[JsonValue],
    limits: NormativeLimits,
) -> Result<JsonValue, LangError> {
    let vals = json_args_to_vals(core, handler, rule_name, json_args)?;
    let out = call_tool_rule_core(core, handler, rule_name, &vals, limits)?;
    Ok(val_to_json(&out))
}

fn find_handler_machine<'a>(
    core: &'a CoreProgram,
    handler: &ToolHandlerInfo,
) -> Result<&'a CoreMachine, LangError> {
    core.machines
        .iter()
        .find(|m| m.name == handler.handler)
        .ok_or_else(|| {
            LangError::refusal(
                "unknown-tool-handler",
                Span::default(),
                format!("tool handler machine `{}` not found in CoreProgram", handler.handler),
            )
        })
}

fn find_callable_rule<'a>(
    machine: &'a CoreMachine,
    rule_name: &str,
) -> Result<&'a RuleDecl, LangError> {
    machine
        .rules
        .iter()
        .find(|r| r.name == rule_name && r.else_of.is_none() && !r.is_autonomous())
        .ok_or_else(|| {
            LangError::refusal(
                "unknown-tool-rule",
                Span::default(),
                format!(
                    "tool handler `{}` has no callable rule `{rule_name}`",
                    machine.name
                ),
            )
        })
}

fn outcome_to_val(outcome: EvalOutcome, handler: &str, rule_name: &str) -> Result<Val, LangError> {
    match outcome {
        EvalOutcome::Finished(v) => Ok(v),
        other => Err(outcome_to_error(other, handler, rule_name)),
    }
}

fn outcome_to_error(outcome: EvalOutcome, handler: &str, rule_name: &str) -> LangError {
    match outcome {
        EvalOutcome::Finished(_) => LangError::refusal(
            "tool-eval-unexpected",
            Span::default(),
            format!("unexpected finished outcome for `{handler}::{rule_name}`"),
        ),
        EvalOutcome::Refused(reason) => LangError::refusal(
            "tool-eval-refused",
            Span::default(),
            format!("tool rule `{handler}::{rule_name}` refused: {reason}"),
        ),
        EvalOutcome::Incomplete { reason } => LangError::refusal(
            "tool-eval-incomplete",
            Span::default(),
            format!("tool rule `{handler}::{rule_name}` did not complete: {reason}"),
        ),
        EvalOutcome::SoundnessFault { reason } => LangError::refusal(
            "tool-eval-soundness-fault",
            Span::default(),
            format!("tool rule `{handler}::{rule_name}` soundness fault: {reason}"),
        ),
    }
}

fn default_tapes_for_machine(
    core: &CoreProgram,
    machine: &CoreMachine,
) -> Result<BTreeMap<String, Val>, LangError> {
    let mut tapes = BTreeMap::new();
    for tape in &machine.tapes {
        tapes.insert(tape.name.clone(), default_val_for_type(core, &tape.ty)?);
    }
    Ok(tapes)
}

fn default_val_for_type(core: &CoreProgram, ty: &TypeExpr) -> Result<Val, LangError> {
    let mut visiting = BTreeSet::new();
    default_val_for_type_rec(core, ty, &mut visiting)
}

#[deny(clippy::wildcard_enum_match_arm)]
fn default_val_for_type_rec(
    core: &CoreProgram,
    ty: &TypeExpr,
    visiting: &mut BTreeSet<String>,
) -> Result<Val, LangError> {
    match ty {
        TypeExpr::Unit => Ok(Val::Unit),
        TypeExpr::Bool => Ok(Val::Bool(false)),
        TypeExpr::U8 | TypeExpr::U16 | TypeExpr::U32 | TypeExpr::U64 | TypeExpr::I64 => {
            Ok(Val::Int(IntWidth::from_type(ty), 0))
        }
        TypeExpr::U256 => Ok(Val::U256(KayoU256::from_u64(0))),
        TypeExpr::F32 => Ok(Val::F32(kayo_native_rt::KayoF32::from_bits(0))),
        TypeExpr::F64 => Ok(Val::F64(kayo_native_rt::KayoF64::from_bits(0))),
        TypeExpr::Int => Ok(Val::Z(0.into())),
        TypeExpr::Str => Ok(Val::str(String::new())),
        TypeExpr::Bytes => Ok(Val::Bytes(Arc::new(Vec::new()))),
        TypeExpr::Option(_) => Ok(Val::None),
        TypeExpr::Result(ok_ty, _) => Ok(Val::Ok(Box::new(default_val_for_type_rec(
            core, ok_ty, visiting,
        )?))),
        TypeExpr::List(_) | TypeExpr::Trace(_) => Ok(Val::List(Vec::new().into())),
        TypeExpr::Set(_) => Ok(Val::set(BTreeSet::new())),
        TypeExpr::Map(_, _) => Ok(Val::Map(Arc::new(BTreeMap::new()))),
        TypeExpr::Tuple(a, b, _) => Ok(Val::Tuple(
            Box::new(default_val_for_type_rec(core, a, visiting)?),
            Box::new(default_val_for_type_rec(core, b, visiting)?),
        )),
        TypeExpr::MachineStates(inner, _) => default_val_for_type_rec(core, inner, visiting),
        TypeExpr::Named(name, _) => default_named_val(core, name, visiting),
        TypeExpr::Pool(_) | TypeExpr::ConstNat(_) => Err(LangError::refusal(
            "unsupported-default-tape",
            Span::default(),
            "cannot synthesize a default value for Pool or ConstNat tape type",
        )),
    }
}

fn default_named_val(
    core: &CoreProgram,
    name: &str,
    visiting: &mut BTreeSet<String>,
) -> Result<Val, LangError> {
    if name == "Span" {
        let mut fields = BTreeMap::new();
        fields.insert("start".to_owned(), Val::Int(IntWidth::U64, 0));
        fields.insert("end".to_owned(), Val::Int(IntWidth::U64, 0));
        fields.insert("line".to_owned(), Val::Int(IntWidth::U64, 1));
        fields.insert("col".to_owned(), Val::Int(IntWidth::U64, 1));
        return Ok(Val::structure("Span", fields));
    }
    if !visiting.insert(name.to_owned()) {
        return Err(LangError::refusal(
            "unsupported-default-tape",
            Span::default(),
            format!("cyclic default value synthesis for type `{name}`"),
        ));
    }
    let result = if let Some(sd) = core.structs.iter().find(|s| s.name == name) {
        let mut fields = BTreeMap::new();
        for f in &sd.fields {
            fields.insert(f.name.clone(), default_val_for_type_rec(core, &f.ty, visiting)?);
        }
        Ok(Val::structure(sd.name.clone(), fields))
    } else if let Some(ed) = core.enums.iter().find(|e| e.name == name) {
        if let Some(unit) = ed.variants.iter().find(|v| matches!(v.kind, VariantKind::Unit)) {
            Ok(Val::ctor(ed.name.clone(), unit.name.clone(), Vec::new()))
        } else if let Some(first) = ed.variants.first() {
            match &first.kind {
                VariantKind::Unit => Ok(Val::ctor(ed.name.clone(), first.name.clone(), Vec::new())),
                VariantKind::Tuple(tys) => {
                    let mut args = Vec::with_capacity(tys.len());
                    for t in tys {
                        args.push(default_val_for_type_rec(core, t, visiting)?);
                    }
                    Ok(Val::ctor(ed.name.clone(), first.name.clone(), args))
                }
                VariantKind::Struct(fdefs) => {
                    let mut fields = BTreeMap::new();
                    for fd in fdefs {
                        fields.insert(
                            fd.name.clone(),
                            default_val_for_type_rec(core, &fd.ty, visiting)?,
                        );
                    }
                    Ok(Val::ctor_struct(ed.name.clone(), first.name.clone(), fields))
                }
            }
        } else {
            Err(LangError::refusal(
                "unsupported-default-tape",
                Span::default(),
                format!("enum `{name}` has no variants for default tape synthesis"),
            ))
        }
    } else {
        Err(LangError::refusal(
            "unsupported-default-tape",
            Span::default(),
            format!("cannot synthesize a default value for type `{name}`"),
        ))
    };
    visiting.remove(name);
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn temp_project_dir(label: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!("kayo-tool-reg-{label}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).expect("mkdir src");
        std::fs::create_dir_all(dir.join("tools")).expect("mkdir tools");
        dir
    }

    const COUNTER_TOOL_V1: &str = r"
pub effect Counter {
    fn bump(delta: U64) -> U64;
    law det: forall d: U64. bump(d) == bump(d);
}
pub machine StatefulCounter : Counter {
    tapes { count: U64 }
    rule bump(delta: U64) -> U64 { count: c => c + delta } where { c + delta }
}
";

    const COUNTER_TOOL_V2_LAW_ONLY: &str = r"
pub effect Counter {
    fn bump(delta: U64) -> U64;
    law stronger: forall d: U64. bump(d) == bump(d) && d == d;
}
pub machine StatefulCounter : Counter {
    tapes { count: U64 }
    rule bump(delta: U64) -> U64 { count: c => c + delta } where { c + delta }
}
";

    const WORLD1_MAIN_WITH_HANDLER: &str = r"
pub effect World1Only {
    fn ping(x: U64) -> U64;
}
fn id_u64(x: U64) -> U64 { x }
pub machine World1Handler : World1Only {
    rule ping = id_u64;
}
";

    const IDE_TOOL_WITH_PRIVATE_MOCK: &str = r#"
import kayo_ide::ide::{
    IdeCore, IdeHoverProvider, IdeFormatProvider, IdeDiag, IdeSymbol, IdeRef, IdeHover,
};

pub effect Crypto {
    fn digest(x: U64) -> U64;
}

fn toy_diag(files: List<(Str, Str)>) -> List<IdeDiag> {
    if List::len(files) == 0 {
        []
    } else {
        [new IdeDiag {
            span: span_of(files),
            message: "checked",
            severity: "info",
            code: Option::Some("OK"),
            hint: Option::None,
            uri: Option::None,
            related: [],
        }]
    }
}
fn toy_symbols(files: List<(Str, Str)>) -> List<IdeSymbol> { [] }
fn toy_refs(files: List<(Str, Str)>) -> List<IdeRef> { [] }
fn toy_hover(files: List<(Str, Str)>, uri: Str, off: U64) -> Option<IdeHover> {
    Option::Some(new IdeHover {
        markdown: uri,
        span: Option::None,
        uri: Option::Some(uri),
    })
}
fn fmt_bang(src: Str) -> Str { Str::concat(src, "!") }
fn fake_digest(x: U64) -> U64 { x }

pub machine ToyIde : IdeCore, IdeHoverProvider, IdeFormatProvider {
    rule diag = toy_diag;
    rule symbols = toy_symbols;
    rule refs = toy_refs;
    rule hover = toy_hover;
    rule fmt = fmt_bang;
}

machine ToyCrypto : Crypto {
    rule digest = fake_digest;
}
"#;

    fn write_demo_project(dir: &Path, name: &str, version: &str) {
        std::fs::write(
            dir.join("kayo.toml"),
            format!(
                "[package]\nname = \"{name}\"\nversion = \"{version}\"\nentry = \"src/main.kayo\"\n\n\
                 [tools]\nide = \"tools/ide.kayo\"\ncounter = \"tools/counter.kayo\"\n"
            ),
        )
        .expect("write kayo.toml");
        std::fs::write(dir.join("src/main.kayo"), WORLD1_MAIN_WITH_HANDLER)
            .expect("write src/main.kayo");
        std::fs::write(dir.join("tools/ide.kayo"), IDE_TOOL_WITH_PRIVATE_MOCK)
            .expect("write tools/ide.kayo");
        std::fs::write(dir.join("tools/counter.kayo"), COUNTER_TOOL_V1)
            .expect("write tools/counter.kayo");
    }

    #[test]
    fn discover_project_tools_finds_pub_handlers_excludes_private_and_world1_and_tracks_digests() {
        let dir = temp_project_dir("discover");
        write_demo_project(&dir, "demo-app", "0.2.0");

        let all = discover_project_tools(&dir, None).expect("discover all tools");
        let found: Vec<(&str, &str, bool)> = all
            .iter()
            .map(|h| (h.info.tool.as_str(), h.info.handler.as_str(), h.info.stateless))
            .collect();
        assert_eq!(
            found,
            vec![
                ("counter", "StatefulCounter", false),
                ("ide", "ToyIde", true),
            ]
        );
        assert!(all.iter().all(|h| h.info.handler != "ToyCrypto"));
        assert!(all.iter().all(|h| h.info.handler != "World1Handler"));

        let only_ide = discover_project_tools(&dir, Some("ide")).expect("discover only ide");
        assert_eq!(only_ide.len(), 1);
        assert_eq!(only_ide[0].info.handler, "ToyIde");

        let counter_before = all
            .iter()
            .find(|h| h.info.handler == "StatefulCounter")
            .expect("StatefulCounter")
            .info
            .effects[0]
            .clone();
        assert_eq!(counter_before.package, "demo-app");
        assert_eq!(counter_before.version, "0.2.0");

        std::fs::write(dir.join("tools/counter.kayo"), COUNTER_TOOL_V2_LAW_ONLY)
            .expect("rewrite tools/counter.kayo with changed law");
        let after = discover_project_tools(&dir, Some("counter")).expect("rediscover counter");
        let counter_after = &after[0].info.effects[0];
        assert_eq!(
            counter_before.contract_digest, counter_after.contract_digest,
            "contract_digest must be invariant to law-only edits"
        );
        assert_ne!(
            counter_before.law_digest, counter_after.law_digest,
            "law_digest must change on law edits"
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn call_tool_rule_core_dispatches_stateless_and_stateful_handlers_with_json_helpers() {
        let dir = temp_project_dir("dispatch");
        write_demo_project(&dir, "dispatch-demo", "0.1.0");
        let handlers = discover_project_tools(&dir, None).expect("discover tools");

        let ide = select_handler_for_effect(&handlers, "IdeFormatProvider", None)
            .expect("select IdeFormatProvider");
        assert!(ide.info.stateless);
        assert_eq!(
            ide.info
                .rules
                .iter()
                .find(|r| r.name == "fmt")
                .and_then(|r| r.synthetic_fn.as_deref()),
            Some(
                kayo_lang_core::lang::tool_contract::synthesized_tool_fn_name("ToyIde", "fmt")
                    .as_str()
            )
        );
        let fmt_json = call_tool_rule_json(
            &ide.core,
            &ide.info,
            "fmt",
            &[json!("hello kayo")],
            NormativeLimits::DEFAULT,
        )
        .expect("call stateless ToyIde::fmt");
        assert_eq!(fmt_json, json!("hello kayo!"));

        let diag_json = call_tool_rule_json(
            &ide.core,
            &ide.info,
            "diag",
            &[json!([["a.toy", "let x = 1;"]])],
            NormativeLimits::DEFAULT,
        )
        .expect("call stateless ToyIde::diag");
        assert_eq!(diag_json[0]["message"], json!("checked"));
        assert_eq!(diag_json[0]["code"], json!("OK"));

        let counter = select_handler_for_effect(&handlers, "Counter", None)
            .expect("select Counter");
        assert!(!counter.info.stateless);
        assert_eq!(counter.info.rules[0].synthetic_fn, None);

        let args1 = json_args_to_vals(&counter.core, &counter.info, "bump", &[json!(5)])
            .expect("decode bump arg");
        let single_val = call_tool_rule_core(
            &counter.core,
            &counter.info,
            "bump",
            &args1,
            NormativeLimits::DEFAULT,
        )
        .expect("single stateful call");
        assert_eq!(val_to_json(&single_val), json!(5));

        let step1 = call_stateful_tool_rule_core(
            &counter.core,
            &counter.info,
            "bump",
            &args1,
            None,
            None,
            NormativeLimits::DEFAULT,
        )
        .expect("stateful step 1");
        assert_eq!(val_to_json(&step1.returned), json!(5));
        assert_eq!(
            step1.next_tapes.get("count").map(val_to_json),
            Some(json!(5))
        );

        let args2 = json_args_to_vals(&counter.core, &counter.info, "bump", &[json!(7)])
            .expect("decode bump arg 2");
        let step2 = call_stateful_tool_rule_core(
            &counter.core,
            &counter.info,
            "bump",
            &args2,
            Some(step1.next_tapes),
            Some(step1.next_state),
            NormativeLimits::DEFAULT,
        )
        .expect("stateful step 2");
        assert_eq!(val_to_json(&step2.returned), json!(12));
        assert_eq!(
            step2.next_tapes.get("count").map(val_to_json),
            Some(json!(12))
        );

        let custom_tapes = json_tapes_to_vals(
            &counter.core,
            &counter.info,
            json!({ "count": 100 }).as_object().expect("json object"),
        )
        .expect("decode custom tapes");
        let step3 = call_stateful_tool_rule_core(
            &counter.core,
            &counter.info,
            "bump",
            &args1,
            Some(custom_tapes),
            None,
            NormativeLimits::DEFAULT,
        )
        .expect("stateful step with custom tapes");
        assert_eq!(val_to_json(&step3.returned), json!(105));

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn select_handler_for_effect_handles_unambiguous_missing_and_ambiguous_cases() {
        let dir = temp_project_dir("select");
        std::fs::write(
            dir.join("kayo.toml"),
            r#"[package]
name = "select-demo"
version = "0.1.0"
entry = "src/main.kayo"

[tools]
fmt_a = "tools/fmt_a.kayo"
fmt_b = "tools/fmt_b.kayo"
"#,
        )
        .expect("write kayo.toml");
        std::fs::write(dir.join("src/main.kayo"), "pub fn noop() -> U8 { 0 }\n")
            .expect("write main.kayo");
        std::fs::write(
            dir.join("tools/fmt_a.kayo"),
            r"
import kayo_ide::ide::{IdeFormatProvider};
fn id_s(s: Str) -> Str { s }
pub machine FmtA : IdeFormatProvider {
    rule fmt = id_s;
}
",
        )
        .expect("write fmt_a.kayo");
        std::fs::write(
            dir.join("tools/fmt_b.kayo"),
            r"
import kayo_ide::ide::{IdeFormatProvider};
fn id_s(s: Str) -> Str { s }
pub machine FmtB : IdeFormatProvider {
    rule fmt = id_s;
}
",
        )
        .expect("write fmt_b.kayo");

        let handlers = discover_project_tools(&dir, None).expect("discover tools");
        assert_eq!(handlers.len(), 2);

        let amb = select_handler_for_effect(&handlers, "IdeFormatProvider", None)
            .expect_err("ambiguous selection must fail");
        assert_eq!(
            amb,
            ToolSelectError::Ambiguous {
                effect: "IdeFormatProvider".to_owned(),
                candidates: vec!["fmt_a::FmtA".to_owned(), "fmt_b::FmtB".to_owned()],
            }
        );

        let chosen = select_handler_for_effect(&handlers, "IdeFormatProvider", Some("FmtB"))
            .expect("explicit handler name disambiguates");
        assert_eq!(chosen.info.handler, "FmtB");
        assert_eq!(chosen.info.tool, "fmt_b");

        let chosen_qual =
            select_handler_for_effect(&handlers, "IdeFormatProvider", Some("fmt_a::FmtA"))
                .expect("tool-qualified explicit handler disambiguates");
        assert_eq!(chosen_qual.info.handler, "FmtA");

        let missing_eff = select_handler_for_effect(&handlers, "IdeCore", None)
            .expect_err("missing effect must fail");
        assert_eq!(
            missing_eff,
            ToolSelectError::NotFound {
                effect: "IdeCore".to_owned(),
                explicit_handler: None,
            }
        );

        let missing_handler =
            select_handler_for_effect(&handlers, "IdeFormatProvider", Some("NoSuchHandler"))
                .expect_err("missing explicit handler must fail");
        assert_eq!(
            missing_handler,
            ToolSelectError::NotFound {
                effect: "IdeFormatProvider".to_owned(),
                explicit_handler: Some("NoSuchHandler".to_owned()),
            }
        );

        let _ = std::fs::remove_dir_all(&dir);
    }
}
