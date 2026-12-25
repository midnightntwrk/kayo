//! Per-refinement `KayoPrelude.Sem` lowering of executable machines.
//!
//! Each refinement `R` gets its own observable interface in `Pkg.Spec`:
//! - `R.Row`: one constructor per `abi` row (or per input rule of the specification machine when
//!   neither side implements an `abi`), carrying the row arguments; `observes` never removes a
//!   row, it only hides answers;
//! - `R.Ret row`: the row's return type;
//! - `R.Ev`: `input row` when the environment calls a row, `answer row value` when an observed
//!   row completes, `done row` when an unobserved row completes, `resume` when the environment
//!   resumes the automatic rules, `refused msg` with the exact refusal reason, plus `emit e` when
//!   every related machine emits the same event type;
//! - `R.Mode`: `idle`, `call row` (a row is pending) and `resume` (automatic rules run);
//! - `R.F := ⟨Unit, fun _ => Unit⟩`: the query carries no call script, so the start
//!   configuration is fixed before the environment chooses any row.
//!
//! Every machine `M` on either side gets `R.M.sem : Sem Iface.empty R.F R.Ev` over
//! `MCfg × R.Mode`, matching `CoreEval`:
//! - `init` starts `idle` in the first declared typestate (`init_machine_state`);
//! - a row runs the first input rule of its name (`invoke_input_rule`): a disabled rule refuses
//!   with `input-rule-not-enabled`, a row with no input rule with `unknown-input-rule`;
//! - `resume` fires the first enabled automatic (paren-less) rule in declaration order
//!   (`try_auto_rules`) until none is enabled (`trace.resume()`, `M::run`);
//! - `ret` ends an idle run with `.ok ()` and a refusal with `refused msg` and the outcome
//!   interned per refinement: `stuck`, `undef` labels and failure codes (`CodeInterner`), with
//!   labels and codes outside the interning mapped to [`UNINTERNED_CODE`], which no
//!   `allow_undef` code ever equals.
//!
//! A rule that times out has no transition, so its machine is never `Total`.
//!
//! Machines that reach an extern hook (directly or through functions) are rejected, and so are
//! refinement-bound parameters over closed machines or equal to the goal.

use super::{
    FIRST_DYNAMIC_UNDEF, SemSide, V2Decl, V2Refinement, V2Sem, V2Using, collect_calls, error,
};
use crate::lang::backend::lean::functions::TypeCtx;
use crate::lang::backend::lean::machine::{emit_machine_types, emit_v2_rule};
use crate::lang::backend::lean::{expr::lean_str_lit, lean_ident, lean_type};
use crate::lang::core_ir::{
    CoreGenericParam, CoreMachine, CoreProgram, CoreRefinement, RuleDecl, TypeExpr, VariantKind,
};
use crate::lang::instantiate::InstantiationSpec;
use crate::lang::span::LangError;
use crate::lang::val::prims::codes;
use crate::lang::val::{FAIL_REFUSAL_PREFIX, STUCK_REFUSAL, UNDEF_REFUSAL_PREFIX};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// Code of every `undef` label and failure name outside a refinement's interning; never
/// assigned by [`intern_undef`] or [`intern_fail`], so no `allow_undef` code equals it.
pub const UNINTERNED_CODE: u16 = u16::MAX;

/// Refusal of a row whose first input rule is not enabled (`invoke_input_rule`).
const INPUT_NOT_ENABLED: &str = "input-rule-not-enabled";

/// Refusal of a row the machine has no input rule for (`invoke_input_rule`).
const UNKNOWN_INPUT: &str = "unknown-input-rule";

/// Minimal rule monad of the v1 machine lowering, without any `@[simp]` registration.
const RULE_PRELUDE: &str = "inductive KayoRule (α : Type) where
  | ok : α → KayoRule α
  | propNone : KayoRule α
  | refused : String → KayoRule α
  | timeout : KayoRule α

instance : Monad KayoRule where
  pure := .ok
  bind r k := match r with
    | .ok v => k v
    | .propNone => .propNone
    | .refused c => .refused c
    | .timeout => .timeout

instance : KayoLift KayoRule where
  kLift
    | .ok v => .ok v
    | .refused c => .refused c
  kRefuse := .refused

def KayoRule.lift {α : Type} : Outcome α → KayoRule α
  | .ok v => .ok v
  | .timeout => .timeout
  | .refused c => .refused c

def KayoRule.unwrap {α : Type} : Option α → KayoRule α
  | some v => .ok v
  | none => .propNone

def kayoDispatch {α : Type} (r : KayoRule α) (rest : Unit → KayoRule α) : KayoRule α :=
  match r with
  | .propNone => rest ()
  | other => other

def kayoInput {α : Type} (r : KayoRule α) : KayoRule α :=
  match r with
  | .propNone => .refused \"input-rule-not-enabled\"
  | other => other

def kayoAuto {σ ε ρ : Type} (r : KayoRule (σ × Option ε × ρ)) : KayoRule (σ × Option ε) :=
  match r with
  | .ok (c, e, _) => .ok (c, e)
  | .propNone => .propNone
  | .refused m => .refused m
  | .timeout => .timeout
";

/// Machine-derived declarations of a package.
#[derive(Default)]
pub(super) struct Lowered {
    /// Exposed declarations appended to `Pkg.Spec`.
    pub spec: Vec<V2Decl>,
    /// Hidden rule functions appended to the Subject section of `Pkg.Impl`.
    pub subject: Vec<V2Decl>,
    /// Generated `Sem` values.
    pub sems: Vec<V2Sem>,
    /// Refinement goals over the generated `Sem` keys.
    pub refinements: Vec<V2Refinement>,
}

#[derive(Clone)]
enum Side<'a> {
    Machine(&'a CoreMachine),
    Param { name: String, abi: TypeExpr },
}

impl Side<'_> {
    fn abi(&self) -> Option<&TypeExpr> {
        match self {
            Side::Machine(m) => m.abi.as_ref(),
            Side::Param { abi, .. } => Some(abi),
        }
    }
}

struct Row {
    name: String,
    params: Vec<TypeExpr>,
    ret: TypeExpr,
}

/// Whether `r` is an input rule (`rule name(…)`), callable by name; every other rule is
/// automatic.
fn is_input(r: &RuleDecl) -> bool {
    r.has_input_parens || r.input.is_some()
}

/// The rule a row named `name` runs on `m`: the first input rule of that name.
fn input_rule<'a>(m: &'a CoreMachine, name: &str) -> Option<(usize, &'a RuleDecl)> {
    m.rules
        .iter()
        .enumerate()
        .find(|(_, r)| r.name == name && is_input(r))
}

fn has_auto(m: &CoreMachine) -> bool {
    m.rules.iter().any(|r| !is_input(r))
}

fn resolve_side<'a>(
    core: &'a CoreProgram,
    generics: &[CoreGenericParam],
    ty: &TypeExpr,
    refinement: &str,
) -> Result<Side<'a>, LangError> {
    let TypeExpr::Named(name, args) = ty else {
        return Err(error(format!(
            "refinement `{refinement}` relates {ty:?}, which is not a machine"
        )));
    };
    if args.is_empty() {
        for g in generics {
            if let CoreGenericParam::Type { name: p, abi_bound } = g
                && p == name
            {
                let abi = abi_bound.clone().ok_or_else(|| {
                    error(format!(
                        "refinement `{refinement}` parameter `{p}` needs an `abi` bound to be a machine"
                    ))
                })?;
                return Ok(Side::Param {
                    name: p.clone(),
                    abi,
                });
            }
        }
    }
    let target = if args.is_empty() {
        name.clone()
    } else {
        InstantiationSpec::machine(name.clone(), args.clone()).mangled_name()
    };
    let m = core
        .machines
        .iter()
        .find(|m| m.name == target)
        .ok_or_else(|| {
            error(format!(
                "refinement `{refinement}` names machine `{target}`, which has no closed instance"
            ))
        })?;
    if !m.generic_params.is_empty() {
        return Err(error(format!(
            "refinement `{refinement}` names generic machine `{}` without arguments",
            m.name
        )));
    }
    if !m.hooks.is_empty() {
        return Err(error(format!(
            "kayo2lean v2 does not lower machine `{}` with extern hooks into a Sem yet",
            m.name
        )));
    }
    Ok(Side::Machine(m))
}

fn abi_rows(core: &CoreProgram, abi: &TypeExpr) -> Result<Vec<Row>, LangError> {
    let TypeExpr::Named(name, args) = abi else {
        return Err(error(format!("{abi:?} is not an abi")));
    };
    let iface = core
        .abis
        .iter()
        .find(|a| &a.name == name && a.kind == crate::lang::core_ir::IfaceKind::Abi)
        .ok_or_else(|| error(format!("unknown abi `{name}`")))?;
    let params: Vec<String> = iface
        .generic_params
        .iter()
        .map(|g| g.name().to_owned())
        .collect();
    if params.len() != args.len() {
        return Err(error(format!(
            "abi `{name}` takes {} arguments, got {}",
            params.len(),
            args.len()
        )));
    }
    let subst = |t: &TypeExpr| {
        let mut t = t.clone();
        crate::lang::resolve::substitute(&mut t, &params, args)
            .map_err(|e| e.at(crate::lang::span::Span::default()))?;
        Ok::<_, LangError>(t)
    };
    let mut rows: Vec<Row> = iface
        .fns
        .iter()
        .map(|f| {
            Ok::<_, LangError>(Row {
                name: f.name.clone(),
                params: f.params.iter().map(|p| subst(&p.ty)).collect::<Result<_, _>>()?,
                ret: subst(&f.ret_ty)?,
            })
        })
        .collect::<Result<_, _>>()?;
    for r in &iface.rules {
        rows.push(Row {
            name: r.name.clone(),
            params: r.params.iter().map(|p| subst(&p.ty)).collect::<Result<_, _>>()?,
            ret: r.ret_ty.as_ref().map_or(Ok(TypeExpr::Unit), subst)?,
        });
    }
    Ok(rows)
}

fn rule_params(r: &RuleDecl) -> Vec<TypeExpr> {
    r.input
        .iter()
        .chain(&r.extra_inputs)
        .map(|(_, t)| t.clone())
        .collect()
}

/// Rows of a machine without an `abi`: its input rules, the first of each name.
fn rule_rows(m: &CoreMachine) -> Vec<Row> {
    let mut rows: Vec<Row> = Vec::new();
    for r in m.rules.iter().filter(|r| is_input(r)) {
        if rows.iter().all(|x| x.name != r.name) {
            rows.push(Row {
                name: r.name.clone(),
                params: rule_params(r),
                ret: r.ret_ty.clone().unwrap_or(TypeExpr::Unit),
            });
        }
    }
    rows
}

/// Every callable row of refinement `r`, and the names of the rows whose answers it observes.
fn interface_rows(
    core: &CoreProgram,
    r: &CoreRefinement,
    imp: &Side<'_>,
    spec: &Side<'_>,
) -> Result<(Vec<Row>, BTreeSet<String>), LangError> {
    let rows = match (imp.abi(), spec.abi()) {
        (Some(a), Some(b)) if a == b => abi_rows(core, a)?,
        (None, None) => match spec {
            Side::Machine(m) => rule_rows(m),
            Side::Param { .. } => unreachable!("a parameter side always has an abi"),
        },
        (a, b) => {
            return Err(error(format!(
                "refinement `{}` relates machines of different abis ({a:?} vs {b:?})",
                r.name
            )));
        }
    };
    if r.observes.is_empty() {
        let observed = rows.iter().map(|row| row.name.clone()).collect();
        return Ok((rows, observed));
    }
    for o in &r.observes {
        if !rows.iter().any(|row| &row.name == o) {
            return Err(error(format!(
                "refinement `{}` observes `{o}`, which is not a row of its interface",
                r.name
            )));
        }
    }
    let observed = r.observes.iter().cloned().collect();
    Ok((rows, observed))
}

fn check_rows(m: &CoreMachine, rows: &[Row], refinement: &str) -> Result<(), LangError> {
    for row in rows {
        match input_rule(m, &row.name) {
            Some((_, r)) => {
                let ret = r.ret_ty.clone().unwrap_or(TypeExpr::Unit);
                if rule_params(r) != row.params || ret != row.ret {
                    return Err(error(format!(
                        "rule `{}` of machine `{}` does not match the signature of row `{}` in refinement `{refinement}`",
                        r.name, m.name, row.name
                    )));
                }
            }
            None if m.rules.iter().any(|r| r.name == row.name) => {}
            None => {
                return Err(error(format!(
                    "machine `{}` has no rule `{}` of the interface of refinement `{refinement}`",
                    m.name, row.name
                )));
            }
        }
    }
    Ok(())
}

/// What the rules of a machine reach through calls.
#[derive(Default)]
struct Reached {
    fns: BTreeSet<String>,
    /// `undef` labels.
    labels: BTreeSet<String>,
    /// Statically known failure names.
    fails: BTreeSet<String>,
    /// First extern hook (or machine runner) reached, if any.
    hook: Option<String>,
}

fn scan(v: &serde_json::Value, out: &mut Reached) {
    match v {
        serde_json::Value::Object(map) => {
            if let Some(hook) = map.get("Hook")
                && let Some(effect) = hook.get("effect").and_then(serde_json::Value::as_str)
            {
                let op = hook
                    .get("op")
                    .and_then(serde_json::Value::as_str)
                    .unwrap_or_default();
                if effect == "undef" {
                    out.labels.insert(op.to_owned());
                } else if out.hook.is_none() {
                    out.hook = Some(format!("extern hook `{effect}::{op}`"));
                }
            }
            if map.contains_key("MachineRun") && out.hook.is_none() {
                out.hook = Some("a nested machine run".to_owned());
            }
            map.values().for_each(|c| scan(c, out));
        }
        serde_json::Value::Array(items) => items.iter().for_each(|c| scan(c, out)),
        _ => {}
    }
}

/// Functions reachable from the rules of `m`, the `undef` labels and failure names they reach,
/// and whether they reach an extern hook.
fn reach(core: &CoreProgram, m: &CoreMachine) -> Reached {
    let mut out = Reached::default();
    let mut stack = Vec::new();
    if let Ok(v) = serde_json::to_value(&m.rules) {
        scan(&v, &mut out);
        collect_calls(&v, &mut stack);
    }
    while let Some(name) = stack.pop() {
        let Some(f) = core.fns.iter().find(|f| f.name == name) else {
            continue;
        };
        if !out.fns.insert(name.clone()) {
            continue;
        }
        if let Some(ef) = core.fn_effects.get(&name) {
            if ef.uses_hooks && out.hook.is_none() {
                out.hook = Some(format!("function `{name}`, which uses extern hooks"));
            }
            for code in &ef.refusal_codes {
                match code.strip_prefix(UNDEF_REFUSAL_PREFIX) {
                    Some(label) => {
                        out.labels.insert(label.to_owned());
                    }
                    None => {
                        out.fails.insert(code.clone());
                    }
                }
            }
        }
        for expr in f.requires.iter().chain(&f.decreases).chain([&f.body]) {
            if let Ok(v) = serde_json::to_value(expr) {
                scan(&v, &mut out);
                collect_calls(&v, &mut stack);
            }
        }
    }
    out
}

/// Interned `undef` codes: well-known `undef` is `0`, every other label follows
/// [`FIRST_DYNAMIC_UNDEF`] in sorted order, never reaching [`UNINTERNED_CODE`].
///
/// # Errors
/// Returns an error when the labels exceed the `UInt16` code space.
pub(super) fn intern_undef<'a>(
    labels: impl IntoIterator<Item = &'a str>,
) -> Result<BTreeMap<String, u16>, LangError> {
    let labels: BTreeSet<&str> = labels.into_iter().collect();
    let mut out = BTreeMap::new();
    let mut next = Some(FIRST_DYNAMIC_UNDEF);
    for label in labels {
        let code = if label == "undef" {
            0
        } else {
            let code = next.ok_or_else(|| error("more undef labels than UInt16 codes"))?;
            next = code.checked_add(1).filter(|c| *c != UNINTERNED_CODE);
            code
        };
        out.insert(label.to_owned(), code);
    }
    Ok(out)
}

/// Interned failure codes: the well-known table of `CodeInterner`, then every other name from
/// `FIRST_DYNAMIC` in sorted order, never reaching [`UNINTERNED_CODE`].
///
/// # Errors
/// Returns an error when the names exceed the `UInt16` code space.
pub(super) fn intern_fail<'a>(
    names: impl IntoIterator<Item = &'a str>,
) -> Result<BTreeMap<String, u16>, LangError> {
    let mut out: BTreeMap<String, u16> = codes::WELL_KNOWN
        .iter()
        .map(|(c, n)| ((*n).to_owned(), *c))
        .collect();
    let names: BTreeSet<&str> = names
        .into_iter()
        .map(|n| n.strip_prefix(FAIL_REFUSAL_PREFIX).unwrap_or(n))
        .filter(|n| *n != STUCK_REFUSAL && !n.starts_with(UNDEF_REFUSAL_PREFIX))
        .collect();
    let mut next = Some(codes::FIRST_DYNAMIC);
    for name in names {
        if out.contains_key(name) {
            continue;
        }
        let code = next.ok_or_else(|| error("more failure names than UInt16 codes"))?;
        next = code.checked_add(1).filter(|c| *c != UNINTERNED_CODE);
        out.insert(name.to_owned(), code);
    }
    Ok(out)
}

/// Refusal codes of one refinement.
struct Codes {
    undef: BTreeMap<String, u16>,
    fail: BTreeMap<String, u16>,
}

fn ev_type(m: &CoreMachine) -> String {
    m.emits
        .as_ref()
        .map_or_else(|| "Unit".to_owned(), lean_type)
}

fn row_args(row: &Row) -> String {
    (0..row.params.len()).fold(String::new(), |mut s, i| {
        let _ = write!(s, " a{i}");
        s
    })
}

fn row_pattern(row: &Row) -> String {
    format!(".{}{}", lean_ident(&row.name), row_args(row))
}

/// Shape of one refinement interface.
struct Shape<'a> {
    ns: &'a str,
    rows: &'a [Row],
    observed: &'a BTreeSet<String>,
    emits: Option<&'a TypeExpr>,
    auto: bool,
}

/// `obs row v`: the answer event of an observed row, `done row` for any other row.
fn obs_source(out: &mut String, ns: &str, rows: &[Row], observed: &BTreeSet<String>) {
    if rows.is_empty() {
        let _ = writeln!(
            out,
            "def {ns}.obs (row : {ns}.Row) (_ : {ns}.Ret row) : {ns}.Ev := nomatch row\n"
        );
    } else if rows.iter().all(|row| observed.contains(&row.name)) {
        let _ = writeln!(
            out,
            "def {ns}.obs (row : {ns}.Row) (v : {ns}.Ret row) : {ns}.Ev := .answer row v\n"
        );
    } else {
        let _ = writeln!(
            out,
            "def {ns}.obs : (row : {ns}.Row) → {ns}.Ret row → {ns}.Ev"
        );
        for row in rows {
            let pat = row_pattern(row);
            if observed.contains(&row.name) {
                let _ = writeln!(out, "  | {pat}, v => .answer ({pat}) v");
            } else {
                let _ = writeln!(out, "  | {pat}, _ => .done ({pat})");
            }
        }
        out.push('\n');
    }
}

/// `outcome msg`: the interned `Out` of refusal reason `msg`.
fn outcome_source(out: &mut String, ns: &str, codes: &Codes) {
    let _ = writeln!(
        out,
        "def {ns}.outcome (msg : String) : KayoPrelude.Out Unit :=\n  match msg with\n  | {} => .stuck",
        lean_str_lit(STUCK_REFUSAL)
    );
    for (label, code) in &codes.undef {
        let _ = writeln!(
            out,
            "  | {} => .undef {code}",
            lean_str_lit(&format!("{UNDEF_REFUSAL_PREFIX}{label}"))
        );
    }
    for (name, code) in &codes.fail {
        let _ = writeln!(
            out,
            "  | {} => .fail {code}\n  | {} => .fail {code}",
            lean_str_lit(name),
            lean_str_lit(&format!("{FAIL_REFUSAL_PREFIX}{name}"))
        );
    }
    let _ = writeln!(
        out,
        "  | _ => if msg.startsWith {} then .undef {UNINTERNED_CODE} else .fail {UNINTERNED_CODE}",
        lean_str_lit(UNDEF_REFUSAL_PREFIX)
    );
}

fn interface_source(shape: &Shape<'_>, codes: &Codes) -> String {
    let Shape {
        ns,
        rows,
        observed,
        emits,
        auto,
    } = *shape;
    let mut out = String::new();
    if rows.is_empty() {
        let _ = writeln!(out, "inductive {ns}.Row : Type\n");
        let _ = writeln!(out, "def {ns}.Ret (row : {ns}.Row) : Type := nomatch row\n");
    } else {
        let _ = writeln!(out, "inductive {ns}.Row where");
        for row in rows {
            let _ = write!(out, "  | {}", lean_ident(&row.name));
            for (i, t) in row.params.iter().enumerate() {
                let _ = write!(out, " (a{i} : {})", lean_type(t));
            }
            out.push('\n');
        }
        let _ = writeln!(out, "\ndef {ns}.Ret : {ns}.Row → Type");
        for row in rows {
            let _ = writeln!(
                out,
                "  | .{}{} => {}",
                lean_ident(&row.name),
                " _".repeat(row.params.len()),
                lean_type(&row.ret)
            );
        }
        out.push('\n');
    }
    let _ = writeln!(
        out,
        "inductive {ns}.Ev where\n  | input (row : {ns}.Row)\n  | answer (row : {ns}.Row) (value : {ns}.Ret row)\n  | done (row : {ns}.Row)"
    );
    if auto {
        let _ = writeln!(out, "  | resume");
    }
    let _ = writeln!(out, "  | refused (msg : String)");
    if let Some(e) = emits {
        let _ = writeln!(out, "  | emit (event : {})", lean_type(e));
    }
    let _ = writeln!(
        out,
        "\ninductive {ns}.Mode where\n  | idle\n  | call (row : {ns}.Row)"
    );
    if auto {
        let _ = writeln!(out, "  | resume");
    }
    let _ = writeln!(
        out,
        "\ndef {ns}.F : KayoPrelude.Iface := ⟨Unit, fun _ => Unit⟩\n"
    );
    obs_source(&mut out, ns, rows, observed);
    outcome_source(&mut out, ns, codes);
    out
}

fn rule_fn(m: &CoreMachine, idx: usize) -> String {
    format!("{}_v2rule_{}_{idx}", m.name, m.rules[idx].name)
}

/// `init` condition on the machine configuration: the first declared typestate.
fn init_state(m: &CoreMachine) -> Result<Option<String>, LangError> {
    let Some(first) = m.states.first() else {
        return Ok(None);
    };
    if !matches!(first.kind, VariantKind::Unit) {
        return Err(error(format!(
            "machine `{}` starts in typestate `{}`, which carries a payload",
            m.name, first.name
        )));
    }
    Ok(Some(format!("s.1.state = .{}", first.name)))
}

/// Well-formedness of configuration values: every `KayoMap` / `KayoSet` reachable from a tape is
/// strictly sorted (`KayoMap.WF` / `KayoSet.WF`), matching the canonical `BTreeMap` / `BTreeSet`
/// values `CoreEval` produces.
/// Variants of a data type with their named (or positional, unnamed) fields; a struct is one
/// unnamed variant.
type Variants = Vec<(String, Vec<(String, TypeExpr)>)>;

struct Wf<'a> {
    core: &'a CoreProgram,
    visiting: Vec<TypeExpr>,
    fresh: usize,
}

fn conj(parts: Vec<String>) -> Option<String> {
    match parts.len() {
        0 => None,
        1 => parts.into_iter().next(),
        _ => Some(format!("({})", parts.join(" ∧ "))),
    }
}

impl<'a> Wf<'a> {
    fn new(core: &'a CoreProgram) -> Self {
        Self {
            core,
            visiting: Vec::new(),
            fresh: 0,
        }
    }

    fn var(&mut self) -> String {
        self.fresh += 1;
        format!("__wf{}", self.fresh)
    }

    fn machine(&self, ty: &TypeExpr) -> Option<&'a CoreMachine> {
        let TypeExpr::Named(mn, _) = ty else {
            return None;
        };
        self.core.machines.iter().find(|m| &m.name == mn)
    }

    fn data(&self, name: &str, args: &[TypeExpr]) -> Option<Variants> {
        let fields = |params: &[String], fs: Vec<(String, TypeExpr)>| {
            fs.into_iter()
                .map(|(n, t)| (n, crate::lang::resolve::member_type(&t, params, args)))
                .collect::<Vec<_>>()
        };
        if let Some(s) = self.core.structs.iter().find(|s| s.name == name) {
            let fs = s
                .fields
                .iter()
                .map(|f| (f.name.clone(), f.ty.clone()))
                .collect();
            return Some(vec![(String::new(), fields(&s.generic_param_names(), fs))]);
        }
        let e = self.core.enums.iter().find(|e| e.name == name)?;
        Some(
            e.variants
                .iter()
                .map(|v| {
                    (
                        v.name.clone(),
                        fields(&e.generic_param_names(), variant_fields(&v.kind)),
                    )
                })
                .collect(),
        )
    }

    /// `WF` of a step record of machine `m` bound to `t`.
    fn step_rec(&mut self, m: &CoreMachine, t: &str) -> Result<Option<String>, LangError> {
        let mut parts = Vec::new();
        for tape in &m.tapes {
            parts.extend(self.of(&tape.ty, &format!("{t}.tapes.{}", lean_ident(&tape.name)))?);
        }
        if !m.states.is_empty() {
            let variants = m
                .states
                .iter()
                .map(|v| (v.name.clone(), variant_fields(&v.kind)))
                .collect::<Vec<_>>();
            parts.extend(self.variants(&variants, &format!("{t}.state"))?);
        }
        if let Some(ev) = &m.emits {
            parts.extend(self.of(
                &TypeExpr::Option(Box::new(ev.clone())),
                &format!("{t}.event"),
            )?);
        }
        Ok(conj(parts))
    }

    fn variants(
        &mut self,
        variants: &[(String, Vec<(String, TypeExpr)>)],
        t: &str,
    ) -> Result<Option<String>, LangError> {
        let mut parts = Vec::new();
        for (ctor, fields) in variants {
            let names: Vec<String> = fields.iter().map(|_| self.var()).collect();
            let mut inner = Vec::new();
            for ((_, ty), n) in fields.iter().zip(&names) {
                inner.extend(self.of(ty, n)?);
            }
            let Some(inner) = conj(inner) else {
                continue;
            };
            let mut binders = String::new();
            let mut args = String::new();
            for ((_, ty), n) in fields.iter().zip(&names) {
                let _ = write!(binders, " ({n} : {})", lean_type(ty));
                let _ = write!(args, " {n}");
            }
            parts.push(format!("(∀{binders}, {t} = .{ctor}{args} → {inner})"));
        }
        Ok(conj(parts))
    }

    /// `WF` of the value `t : ty`, or `None` when no map or set is reachable from `ty`.
    ///
    /// # Errors
    /// Returns an error for a recursive type or a `Pool` of machines that reaches a map or set.
    #[expect(
        clippy::too_many_lines,
        reason = "one arm per type constructor that can reach a map or set"
    )]
    fn of(&mut self, ty: &TypeExpr, t: &str) -> Result<Option<String>, LangError> {
        if !self.reaches_collection(ty, &mut Vec::new()) {
            return Ok(None);
        }
        Ok(match ty {
            TypeExpr::Map(k, v) => {
                let p = self.var();
                let mut parts = vec![format!("KayoMap.WF {t}")];
                let inner = conj(
                    [
                        self.of(k, &format!("{p}.1"))?,
                        self.of(v, &format!("{p}.2"))?,
                    ]
                    .into_iter()
                    .flatten()
                    .collect(),
                );
                if let Some(inner) = inner {
                    parts.push(format!("(∀ {p} ∈ {t}.entries, {inner})"));
                }
                conj(parts)
            }
            TypeExpr::Set(a) => {
                let x = self.var();
                let mut parts = vec![format!("KayoSet.WF {t}")];
                if let Some(inner) = self.of(a, &x)? {
                    parts.push(format!("(∀ {x} ∈ {t}.elems, {inner})"));
                }
                conj(parts)
            }
            TypeExpr::Pool(inner) => match inner.as_ref() {
                TypeExpr::Named(..) => {
                    return Err(error(format!(
                        "kayo2lean v2 does not lower a `Pool<{}>` tape into a Sem configuration",
                        lean_type(inner)
                    )));
                }
                other => self.of(
                    &TypeExpr::Map(Box::new(TypeExpr::U64), Box::new(other.clone())),
                    t,
                )?,
            },
            TypeExpr::List(a) => {
                let x = self.var();
                self.of(a, &x)?
                    .map(|inner| format!("(∀ {x} ∈ {t}, {inner})"))
            }
            TypeExpr::Trace(m) => match self.machine(m) {
                Some(mach) => {
                    let x = self.var();
                    self.enter(ty)?;
                    let inner = self.step_rec(mach, &x)?;
                    self.visiting.pop();
                    inner.map(|inner| format!("(∀ {x} ∈ {t}, {inner})"))
                }
                None => self.of(&TypeExpr::List(m.clone()), t)?,
            },
            TypeExpr::Option(a) => {
                let x = self.var();
                self.of(a, &x)?
                    .map(|inner| format!("(∀ {x} : {}, {t} = some {x} → {inner})", lean_type(a)))
            }
            TypeExpr::Result(ok, err) => {
                let (x, y) = (self.var(), self.var());
                let mut parts = Vec::new();
                if let Some(inner) = self.of(ok, &x)? {
                    parts.push(format!(
                        "(∀ {x} : {}, {t} = Except.ok {x} → {inner})",
                        lean_type(ok)
                    ));
                }
                if let Some(inner) = self.of(err, &y)? {
                    parts.push(format!(
                        "(∀ {y} : {}, {t} = Except.error {y} → {inner})",
                        lean_type(err)
                    ));
                }
                conj(parts)
            }
            TypeExpr::Tuple(a, b, _) => conj(
                [
                    self.of(a, &format!("{t}.1"))?,
                    self.of(b, &format!("{t}.2"))?,
                ]
                .into_iter()
                .flatten()
                .collect(),
            ),
            TypeExpr::Named(n, args) => {
                if let Some(mn) = n.strip_suffix("__Step")
                    && let Some(mach) = self.core.machines.iter().find(|m| m.name == mn)
                {
                    self.enter(ty)?;
                    let inner = self.step_rec(mach, t)?;
                    self.visiting.pop();
                    inner
                } else if let Some(variants) = self.data(n, args) {
                    self.enter(ty)?;
                    let inner = if self.core.structs.iter().any(|s| &s.name == n) {
                        let mut parts = Vec::new();
                        for (f, fty) in &variants[0].1 {
                            parts.extend(self.of(fty, &format!("{t}.{}", lean_ident(f)))?);
                        }
                        conj(parts)
                    } else {
                        self.variants(&variants, t)?
                    };
                    self.visiting.pop();
                    inner
                } else {
                    None
                }
            }
            _ => None,
        })
    }

    fn enter(&mut self, ty: &TypeExpr) -> Result<(), LangError> {
        if self.visiting.contains(ty) {
            return Err(error(format!(
                "kayo2lean v2 does not lower the recursive type `{}` into a Sem configuration: it reaches a `Map` or `Set` whose well-formedness `init` must constrain",
                lean_type(ty)
            )));
        }
        self.visiting.push(ty.clone());
        Ok(())
    }

    /// Whether a `Map`, `Set` or `Pool` is reachable from `ty`.
    fn reaches_collection(&self, ty: &TypeExpr, seen: &mut Vec<TypeExpr>) -> bool {
        match ty {
            TypeExpr::Map(..) | TypeExpr::Set(..) | TypeExpr::Pool(..) => true,
            TypeExpr::Option(a) | TypeExpr::List(a) => self.reaches_collection(a, seen),
            TypeExpr::Result(a, b) | TypeExpr::Tuple(a, b, _) => {
                self.reaches_collection(a, seen) || self.reaches_collection(b, seen)
            }
            TypeExpr::Trace(m) => match self.machine(m) {
                Some(mach) => {
                    if seen.contains(ty) {
                        return false;
                    }
                    seen.push(ty.clone());
                    self.machine_reaches(mach, seen)
                }
                None => self.reaches_collection(m, seen),
            },
            TypeExpr::Named(n, args) => {
                if seen.contains(ty) {
                    return false;
                }
                seen.push(ty.clone());
                if let Some(mn) = n.strip_suffix("__Step")
                    && let Some(mach) = self.core.machines.iter().find(|m| m.name == mn)
                {
                    return self.machine_reaches(mach, seen);
                }
                self.data(n, args).is_some_and(|variants| {
                    variants
                        .iter()
                        .flat_map(|(_, fs)| fs)
                        .any(|(_, fty)| self.reaches_collection(fty, seen))
                })
            }
            _ => false,
        }
    }

    fn machine_reaches(&self, m: &CoreMachine, seen: &mut Vec<TypeExpr>) -> bool {
        m.tapes.iter().any(|t| self.reaches_collection(&t.ty, seen))
            || m.states
                .iter()
                .flat_map(|v| variant_fields(&v.kind))
                .any(|(_, fty)| self.reaches_collection(&fty, seen))
            || m.emits
                .as_ref()
                .is_some_and(|e| self.reaches_collection(e, seen))
    }
}

fn variant_fields(kind: &VariantKind) -> Vec<(String, TypeExpr)> {
    match kind {
        VariantKind::Unit => Vec::new(),
        VariantKind::Tuple(ts) => ts.iter().map(|t| (String::new(), t.clone())).collect(),
        VariantKind::Struct(fs) => fs.iter().map(|f| (f.name.clone(), f.ty.clone())).collect(),
    }
}

/// Well-formedness of a configuration of `m`: every map and set reachable from a tape is
/// canonical. `None` when no tape reaches a map or set.
fn cfg_wf(core: &CoreProgram, m: &CoreMachine) -> Result<Option<String>, LangError> {
    let mut wf = Wf::new(core);
    let mut parts = Vec::new();
    for tape in &m.tapes {
        parts.extend(wf.of(&tape.ty, &format!("c.tapes.{}", lean_ident(&tape.name)))?);
    }
    Ok(conj(parts))
}

/// `init` of `m`'s `Sem`, appending the configuration well-formedness predicate it uses to `out`.
fn init_cond(
    core: &CoreProgram,
    m: &CoreMachine,
    key: &str,
    out: &mut String,
) -> Result<String, LangError> {
    let mn = &m.name;
    let mut init = match init_state(m)? {
        Some(state) => format!("s.2 = .idle ∧ {state}"),
        None => "s.2 = .idle".to_owned(),
    };
    if let Some(wf) = cfg_wf(core, m)? {
        let _ = writeln!(out, "\ndef {key}.wf (c : {mn}Cfg) : Prop :=\n  {wf}");
        let _ = write!(init, " ∧ {key}.wf s.1");
    }
    Ok(init)
}

fn sem_source(core: &CoreProgram, shape: &Shape<'_>, m: &CoreMachine) -> Result<String, LangError> {
    let Shape {
        ns,
        rows,
        emits,
        auto,
        ..
    } = *shape;
    let mn = &m.name;
    let key = format!("{ns}.{}", lean_ident(mn));
    let ev = ev_type(m);
    let mut out = if rows.is_empty() {
        format!(
            "def {key}.call (c : {mn}Cfg) (row : {ns}.Row) : KayoRule ({mn}Cfg × Option ({ev}) × {ns}.Ret row) :=\n  nomatch row\n"
        )
    } else {
        format!(
            "def {key}.call (c : {mn}Cfg) : (row : {ns}.Row) → KayoRule ({mn}Cfg × Option ({ev}) × {ns}.Ret row)\n"
        )
    };
    for row in rows {
        let body = match input_rule(m, &row.name) {
            Some((idx, _)) => format!(
                "kayoInput ({} __KayoHooks.empty c{})",
                rule_fn(m, idx),
                row_args(row)
            ),
            None => format!(".refused {}", lean_str_lit(UNKNOWN_INPUT)),
        };
        let _ = writeln!(out, "  | {} => {body}", row_pattern(row));
    }
    if auto {
        let mut chain = ".propNone".to_owned();
        for (idx, _) in m
            .rules
            .iter()
            .enumerate()
            .filter(|(_, r)| !is_input(r))
            .rev()
        {
            let call = format!("kayoAuto ({} __KayoHooks.empty c)", rule_fn(m, idx));
            chain = if chain == ".propNone" {
                call
            } else {
                format!("kayoDispatch ({call}) (fun _ => {chain})")
            };
        }
        let _ = writeln!(
            out,
            "\ndef {key}.auto (c : {mn}Cfg) : KayoRule ({mn}Cfg × Option ({ev})) :=\n  {chain}"
        );
    }
    let evs = if emits.is_some() {
        format!("ev.toList.map {ns}.Ev.emit ++ ")
    } else {
        String::new()
    };
    let evs_only = if emits.is_some() {
        format!("ev.toList.map {ns}.Ev.emit")
    } else {
        "[]".to_owned()
    };
    let init = init_cond(core, m, &key, &mut out)?;
    let (auto_steps, auto_ret) = if auto {
        (
            format!(
                " ∨
    (s.2 = .idle ∧ s' = (s.1, .resume) ∧ es = [{ns}.Ev.resume]) ∨
    (∃ (c' : {mn}Cfg) (ev : Option ({ev})),
      s.2 = .resume ∧ {key}.auto s.1 = .ok (c', ev) ∧ s' = (c', .resume) ∧ es = {evs_only}) ∨
    (s.2 = .resume ∧ {key}.auto s.1 = .propNone ∧ s' = (s.1, .idle) ∧ es = [])"
            ),
            format!(" ∨\n        (s.2 = .resume ∧ {key}.auto s.1 = .refused msg)"),
        )
    } else {
        (String::new(), String::new())
    };
    let _ = write!(
        out,
        "\ndef {key}.sem : KayoPrelude.Sem KayoPrelude.Iface.empty {ns}.F {ns}.Ev where
  St := {mn}Cfg × {ns}.Mode
  init _ s := {init}
  step s es s' :=
    (∃ row : {ns}.Row, s.2 = .idle ∧ s' = (s.1, .call row) ∧ es = [{ns}.Ev.input row]) ∨
    (∃ (row : {ns}.Row) (c' : {mn}Cfg) (ev : Option ({ev})) (v : {ns}.Ret row),
      s.2 = .call row ∧ {key}.call s.1 row = .ok (c', ev, v) ∧ s' = (c', .idle) ∧
        es = {evs}[{ns}.obs row v]){auto_steps}
  ret _ s es o :=
    (s.2 = .idle ∧ es = [] ∧ o = .ok ()) ∨
    ∃ msg, es = [{ns}.Ev.refused msg] ∧ o = {ns}.outcome msg ∧
      ((∃ row : {ns}.Row, s.2 = .call row ∧ {key}.call s.1 row = .refused msg){auto_ret})
  abort _ _ _ := False
  call _ _ q _ := nomatch q
  afterCall q _ _ _ := nomatch q
"
    );
    Ok(out)
}

struct Plan<'a> {
    r: &'a CoreRefinement,
    imp: Side<'a>,
    spec: Side<'a>,
    bounds: Vec<(String, Side<'a>, Side<'a>)>,
}

impl<'a> Plan<'a> {
    fn new(core: &'a CoreProgram, r: &'a CoreRefinement) -> Result<Self, LangError> {
        let imp = resolve_side(core, &r.generic_params, &r.impl_ty, &r.name)?;
        let spec = resolve_side(core, &r.generic_params, &r.spec_ty, &r.name)?;
        let mut bounds = Vec::new();
        for g in &r.generic_params {
            match g {
                CoreGenericParam::ConstNat { name, .. } => {
                    return Err(error(format!(
                        "kayo2lean v2 does not lower const-generic refinement `{}<{name}>` yet",
                        r.name
                    )));
                }
                CoreGenericParam::RefBound {
                    name,
                    impl_ty,
                    spec_ty,
                } => {
                    let bi = resolve_side(core, &r.generic_params, impl_ty, &r.name)?;
                    let bs = resolve_side(core, &r.generic_params, spec_ty, &r.name)?;
                    if matches!((&bi, &bs), (Side::Machine(_), Side::Machine(_))) {
                        return Err(error(format!(
                            "refinement `{}` bounds `{name}` over closed machines `{}` => `{}`; an unproved hypothesis between closed machines is not a refinement goal (state it as its own refinement)",
                            r.name,
                            side_key("", &bi).trim_start_matches('.'),
                            side_key("", &bs).trim_start_matches('.'),
                        )));
                    }
                    if side_key("", &bi) == side_key("", &imp)
                        && side_key("", &bs) == side_key("", &spec)
                    {
                        return Err(error(format!(
                            "refinement `{}` bounds `{name}` by its own goal",
                            r.name
                        )));
                    }
                    bounds.push((name.clone(), bi, bs));
                }
                CoreGenericParam::Type { .. } => {}
            }
        }
        Ok(Self {
            r,
            imp,
            spec,
            bounds,
        })
    }

    /// Every side with whether it is a specification side, in statement order.
    fn sides(&self) -> Vec<(&Side<'a>, bool)> {
        let mut out = vec![(&self.imp, false), (&self.spec, true)];
        out.extend(
            self.bounds
                .iter()
                .flat_map(|(_, i, s)| [(i, false), (s, true)]),
        );
        out
    }

    fn machines(&self) -> impl Iterator<Item = &'a CoreMachine> + '_ {
        self.sides().into_iter().filter_map(|(side, _)| match side {
            Side::Machine(m) => Some(*m),
            Side::Param { .. } => None,
        })
    }

    /// The event type every related machine emits.
    fn event(&self) -> Result<Option<&'a TypeExpr>, LangError> {
        let mut events = self.machines().map(|m| m.emits.as_ref());
        let first = events.next().flatten();
        if events.any(|e| e != first) {
            return Err(error(format!(
                "refinement `{}` relates machines that emit different event types",
                self.r.name
            )));
        }
        Ok(first)
    }

    fn goal(&self, pkg: &str, ns: &str, undef: BTreeMap<String, u16>) -> V2Refinement {
        let iface = format!("KayoPrelude.Sem KayoPrelude.Iface.empty {pkg}.{ns}.F {pkg}.{ns}.Ev");
        let term = |side: &Side<'_>| match side {
            Side::Machine(_) => format!("{pkg}.{}.sem", side_key(ns, side)),
            Side::Param { name, .. } => lean_ident(name),
        };
        let params: Vec<String> = self
            .r
            .generic_params
            .iter()
            .filter_map(|g| match g {
                CoreGenericParam::Type { name, .. } => Some(lean_ident(name)),
                _ => None,
            })
            .collect();
        let mut binders: Vec<String> = params.iter().map(|p| format!("({p} : {iface})")).collect();
        binders.extend(self.bounds.iter().map(|(name, i, s)| {
            format!(
                "({} : KayoPrelude.Refines {} {})",
                lean_ident(name),
                term(i),
                term(s)
            )
        }));
        V2Refinement {
            name: self.r.name.clone(),
            impl_machine: side_key(ns, &self.imp),
            spec_machine: side_key(ns, &self.spec),
            allow_undef: self.r.allow_undef.clone(),
            using: self
                .r
                .using_groups
                .iter()
                .map(|u| V2Using {
                    group: u.group.clone(),
                    version: u.version.clone(),
                    except: u.except.clone(),
                })
                .collect(),
            map_hint: self.r.map_expr.as_ref().map(|e| format!("{e:?}")),
            binders,
            sem_params: params,
            undef_codes: undef,
        }
    }
}

fn side_key(ns: &str, side: &Side<'_>) -> String {
    match side {
        Side::Machine(m) => format!("{ns}.{}", lean_ident(&m.name)),
        Side::Param { name, .. } => lean_ident(name),
    }
}

/// Rule monad, tape groups and machine types of every machine in `used`, and what each
/// machine reaches.
fn machine_prelude<'a>(
    core: &CoreProgram,
    used: &BTreeMap<&'a str, &CoreMachine>,
    exposed: &BTreeSet<&str>,
) -> Result<(V2Decl, BTreeMap<&'a str, Reached>), LangError> {
    let hidden: BTreeSet<&str> = core
        .fns
        .iter()
        .filter(|f| !f.is_transparent)
        .map(|f| f.name.as_str())
        .collect();
    let mut source = format!("{RULE_PRELUDE}\n");
    super::super::emit_lean_tape_groups(&mut source, core);
    let mut reached = BTreeMap::new();
    for (name, m) in used {
        let r = reach(core, m);
        if let Some(hook) = &r.hook {
            return Err(error(format!(
                "kayo2lean v2 does not lower machine `{name}` into a Sem: its rules reach {hook}"
            )));
        }
        if exposed.contains(name)
            && let Some(f) = r.fns.iter().find(|f| hidden.contains(f.as_str()))
        {
            return Err(error(format!(
                "specification machine `{name}` calls hidden Subject `{f}`; mark it `pub transparent` (E-transparent-private-ref)"
            )));
        }
        reached.insert(*name, r);
        emit_machine_types(&mut source, m, &m.name, &core.tape_groups);
    }
    Ok((
        V2Decl {
            name: "__machines".to_owned(),
            source,
        },
        reached,
    ))
}

/// Lower every refinement of `core` (already monomorphized) into its interface, the rule
/// functions and `Sem` of every machine it relates, and its goal. Without `types` only the goals
/// and interfaces are produced.
///
/// # Errors
/// Returns an error for sides that are not closed machines or `abi`-bounded parameters,
/// const-generic refinements, refinement-bound parameters over closed machines or equal to the
/// goal, mismatched interfaces, missing or mistyped rules, machines that reach extern hooks,
/// a first typestate with a payload, and exposed machines that call hidden Subject functions.
pub(super) fn lower(
    core: &CoreProgram,
    types: Option<&TypeCtx>,
    pkg: &str,
) -> Result<Lowered, LangError> {
    if let Some(r) = core.refinements.iter().find(|r| r.crash.is_some()) {
        return Err(error(format!(
            "kayo2lean v2 does not lower crash refinement `{}` yet",
            r.name
        )));
    }
    let plans = core
        .refinements
        .iter()
        .map(|r| Plan::new(core, r))
        .collect::<Result<Vec<_>, _>>()?;
    let mut exposed: BTreeSet<&str> = BTreeSet::new();
    let mut used: BTreeMap<&str, &CoreMachine> = BTreeMap::new();
    for p in &plans {
        for (side, is_spec) in p.sides() {
            if let Side::Machine(m) = side {
                used.insert(&m.name, m);
                if is_spec {
                    exposed.insert(&m.name);
                }
            }
        }
    }
    let mut out = Lowered::default();
    if used.is_empty() {
        return Ok(out);
    }
    let (prelude, reached) = machine_prelude(core, &used, &exposed)?;
    out.spec.push(prelude);
    let mut interfaces = String::new();
    for p in &plans {
        let ns = lean_ident(&p.r.name);
        let (rows, observed) = interface_rows(core, p.r, &p.imp, &p.spec)?;
        for m in p.machines() {
            check_rows(m, &rows, &p.r.name)?;
        }
        let event = p.event()?;
        let mut labels: BTreeSet<&str> = p.r.allow_undef.iter().map(String::as_str).collect();
        let mut fails: BTreeSet<&str> = [INPUT_NOT_ENABLED, UNKNOWN_INPUT].into();
        for m in p.machines() {
            let r = &reached[m.name.as_str()];
            labels.extend(r.labels.iter().map(String::as_str));
            fails.extend(r.fails.iter().map(String::as_str));
        }
        let codes = Codes {
            undef: intern_undef(labels)?,
            fail: intern_fail(fails)?,
        };
        let shape = Shape {
            ns: &ns,
            rows: &rows,
            observed: &observed,
            emits: event,
            auto: p.machines().any(has_auto),
        };
        let _ = writeln!(interfaces, "{}", interface_source(&shape, &codes));
        let mut done = BTreeSet::new();
        for m in p.machines() {
            if done.insert(m.name.as_str()) {
                out.sems.push(V2Sem {
                    machine: side_key(&ns, &Side::Machine(m)),
                    side: if exposed.contains(m.name.as_str()) {
                        SemSide::Spec
                    } else {
                        SemSide::Subject
                    },
                    source: sem_source(core, &shape, m)?,
                });
            }
        }
        out.refinements.push(p.goal(pkg, &ns, codes.undef));
    }
    out.spec.push(V2Decl {
        name: "__interfaces".to_owned(),
        source: interfaces,
    });
    let Some(types) = types else {
        return Ok(out);
    };
    for (name, m) in &used {
        for (idx, r) in m.rules.iter().enumerate() {
            let decl = V2Decl {
                name: rule_fn(m, idx),
                source: emit_v2_rule(core, types, m, r, &rule_fn(m, idx)),
            };
            if exposed.contains(name) {
                out.spec.push(decl);
            } else {
                out.subject.push(decl);
            }
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::super::V2Package;

    /// R3 `h.kayo`: the spec's start configuration was any `KayoMap`, so a duplicate-key map
    /// `⟨[(true, 0), (true, 0)]⟩` enabled both rows although no canonical map does.
    const DUP_KEY_KAYO: &str = r"
pub abi A {
    rule a();
    rule b();
}

pub struct Inner {
    s: Set<U8>,
    k: U8,
}

pub enum Shape {
    Plain,
    Holds(Option<Map<U8, Bool>>),
}

pub machine Spec : A {
    tapes {
        m: Map<Bool, U8>,
        nested: List<(Inner, Shape)>,
    }

    rule a() {
        m: mm,
    } where {
        requires List::len(Map::entries(mm)) == 2;
    }

    rule b() {
        m: mm,
    } where {
        requires Map::contains(mm, false) == false;
    }
}

machine Impl : A {
    tapes {
        n: Int,
    }

    rule a() {
        n: v => v + 1,
    }

    rule b() {
        n: v,
    }
}

refinement ImplRefinesSpec : Impl => Spec {
    observes = { a, b };
}
";

    fn sem_of(src: &str, key: &str) -> String {
        let core = crate::lang::elaborate_spec(src).expect("elaborate");
        let pkg = V2Package::from_core(&core, "H").expect("lowers");
        pkg.sems
            .iter()
            .find(|s| s.machine == key)
            .map_or_else(|| panic!("no Sem for {key}"), |s| s.source.clone())
    }

    #[test]
    fn spec_init_excludes_non_canonical_maps_and_sets() {
        let spec = sem_of(DUP_KEY_KAYO, "ImplRefinesSpec.Spec");
        assert!(
            spec.contains("  init _ s := s.2 = .idle ∧ ImplRefinesSpec.Spec.wf s.1\n"),
            "{spec}"
        );
        assert!(
            spec.contains(
                "def ImplRefinesSpec.Spec.wf (c : SpecCfg) : Prop :=\n  (KayoMap.WF c.tapes.m ∧ "
            ),
            "{spec}"
        );
        for nested in [
            "∀ __wf2 ∈ c.tapes.nested, ",
            "KayoSet.WF __wf2.1.s",
            "__wf2.2 = .Holds __wf",
            "= some __wf",
            "→ KayoMap.WF __wf",
        ] {
            assert!(spec.contains(nested), "missing `{nested}` in {spec}");
        }
        let imp = sem_of(DUP_KEY_KAYO, "ImplRefinesSpec.Impl");
        assert!(imp.contains("  init _ s := s.2 = .idle\n"), "{imp}");
        assert!(!imp.contains(".wf"), "{imp}");
    }

    #[test]
    fn impl_init_is_also_well_formed() {
        let src = DUP_KEY_KAYO.replace(
            "machine Impl : A {\n    tapes {\n        n: Int,",
            "machine Impl : A {\n    tapes {\n        n: Int,\n        seen: Set<Int>,",
        );
        let imp = sem_of(&src, "ImplRefinesSpec.Impl");
        assert!(
            imp.contains("  init _ s := s.2 = .idle ∧ ImplRefinesSpec.Impl.wf s.1\n")
                && imp.contains("def ImplRefinesSpec.Impl.wf (c : ImplCfg) : Prop :=\n  KayoSet.WF c.tapes.seen\n"),
            "{imp}"
        );
    }
}
