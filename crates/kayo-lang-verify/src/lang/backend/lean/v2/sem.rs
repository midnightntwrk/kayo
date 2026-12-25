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
use crate::lang::backend::lean::LeanUnsupported;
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
    fn step_rec(&mut self, m: &CoreMachine, t: &str) -> Result<Option<String>, LeanUnsupported> {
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
    ) -> Result<Option<String>, LeanUnsupported> {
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
    fn of(&mut self, ty: &TypeExpr, t: &str) -> Result<Option<String>, LeanUnsupported> {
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
                    return Err(LeanUnsupported::MachinePoolTape(lean_type(inner)));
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
            TypeExpr::MachineStates(a, _) => self.of(a, t)?,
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

    fn enter(&mut self, ty: &TypeExpr) -> Result<(), LeanUnsupported> {
        if self.visiting.contains(ty) {
            return Err(LeanUnsupported::RecursiveCollection(lean_type(ty)));
        }
        self.visiting.push(ty.clone());
        Ok(())
    }

    /// Whether a `Map`, `Set` or `Pool` is reachable from `ty`.
    fn reaches_collection(&self, ty: &TypeExpr, seen: &mut Vec<TypeExpr>) -> bool {
        match ty {
            TypeExpr::Map(..) | TypeExpr::Set(..) | TypeExpr::Pool(..) => true,
            TypeExpr::Option(a) | TypeExpr::List(a) | TypeExpr::MachineStates(a, _) => {
                self.reaches_collection(a, seen)
            }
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
fn cfg_wf(core: &CoreProgram, m: &CoreMachine) -> Result<Option<String>, LeanUnsupported> {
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
    if let Some(wf) = cfg_wf(core, m).map_err(LeanUnsupported::into_error)? {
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
                CoreGenericParam::ConstNat { .. } | CoreGenericParam::Type { .. } => {}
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
    let mut source = String::new();
    super::super::emit_lean_tape_groups(&mut source, core);
    let mut reached = BTreeMap::new();
    for (name, m) in used {
        let r = reach(core, m);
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

/// The part of the Lean support gate that the refinements of `core` (already monomorphized)
/// decide. A refinement side that is not a closed machine or a parameter is left to [`lower`].
pub(super) fn check_support(core: &CoreProgram) -> Result<(), LeanUnsupported> {
    if let Some(r) = core.refinements.iter().find(|r| r.crash.is_some()) {
        return Err(LeanUnsupported::CrashRefinement(r.name.clone()));
    }
    let mut checked = BTreeSet::new();
    for r in &core.refinements {
        let mut sides = vec![&r.impl_ty, &r.spec_ty];
        for g in &r.generic_params {
            match g {
                CoreGenericParam::ConstNat { name, .. } => {
                    return Err(LeanUnsupported::ConstGenericRefinement {
                        refinement: r.name.clone(),
                        parameter: name.clone(),
                    });
                }
                CoreGenericParam::RefBound { impl_ty, spec_ty, .. } => {
                    sides.extend([impl_ty, spec_ty]);
                }
                CoreGenericParam::Type { .. } => {}
            }
        }
        for ty in sides {
            let Ok(Side::Machine(m)) = resolve_side(core, &r.generic_params, ty, &r.name) else {
                continue;
            };
            if !checked.insert(m.name.as_str()) {
                continue;
            }
            if !m.hooks.is_empty() {
                return Err(LeanUnsupported::MachineHooks(m.name.clone()));
            }
            if let Some(hook) = reach(core, m).hook {
                return Err(LeanUnsupported::MachineReachesHook { machine: m.name.clone(), hook });
            }
            cfg_wf(core, m)?;
        }
    }
    Ok(())
}

/// Lower every refinement of `core` (already monomorphized) into its interface, the rule
/// functions and `Sem` of every machine it relates, and its goal. Without `types` only the goals
/// and interfaces are produced.
///
/// # Errors
/// Returns the refusal of [`check_support`], and an error for sides that are not closed machines
/// or `abi`-bounded parameters, refinement-bound parameters over closed machines or equal to the
/// goal, mismatched interfaces, missing or mistyped rules,
/// a first typestate with a payload, and exposed machines that call hidden Subject functions.
pub(super) fn lower(
    core: &CoreProgram,
    types: Option<&TypeCtx>,
    pkg: &str,
) -> Result<Lowered, LangError> {
    check_support(core).map_err(LeanUnsupported::into_error)?;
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

/// Runs action sequences on `CoreEval` and on the emitted `Sem` and compares every step.
#[cfg(test)]
mod parity_tests {
    use super::super::{V2Package, tests::opts, write_v2_package};
    use super::{Side, interface_rows, resolve_side, row_pattern, side_key};
    use crate::lang::backend::lean::audit::lake_command;
    use crate::lang::backend::lean::support::check_lean_support;
    use crate::lang::backend::lean::{
        LeanProfile, LeanUnsupported, expr::lean_str_lit, lean_ident, lean_type,
    };
    use crate::lang::canonical::canonicalize_val;
    use crate::lang::compare::lean_toolchain_available;
    use crate::lang::core_eval::{NormativeLimits, PreparedProgram};
    use crate::lang::core_eval::checkpoint::{MachineSession, SessionStep};
    use crate::lang::core_ir::{CoreProgram, IntWidth};
    use crate::lang::val::{EvalOutcome, STUCK_REFUSAL, UNDEF_REFUSAL_PREFIX, Val};
    use std::collections::{BTreeMap, BTreeSet};
    use std::fmt::Write as _;

    /// Specification machines. The implementation of each has the suffix `Impl` and calls the
    /// non-transparent `hidden` in place of `plus`.
    const MACHINES: &str = r#"
pub enum Move { Opened { by: U8 }, Pushed(Int), Closed }

pub machine Counter {
    tapes { x: Int, small: U8 }
    rule add(by: Int) { x: n => plus(n, by), }
    rule bump(by: U8) -> U8 { small: s => s + by, } where { s }
    rule ratio(d: Int) -> Int { x: n, } where { n / d }
    rule total() -> Int { x: n, } where { n }
    rule label() -> Int { x: n, } where { if n == 7 { undef("seven") } else { n } }
    rule positive() -> Bool { x: n, } where { requires n > 0; true }
}

pub machine Door emits Move {
    tapes { count: U8, log: List<Int> }
    states { Shut, Open { by: U8, pushes: Int }, terminal Broken(Int) }
    rule open(who: U8) : Shut -> Open { by: who, pushes: 0 } {
        count: c => c + 1,
    } where {
        requires who > 0;
        emit Move::Opened { by: who };
    }
    rule push(force: Int) : Open { by, pushes } -> Open { by, pushes: plus(pushes, 1) } {
        log: l => List::push(l, force),
    } where {
        requires pushes < 2;
        emit Move::Pushed(force);
    }
    rule shut() : Open { by, pushes } -> Shut {
        count: c => c - by,
    } where {
        emit Move::Closed;
    }
    rule kick(force: Int) : Shut -> Broken(plus(force, 1)) { count: c => c, }
}

pub machine Drain {
    tapes { queue: List<U8>, sum: U8, rounds: Int }
    rule pop {
        queue: [h, rest @ ..] => rest,
        sum: s => s + h,
    } where {
        requires h != 9;
    }
    rule carry {
        queue: [],
        sum: s => s - 10,
        rounds: r => plus(r, 1),
    } where {
        requires s >= 10;
    }
    rule give(v: U8) { queue: q => List::push(q, v), }
    rule rounds() -> Int { rounds: r, } where { r }
}
"#;

    /// [`MACHINES`], their implementations and a refinement of each machine by its implementation.
    fn source() -> String {
        let (enums, machines) = MACHINES.split_once("pub machine").expect("machines");
        let spec = format!("pub machine{machines}");
        let mut imp = spec.replace("pub machine", "machine").replace("plus(", "hidden(");
        let mut goals = String::new();
        for m in ["Counter", "Door", "Drain"] {
            imp = imp.replace(&format!("machine {m} "), &format!("machine {m}Impl "));
            let _ = writeln!(goals, "refinement {m}R : {m}Impl => {m} {{\n}}");
        }
        format!(
            "{enums}pub transparent fn plus(a: Int, b: Int) -> Int {{ a + b }}\nfn hidden(a: Int, b: Int) -> Int {{ b + a }}\n{spec}{imp}{goals}"
        )
    }

    enum Act {
        Call(&'static str, Vec<Val>),
        Resume,
    }

    const fn call(rule: &'static str, args: Vec<Val>) -> Act {
        Act::Call(rule, args)
    }

    const fn u8(n: u8) -> Val {
        Val::Int(IntWidth::U8, n as i128)
    }

    fn int(n: i128) -> Val {
        Val::Z(n.into())
    }

    fn u8s(items: &[u8]) -> Val {
        Val::List(items.iter().map(|&n| u8(n)).collect())
    }

    /// A machine without `Impl`, its initial tapes and its actions, which end at a refusal.
    type Script = (&'static str, Vec<(&'static str, Val)>, Vec<Act>);

    fn scripts() -> Vec<Script> {
        let counter = |x| vec![("x", int(x)), ("small", u8(250))];
        let door = |count| vec![("count", u8(count)), ("log", Val::List(Vec::new().into()))];
        let drain = |queue: &[u8], sum| {
            vec![("queue", u8s(queue)), ("sum", u8(sum)), ("rounds", int(0))]
        };
        vec![
            (
                "Counter",
                counter(-3),
                vec![
                    call("total", vec![]),
                    call("add", vec![int(10)]),
                    call("positive", vec![]),
                    call("ratio", vec![int(-2)]),
                    call("bump", vec![u8(5)]),
                    call("add", vec![int(-14)]),
                    call("ratio", vec![int(2)]),
                    call("total", vec![]),
                    call("bump", vec![u8(1)]),
                ],
            ),
            ("Counter", counter(1), vec![call("ratio", vec![int(0)])]),
            ("Counter", counter(0), vec![call("label", vec![]), call("positive", vec![])]),
            ("Counter", counter(6), vec![call("add", vec![int(1)]), call("label", vec![])]),
            (
                "Door",
                door(0),
                vec![
                    call("open", vec![u8(1)]),
                    call("push", vec![int(-4)]),
                    call("push", vec![int(9)]),
                    call("shut", vec![]),
                    call("open", vec![u8(3)]),
                    call("shut", vec![]),
                ],
            ),
            (
                "Door",
                door(7),
                vec![
                    call("open", vec![u8(2)]),
                    call("push", vec![int(1)]),
                    call("push", vec![int(2)]),
                    call("push", vec![int(3)]),
                ],
            ),
            ("Door", door(1), vec![call("open", vec![u8(0)])]),
            ("Door", door(255), vec![call("open", vec![u8(1)])]),
            ("Door", door(1), vec![call("kick", vec![int(4)]), call("open", vec![u8(1)])]),
            ("Door", door(1), vec![call("shut", vec![])]),
            (
                "Drain",
                drain(&[5, 20, 7], 1),
                vec![
                    Act::Resume,
                    call("rounds", vec![]),
                    Act::Resume,
                    call("give", vec![u8(8)]),
                    call("give", vec![u8(9)]),
                    Act::Resume,
                    call("give", vec![u8(1)]),
                    Act::Resume,
                ],
            ),
            ("Drain", drain(&[200, 100], 0), vec![call("rounds", vec![]), Act::Resume]),
        ]
    }

    /// `kayo-val/1` text of a configuration.
    fn show(tapes: &BTreeMap<String, Val>, state: &Val) -> String {
        let tapes = Val::structure("Tapes", tapes.clone());
        format!("{} in {}", canonicalize_val(&tapes), canonicalize_val(state))
    }

    /// Class of `reason` in the `Out` that ends the run, with the code of an `undef` label.
    fn outcome(pkg: &V2Package, refinement: &str, reason: &str) -> String {
        if reason == STUCK_REFUSAL {
            return "stuck".to_owned();
        }
        let Some(label) = reason.strip_prefix(UNDEF_REFUSAL_PREFIX) else {
            return "fail".to_owned();
        };
        let r = pkg.refinements.iter().find(|r| r.name == refinement).expect("refinement");
        format!("undef {}", r.undef_codes[label])
    }

    fn core_log(
        pkg: &V2Package,
        core: &CoreProgram,
        machine: &str,
        (base, tapes, acts): &Script,
    ) -> Vec<String> {
        let prepared = PreparedProgram::new(core);
        let tapes = tapes.iter().map(|(n, v)| ((*n).to_owned(), v.clone())).collect();
        let mut session =
            MachineSession::init(&prepared, machine, tapes, NormativeLimits::DEFAULT).expect("init");
        let mut log = vec![show(session.tapes(), session.state())];
        let refused = |end: &EvalOutcome| match end {
            EvalOutcome::Refused(r) => {
                format!("refused {r} as {}", outcome(pkg, &format!("{base}R"), r))
            }
            other => panic!("{machine}: {other:?}"),
        };
        let moved = |step: &Val| {
            let Val::Step(step) = step else { panic!("{step:?}") };
            format!("{} -> {}", canonicalize_val(&step.event), show(&step.tapes, &step.state))
        };
        for act in acts {
            match act {
                Act::Call(rule, args) => match session.try_fire(rule, args.clone()) {
                    Ok(fired) => {
                        let value = fired.returned.unwrap_or(Val::Unit);
                        log.push(format!(
                            "{rule} returns {} emits {}",
                            canonicalize_val(&value),
                            moved(&fired.state_after)
                        ));
                    }
                    Err(end) => {
                        log.push(format!("{rule} {}", refused(&end)));
                        return log;
                    }
                },
                Act::Resume => {
                    let (steps, end) = session.resume();
                    log.extend(steps.iter().map(|s| format!("auto emits {}", moved(s))));
                    match end {
                        SessionStep::Quiescent => log.push("quiescent".to_owned()),
                        SessionStep::Stopped(end) => {
                            log.push(format!("auto {}", refused(&end)));
                            return log;
                        }
                        SessionStep::Stepped(_) => unreachable!("resume ends"),
                    }
                }
            }
        }
        log
    }

    fn lean_value(v: &Val) -> String {
        match v {
            Val::Z(n) => format!("({n})"),
            Val::Int(_, n) => format!("({n})"),
            Val::List(items) => {
                format!("[{}]", items.iter().map(lean_value).collect::<Vec<_>>().join(", "))
            }
            other => panic!("no Lean literal for {other:?}"),
        }
    }

    /// Lean driver of `{key}.sem`. Each configuration carries a proof that the `Sem` reaches it,
    /// and each refusal a proof that the `Sem` returns it.
    fn driver(core: &CoreProgram, base: &str, machine: &str, auto: bool) -> String {
        let r = core.refinements.iter().find(|r| r.name == format!("{base}R")).expect("refinement");
        let side = |ty| resolve_side(core, &r.generic_params, ty, &r.name).expect("side");
        let (imp, spec) = (side(&r.impl_ty), side(&r.spec_ty));
        let (rows, _) = interface_rows(core, r, &imp, &spec).expect("rows");
        let own = if machine == base { &spec } else { &imp };
        assert!(matches!(own, Side::Machine(m) if m.name == machine));
        let (ns, key) = (lean_ident(&r.name), side_key(&lean_ident(&r.name), own));
        let mut row_names = String::new();
        let mut values = String::new();
        for row in &rows {
            let pat = row_pattern(row);
            let _ = writeln!(row_names, "  | {pat} => {}", lean_str_lit(&row.name));
            let _ = writeln!(
                values,
                "  | {pat}, v => KayoCanon.kCanon (α := {}) v",
                lean_type(&row.ret)
            );
        }
        let (answered, refused_row) = if auto { (".inr (.inl ", ".inl ") } else { (".inr (", "(") };
        let mut out = format!(
            r#"
namespace {machine}Run

def name : {ns}.Row → String
{row_names}
def value : (row : {ns}.Row) → {ns}.Ret row → String
{values}
def conf (c : {machine}Cfg) : String := s!"{{KayoCanon.kCanon c.tapes}} in {{KayoCanon.kCanon c.state}}"

def outcome : KayoPrelude.Out Unit → String
  | .ok _ => "ok"
  | .fail _ => "fail"
  | .stuck => "stuck"
  | .undef n => s!"undef {{n}}"

structure At where
  c : {machine}Cfg
  reach : {key}.sem.Reach (c, .idle)

def call (a : At) (row : {ns}.Row) : List String × Option At :=
  have pending : {key}.sem.Reach (a.c, .call row) := .step a.reach (.inl ⟨row, rfl, rfl, rfl⟩)
  match h : {key}.call a.c row with
  | .ok (c', ev, v) =>
    ([s!"{{name row}} returns {{value row v}} emits {{KayoCanon.kCanon ev}} -> {{conf c'}}"],
      some ⟨c', .step pending ({answered}⟨row, c', ev, v, rfl, h, rfl, rfl⟩))⟩)
  | .refused msg =>
    have _ends : {key}.sem.ret () (a.c, .call row) [.refused msg] ({ns}.outcome msg) :=
      .inr ⟨msg, rfl, rfl, {refused_row}⟨row, rfl, h⟩{close}⟩
    ([s!"{{name row}} refused {{msg}} as {{outcome ({ns}.outcome msg)}}"], none)
  | .propNone => (["no answer"], none)
  | .timeout => (["timeout"], none)
"#,
            close = if auto { "" } else { ")" },
        );
        if auto {
            let _ = write!(
                out,
                r#"
def settle : Nat → (c : {machine}Cfg) → {key}.sem.Reach (c, .resume) → List String × Option At
  | 0, _, _ => (["not quiescent"], none)
  | n + 1, c, r =>
    match h : {key}.auto c with
    | .ok (c', ev) =>
      let rest := settle n c' (.step r (.inr (.inr (.inr (.inl ⟨c', ev, rfl, h, rfl, rfl⟩)))))
      (s!"auto emits {{KayoCanon.kCanon ev}} -> {{conf c'}}" :: rest.1, rest.2)
    | .propNone =>
      (["quiescent"], some ⟨c, .step r (.inr (.inr (.inr (.inr ⟨rfl, h, rfl, rfl⟩))))⟩)
    | .refused msg =>
      have _ends : {key}.sem.ret () (c, .resume) [.refused msg] ({ns}.outcome msg) :=
        .inr ⟨msg, rfl, rfl, .inr ⟨rfl, h⟩⟩
      ([s!"auto refused {{msg}} as {{outcome ({ns}.outcome msg)}}"], none)
    | .timeout => (["timeout"], none)

def resume (a : At) : List String × Option At :=
  settle 100 a.c (.step a.reach (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))))
"#
            );
        } else {
            let _ = writeln!(
                out,
                "\ndef resume (_ : At) : List String × Option At := ([\"no automatic rule\"], none)"
            );
        }
        let _ = write!(
            out,
            r"
def run : List (Option {ns}.Row) → At → List String
  | [], _ => []
  | act :: acts, a =>
    let (log, next) := match act with
      | some row => call a row
      | none => resume a
    log ++ (match next with
      | some b => run acts b
      | none => [])

end {machine}Run
"
        );
        out
    }

    fn lean_script(index: usize, machine: &str, (base, tapes, acts): &Script) -> String {
        let fields: Vec<String> =
            tapes.iter().map(|(n, v)| format!("{n} := {}", lean_value(v))).collect();
        let rows: Vec<String> = acts
            .iter()
            .map(|act| match act {
                Act::Resume => "none".to_owned(),
                Act::Call(rule, args) => {
                    let mut row = vec![format!(".{rule}")];
                    row.extend(args.iter().map(lean_value));
                    format!("some ({})", row.join(" "))
                }
            })
            .collect();
        let state = if *base == "Door" { ".Shut" } else { "()" };
        format!(
            "\ndef start{index} : {machine}Run.At := ⟨⟨{{ {} }}, {state}⟩, by\n  refine .init (q := ()) True.intro ?_\n  first | exact rfl | exact ⟨rfl, rfl⟩⟩\n#eval do\n  IO.println \"@@{index}\"\n  for line in {machine}Run.conf start{index}.c :: {machine}Run.run [{}] start{index} do IO.println line\n",
            fields.join(", "),
            rows.join(", ")
        )
    }

    #[test]
    fn emitted_sem_agrees_with_core_eval_step_by_step() {
        if !lean_toolchain_available() {
            return;
        }
        let core = crate::lang::elaborate_spec(&source()).expect("elaborate");
        let pkg = V2Package::from_core(&core, "Agree").expect("from_core");
        let dir = tempfile::tempdir().expect("tempdir");
        write_v2_package(&pkg, &opts(false), dir.path()).expect("write v2 package");

        let mut lean = "import Agree.Spec\nimport Agree.Impl\nset_option autoImplicit false\nset_option linter.unusedVariables false\nopen KayoSpec Agree\n".to_owned();
        let scripts = scripts();
        let mut runs: Vec<(String, &Script)> = Vec::new();
        for base in ["Counter", "Door", "Drain"] {
            for machine in [base.to_owned(), format!("{base}Impl")] {
                lean.push_str(&driver(&core, base, &machine, base == "Drain"));
                for script in scripts.iter().filter(|s| s.0 == base) {
                    lean.push_str(&lean_script(runs.len(), &machine, script));
                    runs.push((machine.clone(), script));
                }
            }
        }
        std::fs::write(dir.path().join("Agreement.lean"), &lean).expect("write");
        let lake = |args: &[&str]| {
            let out = kayo_process::run(&lake_command().args(args).current_dir(dir.path()))
                .expect("lake");
            let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
            assert!(out.status.success(), "{stdout}\n{}", String::from_utf8_lossy(&out.stderr));
            stdout
        };
        lake(&["build", "Agree.Spec", "Agree.Impl"]);
        let stdout = lake(&["env", "lean", "Agreement.lean"]);
        let logs: Vec<Vec<&str>> =
            stdout.split("@@").skip(1).map(|run| run.lines().skip(1).collect()).collect();
        assert_eq!(logs.len(), runs.len(), "{stdout}");

        let mut seen = BTreeSet::new();
        for (index, (machine, script)) in runs.iter().enumerate() {
            let expected = core_log(&pkg, &core, machine, script);
            assert_eq!(logs[index], expected, "script {index} of {machine}");
            seen.extend(expected.iter().filter_map(|line| {
                line.split_once("refused ").map(|(_, reason)| reason.to_owned())
            }));
        }
        for reason in [
            "div-by-zero as fail",
            "input-rule-not-enabled as fail",
            "int-overflow as fail",
            "int-underflow as fail",
            "undef:seven as undef 64",
        ] {
            assert!(seen.contains(reason), "{reason}: {seen:?}");
        }
    }

    /// The `Sem` of a machine has no environment that answers an effect operation, so a machine
    /// that declares one or reaches one is refused by name. The `undef` effect ends the run and is
    /// lowered.
    #[test]
    fn effect_calls_other_than_undef_are_refused_by_name() {
        let lowered = |hooks: &str, body: &str| {
            let source = format!(
                "effect Clock {{ fn now() -> Int; }}\nfn later(n: Int) -> Int {{ n + Clock::now() }}\npub machine A {{ tapes {{ x: Int }} rule tick() -> Int {{ x: n, }} where {{ n }} }}\nmachine B {hooks} {{ tapes {{ x: Int }} rule tick() -> Int {{ x: n, }} where {{ {body} }} }}\nrefinement R : B => A {{\n}}\n"
            );
            let core = crate::lang::elaborate_spec(&source).expect("elaborate");
            check_lean_support(&core, LeanProfile::Refine).map(drop)
        };
        assert_eq!(lowered("", "undef(\"late\")"), Ok(()));
        assert_eq!(
            lowered("[Clock]", "n + Clock::now()"),
            Err(LeanUnsupported::MachineHooks("B".to_owned()))
        );
        assert_eq!(
            lowered("", "later(n)"),
            Err(LeanUnsupported::MachineReachesHook {
                machine: "B".to_owned(),
                hook: "function `later`, which uses extern hooks".to_owned(),
            })
        );
    }
}
