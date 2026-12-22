//! Per-refinement `KayoPrelude.Sem` lowering of executable machines.
//!
//! Each refinement `R` gets its own observable interface in `Pkg.Spec`:
//! - `R.Row`: one constructor per observed `abi` row (or per specification rule when neither
//!   side implements an `abi`), carrying the row arguments;
//! - `R.Ret row`: the row's return type;
//! - `R.Ev`: `answer row value` after every completed row, plus `emit e` when both machines emit
//!   the same event type;
//! - `R.F := ⟨List R.Row, fun _ => Unit⟩`: a query is a script of rows.
//!
//! Every machine `M` on either side gets `R.M.sem : Sem Iface.empty R.F R.Ev` over
//! `MCfg × List R.Row`: `init q s` starts the script `q` from any configuration, `step` runs the
//! head row through the machine's same-named rules (in declaration order, as `kayoDispatch`
//! does), and `ret` ends the script with `.ok ()`, a stuck row with `.stuck`, an
//! `undef("label")` refusal with `.undef code` and any other refusal with `.fail 0`. A rule that
//! times out has no transition, so its machine is never `Total`. UB codes are interned per
//! refinement over its `allow_undef` labels and the `undef` sites its machines reach.

use super::{
    FIRST_DYNAMIC_UNDEF, SemSide, V2Decl, V2Refinement, V2Sem, V2Using, collect_calls, error,
};
use crate::lang::backend::lean::functions::TypeCtx;
use crate::lang::backend::lean::machine::{emit_machine_types, emit_v2_rule};
use crate::lang::backend::lean::{expr::lean_str_lit, lean_ident, lean_type};
use crate::lang::core_ir::{CoreGenericParam, CoreMachine, CoreProgram, CoreRefinement, TypeExpr};
use crate::lang::instantiate::InstantiationSpec;
use crate::lang::span::LangError;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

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
            if let CoreGenericParam::Type {
                name: p,
                abi_bound,
            } = g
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
        crate::lang::resolve::substitute(&mut t, &params, args);
        t
    };
    let mut rows: Vec<Row> = iface
        .fns
        .iter()
        .map(|f| Row {
            name: f.name.clone(),
            params: f.params.iter().map(|p| subst(&p.ty)).collect(),
            ret: subst(&f.ret_ty),
        })
        .collect();
    rows.extend(iface.rules.iter().map(|r| Row {
        name: r.name.clone(),
        params: r.params.iter().map(|p| subst(&p.ty)).collect(),
        ret: r.ret_ty.as_ref().map_or(TypeExpr::Unit, subst),
    }));
    Ok(rows)
}

fn rule_params(r: &crate::lang::core_ir::RuleDecl) -> Vec<TypeExpr> {
    r.input
        .iter()
        .chain(&r.extra_inputs)
        .map(|(_, t)| t.clone())
        .collect()
}

fn rule_rows(m: &CoreMachine) -> Result<Vec<Row>, LangError> {
    let mut rows: Vec<Row> = Vec::new();
    for r in &m.rules {
        let row = Row {
            name: r.name.clone(),
            params: rule_params(r),
            ret: r.ret_ty.clone().unwrap_or(TypeExpr::Unit),
        };
        match rows.iter().find(|x| x.name == row.name) {
            Some(x) if x.params != row.params || x.ret != row.ret => {
                return Err(error(format!(
                    "machine `{}` declares rule `{}` with two signatures",
                    m.name, r.name
                )));
            }
            Some(_) => {}
            None => rows.push(row),
        }
    }
    Ok(rows)
}

fn interface_rows(
    core: &CoreProgram,
    r: &CoreRefinement,
    imp: &Side<'_>,
    spec: &Side<'_>,
) -> Result<Vec<Row>, LangError> {
    let rows = match (imp.abi(), spec.abi()) {
        (Some(a), Some(b)) if a == b => abi_rows(core, a)?,
        (None, None) => match spec {
            Side::Machine(m) => rule_rows(m)?,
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
        return Ok(rows);
    }
    for o in &r.observes {
        if !rows.iter().any(|row| &row.name == o) {
            return Err(error(format!(
                "refinement `{}` observes `{o}`, which is not a row of its interface",
                r.name
            )));
        }
    }
    Ok(rows
        .into_iter()
        .filter(|row| r.observes.contains(&row.name))
        .collect())
}

fn check_rows(m: &CoreMachine, rows: &[Row], refinement: &str) -> Result<(), LangError> {
    for row in rows {
        let rules: Vec<_> = m.rules.iter().filter(|r| r.name == row.name).collect();
        if rules.is_empty() {
            return Err(error(format!(
                "machine `{}` has no rule `{}` observed by refinement `{refinement}`",
                m.name, row.name
            )));
        }
        for r in rules {
            let ret = r.ret_ty.clone().unwrap_or(TypeExpr::Unit);
            if rule_params(r) != row.params || ret != row.ret {
                return Err(error(format!(
                    "rule `{}` of machine `{}` does not match the signature of row `{}` in refinement `{refinement}`",
                    r.name, m.name, row.name
                )));
            }
        }
    }
    Ok(())
}

fn collect_undef(v: &serde_json::Value, out: &mut BTreeSet<String>) {
    match v {
        serde_json::Value::Object(map) => {
            if let Some(hook) = map.get("Hook")
                && hook.get("effect").and_then(serde_json::Value::as_str) == Some("undef")
                && let Some(op) = hook.get("op").and_then(serde_json::Value::as_str)
            {
                out.insert(op.to_owned());
            }
            map.values().for_each(|c| collect_undef(c, out));
        }
        serde_json::Value::Array(items) => items.iter().for_each(|c| collect_undef(c, out)),
        _ => {}
    }
}

/// Functions reachable from the rules of `m`, and the `undef` labels they reach.
fn reach(core: &CoreProgram, m: &CoreMachine) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut fns = BTreeSet::new();
    let mut labels = BTreeSet::new();
    let mut stack = Vec::new();
    if let Ok(v) = serde_json::to_value(&m.rules) {
        collect_undef(&v, &mut labels);
        collect_calls(&v, &mut stack);
    }
    while let Some(name) = stack.pop() {
        let Some(f) = core.fns.iter().find(|f| f.name == name) else {
            continue;
        };
        if !fns.insert(name) {
            continue;
        }
        if let Ok(v) = serde_json::to_value(&f.body) {
            collect_undef(&v, &mut labels);
            collect_calls(&v, &mut stack);
        }
    }
    (fns, labels)
}

/// Interned `undef` codes: well-known `undef` is `0`, every other label follows
/// [`FIRST_DYNAMIC_UNDEF`] in sorted order.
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
            next = code.checked_add(1);
            code
        };
        out.insert(label.to_owned(), code);
    }
    Ok(out)
}

fn ev_type(m: &CoreMachine) -> String {
    m.emits.as_ref().map_or_else(|| "Unit".to_owned(), lean_type)
}

fn interface_source(
    ns: &str,
    rows: &[Row],
    emits: Option<&TypeExpr>,
    undef: &BTreeMap<String, u16>,
) -> String {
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
        "inductive {ns}.Ev where\n  | answer (row : {ns}.Row) (value : {ns}.Ret row)"
    );
    if let Some(e) = emits {
        let _ = writeln!(out, "  | emit (event : {})", lean_type(e));
    }
    let _ = writeln!(
        out,
        "\ndef {ns}.F : KayoPrelude.Iface := ⟨List {ns}.Row, fun _ => Unit⟩\n"
    );
    let _ = writeln!(
        out,
        "def {ns}.outcome (msg : String) : KayoPrelude.Out Unit :=\n  match msg with"
    );
    for (label, code) in undef {
        let _ = writeln!(
            out,
            "  | {} => .undef {code}",
            lean_str_lit(&format!(
                "{}{label}",
                crate::lang::val::UNDEF_REFUSAL_PREFIX
            ))
        );
    }
    let _ = writeln!(out, "  | _ => .fail 0");
    out
}

fn rule_fn(m: &CoreMachine, idx: usize) -> String {
    format!("{}_v2rule_{}_{idx}", m.name, m.rules[idx].name)
}

fn sem_source(ns: &str, m: &CoreMachine, rows: &[Row], emit: bool) -> String {
    let mn = &m.name;
    let key = format!("{ns}.{}", lean_ident(mn));
    let ev = ev_type(m);
    let mut out = format!(
        "def {key}.apply (c : {mn}Cfg) : (row : {ns}.Row) → KayoRule ({mn}Cfg × Option ({ev}) × {ns}.Ret row)\n"
    );
    if rows.is_empty() {
        out = format!(
            "def {key}.apply (c : {mn}Cfg) (row : {ns}.Row) : KayoRule ({mn}Cfg × Option ({ev}) × {ns}.Ret row) :=\n  nomatch row\n"
        );
    }
    for row in rows {
        let args: String = (0..row.params.len()).fold(String::new(), |mut s, i| {
            let _ = write!(s, " a{i}");
            s
        });
        let mut chain = ".propNone".to_owned();
        for (idx, _) in m
            .rules
            .iter()
            .enumerate()
            .filter(|(_, r)| r.name == row.name)
            .rev()
        {
            let call = format!("{} __KayoHooks.empty c{args}", rule_fn(m, idx));
            chain = if chain == ".propNone" {
                call
            } else {
                format!("kayoDispatch ({call}) (fun _ => {chain})")
            };
        }
        let _ = writeln!(out, "  | .{}{args} => {chain}", lean_ident(&row.name));
    }
    let evs = if emit {
        format!("ev.toList.map {ns}.Ev.emit ++ ")
    } else {
        String::new()
    };
    let _ = write!(
        out,
        "\ndef {key}.sem : KayoPrelude.Sem KayoPrelude.Iface.empty {ns}.F {ns}.Ev where
  St := {mn}Cfg × List {ns}.Row
  init q s := s.2 = q
  step s es s' := ∃ (row : {ns}.Row) (rest : List {ns}.Row) (c' : {mn}Cfg) (ev : Option ({ev})) (v : {ns}.Ret row),
    s.2 = row :: rest ∧ {key}.apply s.1 row = .ok (c', ev, v) ∧ s' = (c', rest) ∧
      es = {evs}[{ns}.Ev.answer row v]
  ret _ s es o := es = [] ∧
    (s.2 = [] ∧ o = .ok () ∨
      ∃ (row : {ns}.Row) (rest : List {ns}.Row), s.2 = row :: rest ∧
        ({key}.apply s.1 row = .propNone ∧ o = .stuck ∨
          ∃ msg, {key}.apply s.1 row = .refused msg ∧ o = {ns}.outcome msg))
  abort _ _ _ := False
  call _ _ q _ := nomatch q
  afterCall q _ _ _ := nomatch q
"
    );
    out
}

struct Plan<'a> {
    r: &'a CoreRefinement,
    imp: Side<'a>,
    spec: Side<'a>,
    bounds: Vec<(String, Side<'a>, Side<'a>)>,
}

impl<'a> Plan<'a> {
    fn new(core: &'a CoreProgram, r: &'a CoreRefinement) -> Result<Self, LangError> {
        let mut bounds = Vec::new();
        for g in &r.generic_params {
            match g {
                CoreGenericParam::ConstNat { name } => {
                    return Err(error(format!(
                        "kayo2lean v2 does not lower const-generic refinement `{}<{name}>` yet",
                        r.name
                    )));
                }
                CoreGenericParam::RefBound {
                    name,
                    impl_ty,
                    spec_ty,
                } => bounds.push((
                    name.clone(),
                    resolve_side(core, &r.generic_params, impl_ty, &r.name)?,
                    resolve_side(core, &r.generic_params, spec_ty, &r.name)?,
                )),
                CoreGenericParam::Type { .. } => {}
            }
        }
        Ok(Self {
            r,
            imp: resolve_side(core, &r.generic_params, &r.impl_ty, &r.name)?,
            spec: resolve_side(core, &r.generic_params, &r.spec_ty, &r.name)?,
            bounds,
        })
    }

    /// Every side with whether it is a specification side, in statement order.
    fn sides(&self) -> Vec<(&Side<'a>, bool)> {
        let mut out = vec![(&self.imp, false), (&self.spec, true)];
        out.extend(self.bounds.iter().flat_map(|(_, i, s)| [(i, false), (s, true)]));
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

/// Rule monad, tape groups and machine types of every machine in `used`, and the `undef` labels
/// each machine reaches.
fn machine_prelude<'a>(
    core: &CoreProgram,
    used: &BTreeMap<&'a str, &CoreMachine>,
    exposed: &BTreeSet<&str>,
) -> Result<(V2Decl, BTreeMap<&'a str, BTreeSet<String>>), LangError> {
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
        let (fns, labels) = reach(core, m);
        if exposed.contains(name)
            && let Some(f) = fns.iter().find(|f| hidden.contains(f.as_str()))
        {
            return Err(error(format!(
                "specification machine `{name}` calls hidden Subject `{f}`; mark it `pub transparent` (E-transparent-private-ref)"
            )));
        }
        reached.insert(*name, labels);
        emit_machine_types(&mut source, m, &core.tape_groups);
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
/// const-generic refinements, mismatched interfaces, missing or mistyped rules, machines with
/// extern hooks, and exposed machines that call hidden Subject functions.
pub(super) fn lower(
    core: &CoreProgram,
    types: Option<&TypeCtx>,
    pkg: &str,
) -> Result<Lowered, LangError> {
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
        let rows = interface_rows(core, p.r, &p.imp, &p.spec)?;
        for m in p.machines() {
            check_rows(m, &rows, &p.r.name)?;
        }
        let event = p.event()?;
        let mut labels: BTreeSet<&str> = p.r.allow_undef.iter().map(String::as_str).collect();
        for m in p.machines() {
            labels.extend(reached[m.name.as_str()].iter().map(String::as_str));
        }
        let undef = intern_undef(labels)?;
        let _ = writeln!(interfaces, "{}", interface_source(&ns, &rows, event, &undef));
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
                    source: sem_source(&ns, m, &rows, event.is_some()),
                });
            }
        }
        out.refinements.push(p.goal(pkg, &ns, undef));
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
