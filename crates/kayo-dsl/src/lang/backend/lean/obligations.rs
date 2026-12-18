//! Lean statements and executable checks for unresolved SMT laws.

use super::{
    CoreProgram, DataItem, EmittedFile, LangError, LeanBackend, build_data_dep_graph,
    collect_named_types, data, data_items, expr::lean_str_lit, lean_fn_type_params, lean_ident,
    lean_type, lean_type_app, project::backend_error, tarjan_scc,
};
use crate::lang::ast::{LawBody, LawDecl, TypeExpr};
use crate::lang::prove::{LawProofStatus, ProveReport};
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
    path::Path,
    process::Command,
};

/// Pre-proof search result. Passing trials leave the statement open.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(
    tag = "status",
    rename_all = "camelCase",
    rename_all_fields = "camelCase"
)]
pub enum Check {
    /// All trials succeeded.
    Passed {
        /// Successful trials.
        tests: usize,
    },
    /// The checker reduced a concrete failure.
    Falsified {
        /// Last failing input.
        witness: String,
        /// Successful shrink operations.
        shrink_steps: usize,
        /// Reproducible generator seed.
        seed: String,
    },
    /// The generator exhausted its discard budget.
    GaveUp {
        /// Discarded trials.
        discards: usize,
    },
}

impl std::fmt::Display for Check {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Passed { tests } => write!(f, "passed ({tests} tests)"),
            Self::Falsified {
                witness,
                shrink_steps,
                seed,
            } => write!(
                f,
                "falsified [{witness}] ({shrink_steps} shrinks, seed {seed})"
            ),
            Self::GaveUp { discards } => write!(f, "gave up ({discards} discards)"),
        }
    }
}

#[derive(Deserialize)]
struct Diagnostic {
    name: String,
    #[serde(flatten)]
    check: Check,
}

#[derive(Default)]
struct Inputs {
    args: Vec<String>,
    setup: String,
    guards: Vec<String>,
    needed: BTreeSet<String>,
}

impl Inputs {
    fn add(&mut self, ty: &TypeExpr) -> String {
        collect_named_types(ty, &mut self.needed);
        let name = format!("x{}", self.args.len());
        self.args.push(format!("({name} : {})", lean_type(ty)));
        if matches!(ty, TypeExpr::Int | TypeExpr::I64) {
            let bits = if *ty == TypeExpr::Int { 127 } else { 63 };
            self.guards
                .push(format!("(-(2^{bits}) ≤ {name} ∧ {name} < 2^{bits})"));
        }
        name
    }

    // Generate traces from actual transitions. Shrinking inputs replays the same
    // program instead of splicing unrelated snapshots into a synthetic trace.
    fn trace(&mut self, core: &CoreProgram, machine: &str, complete: bool) -> String {
        let tr = format!("tr{}", self.args.len());
        let m = core
            .machines
            .iter()
            .find(|m| m.name == machine)
            .expect("validated machine");
        let fields = m
            .tapes
            .iter()
            .map(|t| format!("{} := {}", lean_ident(&t.name), self.add(&t.ty)))
            .collect::<Vec<_>>()
            .join(", ");

        let init = format!("{machine}_init_trace {{ {fields} }}");
        if complete
            && m.rules
                .iter()
                .all(|r| r.input.is_none() && !r.has_input_parens)
        {
            // Discard exhausted searches. An arbitrary prefix need not satisfy
            // the postcondition of a run to quiescence.
            let _ = writeln!(
                self.setup,
                "    let .ok {tr} := {machine}_run_loop __KayoHooks.empty 128 ({init}) (fun _ => .ok none) | return none\n    if {tr}.length > 128 then return none"
            );
            return tr;
        }
        if m.rules.is_empty() {
            let _ = writeln!(self.setup, "    let {tr} := {init}");
            return tr;
        }
        let choices = self.add(&TypeExpr::List(Box::new(TypeExpr::U64)));
        let mut actions = Vec::new();
        if m.rules
            .iter()
            .any(|r| r.input.is_none() && !r.has_input_parens)
        {
            actions.push(format!("{machine}_step_exec __KayoHooks.empty cur"));
        }
        for r in m
            .rules
            .iter()
            .filter(|r| r.input.is_some() || r.has_input_parens)
        {
            let args = r
                .input
                .iter()
                .chain(&r.extra_inputs)
                .map(|(_, t)| self.add(t))
                .collect::<Vec<_>>()
                .join(" ");
            actions.push(format!(
                "{machine}_input_step_{} __KayoHooks.empty cur {args}",
                lean_ident(&r.name)
            ));
        }
        let count = actions.len();
        let mut dispatch = String::new();
        for (i, action) in actions.iter().enumerate() {
            let _ = writeln!(dispatch, "        | {i} => {}", action.trim_end());
        }
        let _ = writeln!(
            self.setup,
            r"    let mut {tr} := {init}
    for action in {choices} do
      let some last := {tr}.getLast? | return none
      let cur : {machine}Cfg := {{ tapes := last.tapes, state := last.state }}
      let step := match action.toNat % {count} with
{dispatch}        | _ => .ok none
      if let .ok (some (next, ev)) := step then
        {tr} := {tr} ++ [{{ tapes := next.tapes, state := next.state, event := ev }}]"
        );
        tr
    }
}

fn predicate(core: &CoreProgram, law: &LawDecl, needed: &mut BTreeSet<String>) -> String {
    let n = lean_ident(&law.name);
    let call = format!("__kayo_law_{n} __KayoHooks.empty");
    let mut inputs = Inputs::default();
    let body = match &law.body {
        LawBody::Expr(_) => format!("verdict ({call})"),
        LawBody::ForallVal { params, .. } => {
            let args = params
                .iter()
                .map(|p| {
                    if let TypeExpr::Trace(inner) = &p.ty
                        && let TypeExpr::Named(name, _) = inner.as_ref()
                    {
                        return inputs.trace(core, name, false);
                    }
                    inputs.add(&p.ty)
                })
                .collect::<Vec<_>>()
                .join(" ");
            format!("verdict ({call} {args})")
        }
        LawBody::Steps { machine, .. } | LawBody::Runs { machine, .. } => {
            let tr = inputs.trace(core, machine, matches!(law.body, LawBody::Runs { .. }));
            let _ = writeln!(inputs.setup, "    if {tr}.length < 2 then return none");
            format!("verdict ({call} {tr})")
        }
    };
    let body = if inputs.setup.is_empty() {
        body
    } else {
        format!("Id.run do\n{}    return {body}", inputs.setup)
    };
    needed.extend(inputs.needed);
    let condition = if inputs.guards.is_empty() {
        String::new()
    } else {
        format!("if {} then\n    ", inputs.guards.join(" ∧ "))
    };
    let otherwise = if condition.is_empty() {
        ""
    } else {
        "\n  else none"
    };
    let args = if inputs.args.is_empty() {
        String::new()
    } else {
        format!("fun {} =>\n  ", inputs.args.join(" "))
    };
    let body = if condition.is_empty() {
        body
    } else {
        body.replace('\n', "\n  ")
    };
    format!("{args}{condition}{body}{otherwise}")
}

fn binders(item: &DataItem<'_>) -> String {
    let params = data::params(item);
    let mut binders = lean_fn_type_params(params);
    for p in params {
        let _ = write!(binders, " [Arbitrary {p}] [Shrinkable {p}]");
    }
    binders
}

// A finite base can include recursive types under an empty container.
// Only use instances from an earlier layer of the dependency graph.
fn draw(field: &TypeExpr, available: &BTreeSet<&str>, params: &[String]) -> Option<String> {
    let mut deps = BTreeSet::new();
    collect_named_types(field, &mut deps);
    if deps
        .iter()
        .all(|n| available.contains(n.as_str()) || params.contains(n))
    {
        return Some(format!("(← (arbitrary : Gen {}))", lean_type(field)));
    }
    match field {
        TypeExpr::List(_) => Some("[]".into()),
        TypeExpr::Option(_) => Some("none".into()),
        TypeExpr::Map(..) => Some("KayoMap.empty".into()),
        TypeExpr::Set(_) => Some("KayoSet.empty".into()),
        TypeExpr::Tuple(a, b, ..) => Some(format!(
            "({}, {})",
            draw(a, available, params)?,
            draw(b, available, params)?
        )),
        TypeExpr::Result(ok, err) => draw(ok, available, params)
            .map(|x| format!("(.ok {x})"))
            .or_else(|| draw(err, available, params).map(|x| format!("(.error {x})"))),
        _ => None,
    }
}

fn generator(name: &str, item: &DataItem<'_>, available: &BTreeSet<&str>) -> Option<String> {
    let mut choices = data::constructors(item)
        .into_iter()
        .filter_map(|(ctor, fields)| {
            let args = fields
                .iter()
                .map(|(_, t)| draw(t, available, data::params(item)))
                .collect::<Option<Vec<_>>>()?
                .join(" ");
            Some(format!("(do return {name}.{ctor} {args})"))
        });
    Some(format!(
        "Gen.oneOf {} [{}]",
        choices.next()?,
        choices.collect::<Vec<_>>().join(", ")
    ))
}

fn shrinker(name: &str, item: &DataItem<'_>, generated: &BTreeSet<&str>) -> String {
    let params = data::params(item);
    let ty = lean_type_app(name, params);
    let mut shrink = format!(
        "instance{} : Shrinkable {ty} where\n  shrink\n",
        binders(item)
    );
    for (ctor, fields) in data::constructors(item) {
        let mut patterns = vec![];
        let mut smaller = vec![];
        for (i, (_, field)) in fields.iter().enumerate() {
            let mut names = BTreeSet::new();
            collect_named_types(field, &mut names);
            let x = format!("a{i}");
            if lean_type(field) == ty {
                smaller.push(format!("[{x}]"));
            } else if names
                .iter()
                .all(|n| generated.contains(n.as_str()) || params.contains(n))
            {
                let vals = (0..fields.len())
                    .map(|j| {
                        if i == j {
                            "y".to_owned()
                        } else {
                            format!("a{j}")
                        }
                    })
                    .collect::<Vec<_>>()
                    .join(" ");
                smaller.push(format!("(shrink {x}).map (fun y => .{ctor} {vals})"));
            } else if let TypeExpr::List(inner) = field
                && lean_type(inner) == ty
            {
                smaller.push(x.clone());
            }
            patterns.push(x);
        }
        if smaller.is_empty() {
            smaller.push("[]".into());
            patterns.fill("_".into());
        }
        let _ = writeln!(
            shrink,
            "    | .{ctor} {} => {}",
            patterns.join(" "),
            smaller.join(" ++ ")
        );
    }
    shrink
}

fn generators(core: &CoreProgram, mut needed: BTreeSet<String>) -> String {
    let items = data_items(core);
    let adj = build_data_dep_graph(&items);
    let groups = tarjan_scc(items.keys().copied(), &adj);
    for group in groups.iter().rev() {
        if group.iter().any(|n| needed.contains(*n)) {
            for name in group {
                needed.extend(adj[name].iter().map(ToString::to_string));
            }
        }
    }
    let mut out = String::new();
    let mut generated = BTreeSet::new();
    for group in groups {
        if !group.iter().any(|n| needed.contains(*n)) {
            continue;
        }
        let recursive = group.len() > 1 || adj[group[0]].contains(&group[0]);
        let depth = if recursive { group.len() + 3 } else { 0 };
        let mut available = generated.clone();
        // Local layers bound the depth of mutually recursive generators without
        // adding recursion or termination assumptions to the statement module.
        out.push_str("section\n");
        for level in 0..=depth {
            let mut added = vec![];
            for &name in &group {
                let item = &items[name];
                let Some(draw) = generator(name, item, &available) else {
                    continue;
                };
                let ty = lean_type_app(name, data::params(item));
                let params = binders(item);
                if level == depth {
                    let _ = writeln!(out, "instance{params} : Arbitrary {ty} := ⟨{draw}⟩");
                    out.push_str(&shrinker(name, item, &generated));
                    generated.insert(name);
                } else {
                    let _ = writeln!(
                        out,
                        "local instance draw{name}_{level}{params} : Arbitrary {ty} := ⟨Gen.resize 6 ({draw})⟩"
                    );
                }
                added.push(name);
            }
            available.extend(added);
        }
        out.push_str("end\n");
    }
    out
}

fn statement(core: &CoreProgram, law: &LawDecl) -> String {
    let name = lean_ident(&law.name);
    let mut prop = format!("law_{name}");
    if let LawBody::Steps { machine, .. } = &law.body
        && let Some(m) = core.machines.iter().find(|m| &m.name == machine)
    {
        for rule in m
            .rules
            .iter()
            .filter(|r| r.input.is_some() || r.has_input_parens)
        {
            let mut params = Inputs::default();
            let args = rule
                .input
                .iter()
                .chain(&rule.extra_inputs)
                .map(|(_, t)| params.add(t))
                .collect::<Vec<_>>()
                .join(" ");
            let method = lean_ident(&rule.name);
            let binders = params.args.join(" ");
            let _ = write!(
                prop,
                r" ∧
  (∀ (hooks : __KayoHooks) (a b : {machine}Cfg) (ev) {binders},
    {machine}_input_step_{method} hooks a {args} = .ok (some (b, ev)) →
    __kayo_law_{name} hooks [{{ tapes := a.tapes, state := a.state, event := none }},
      {{ tapes := b.tapes, state := b.state, event := ev }}] = .ok true)"
            );
        }
    }
    format!("def {name}_stmt : Prop := {prop}")
}

// World 1 has already been emitted in function dependency order. World 2
// calls may cross the query/law boundary in either direction, even when
// only one of these declarations has a pending proof obligation.
pub(super) fn world2_order(core: &CoreProgram) -> impl Iterator<Item = &str> {
    let bodies = core
        .queries
        .iter()
        .map(|q| (q.name.as_str(), &q.body))
        .chain(core.laws.iter().map(|l| {
            let body = match &l.body {
                LawBody::Expr(body)
                | LawBody::ForallVal { body, .. }
                | LawBody::Steps { body, .. }
                | LawBody::Runs { body, .. } => body,
            };
            (l.name.as_str(), body)
        }))
        .collect::<BTreeMap<_, _>>();
    let mut deps = BTreeMap::new();
    for (&name, body) in &bodies {
        let mut calls = BTreeSet::new();
        super::collect_expr_callees(body, &mut calls);
        deps.insert(
            name,
            calls
                .iter()
                .filter_map(|n| bodies.get_key_value(n.as_str()).map(|(&key, _)| key))
                .collect(),
        );
    }
    let queries = core
        .queries
        .iter()
        .map(|q| q.name.as_str())
        .collect::<BTreeSet<_>>();
    tarjan_scc(
        queries
            .into_iter()
            .chain(core.laws.iter().map(|law| law.name.as_str())),
        &deps,
    )
    .into_iter()
    .flatten()
}

fn statements(core: &CoreProgram, report: &ProveReport) -> String {
    let mut out = String::new();
    let mut needed = BTreeSet::new();
    let mut checks = vec![];
    for (law, entry) in core.laws.iter().zip(&report.laws) {
        if entry.status != LawProofStatus::Unknown {
            continue;
        }
        let n = lean_ident(&law.name);
        let label = lean_str_lit(&law.name);
        let stmt = statement(core, law);
        let pred = predicate(core, law, &mut needed);
        let _ = writeln!(
            out,
            r"
{stmt}

def {n}_sample :=
  {pred}

def {n}_check (cfg : Config) : Diagnostic :=
  falsifyLaw {label} cfg {n}_sample"
        );
        checks.push(format!("{n}_check"));
    }
    let _ = writeln!(
        out,
        "\ndef checks : List (Config → Diagnostic) := [{}]\n\nend Obligations",
        checks.join(", ")
    );
    format!(
        "{}\n{}{out}",
        include_str!("Obligations.lean"),
        generators(core, needed)
    )
}

/// Write a pinned Lake project with a check-obligations executable.
///
/// # Errors
/// Returns generation or filesystem errors.
pub fn write(core: &CoreProgram, report: &ProveReport, dir: &Path) -> Result<(), LangError> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let plausible = root
        .join("kayo-plausible")
        .canonicalize()
        .map_err(|e| backend_error(&e))?;
    let path = lean_str_lit(&plausible.to_string_lossy());
    if core.laws.len() != report.laws.len()
        || core
            .laws
            .iter()
            .zip(&report.laws)
            .any(|(l, r)| l.name != r.name)
    {
        return Err(backend_error(&"proof report does not match specification"));
    }
    // Proved and refuted laws may still be executable dependencies of pending checks.
    let mut world = core.clone();
    world.tests.clear();
    let mut package = LeanBackend::emit_with_instances(
        &world,
        &root.join("kayo-prelude"),
        "deriving instance BEq for Except\n",
    )?;
    for file in &mut package.files {
        if file.path == "lakefile.lean" {
            let _ = writeln!(
                file.contents,
                r"
require «kayo-plausible» from {path}

@[default_target] lean_lib Obligations
@[default_target] lean_exe «check-obligations» where
  root := `CheckObligations"
            );
        }
    }
    package.files.push(EmittedFile {
        path: "Obligations.lean".into(),
        contents: statements(core, report),
    });
    package.files.push(EmittedFile {
        path: "CheckObligations.lean".into(),
        contents: include_str!("CheckObligations.lean").into(),
    });
    LeanBackend::write_project(package, dir)?;
    Ok(())
}

pub(crate) fn run(
    core: &CoreProgram,
    report: &ProveReport,
) -> Result<BTreeMap<String, Check>, LangError> {
    let dir = tempfile::tempdir().map_err(|e| backend_error(&e))?;
    write(core, report, dir.path())?;
    let out = Command::new("lake")
        .current_dir(dir.path())
        .args(["exe", "check-obligations", "--json"])
        .output()
        .map_err(|e| backend_error(&e))?;
    let results: BTreeMap<_, _> = String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter_map(|line| serde_json::from_str::<Diagnostic>(line).ok())
        .map(|d| (d.name, d.check))
        .collect();
    if !matches!(out.status.code(), Some(0 | 1)) || results.len() != report.unknown {
        return Err(backend_error(&String::from_utf8_lossy(&out.stderr)));
    }
    Ok(results)
}
