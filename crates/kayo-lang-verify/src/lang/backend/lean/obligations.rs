//! Lean statements and executable checks for unresolved SMT laws.

use super::{
    CoreProgram, DataItem, EmittedFile, LangError, LeanBackend, LeanUnsupported, SpecRoot,
    StepScope, WithTypeParams, build_data_dep_graph, collect_named_types, data, data_items,
    expr::lean_str_lit, lean_ident, lean_type, lean_type_app, project::backend_error, tarjan_scc,
    wf::state_set_pred,
};
use crate::lang::cache::{
    ArtifactCache, LeanObligationsKey, detect_external_tools, load_outcome_record,
    store_outcome_record,
};
use crate::lang::core_ir::{LawBody, LawDecl, TypeExpr};
use crate::lang::prove::{LawProofStatus, ProveReport, assumed_premises, z3_program};
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
    path::Path,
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
    /// The runner failed or omitted a diagnostic for this pending law.
    Error {
        /// Failure detail.
        message: String,
    },
    /// An evaluation of the law contradicted what the checker established, which is a defect of
    /// Kayo and decides nothing about the law.
    SoundnessFault {
        /// Which check failed.
        reason: String,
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
            Self::Error { message } => write!(f, "error ({message})"),
            Self::SoundnessFault { reason } => write!(f, "soundness fault ({reason})"),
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
    traces: usize,
}

/// Lean condition on the refusal `code` of a step that no rule of the program raises: an unbound
/// hook, or a construct that the emitter does not translate.
const INTERNAL_REFUSAL: &str = r#"code == "hook-unbound" || code == "invalid-dispatch" || code == "unknown-width-op" || code == "neg-non-int" || code.startsWith "unknown-law:" || code.startsWith "unknown-query:" || code.startsWith "unsupported-builtin:" || code.startsWith "unsupported-grammar-op:""#;

impl Inputs {
    fn add(&mut self, core: &CoreProgram, ty: &TypeExpr) -> Result<String, LangError> {
        collect_named_types(ty, &mut self.needed);
        let name = format!("x{}", self.args.len());
        self.args.push(format!("({name} : {})", lean_type(core, ty)));
        if matches!(ty, TypeExpr::Int) {
            self.guards.push(int_range(&name));
        }
        self.guards.extend(admitted(core, ty, &name)?);
        Ok(name)
    }

    fn add_steps(&mut self, tys: &[String]) -> String {
        let name = format!("x{}", self.args.len());
        self.args
            .push(format!("({name} : List ({}))", tys.join(" × ")));
        name
    }

    fn init_trace(
        &mut self,
        core: &CoreProgram,
        machine: &str,
        any_init_event: bool,
    ) -> Result<String, LangError> {
        let m = core
            .machines
            .iter()
            .find(|m| m.name == machine)
            .expect("validated machine");
        let fields = m
            .tapes
            .iter()
            .map(|t| Ok(format!("{} := {}", lean_ident(&t.name), self.add(core, &t.ty)?)))
            .collect::<Result<Vec<_>, LangError>>()?
            .join(", ");
        if any_init_event {
            let owner = m.state_enum(&core.machines);
            let init_st = m
                .states
                .first()
                .map_or_else(|| "()".to_owned(), |s| format!("{owner}State.{}", s.name));
            let ev_ty = m.emits.clone().unwrap_or(TypeExpr::Unit);
            let ev0 = self.add(core, &TypeExpr::Option(Box::new(ev_ty)))?;
            Ok(format!("[{{ tapes := {{ {fields} }}, state := {init_st}, event := {ev0} }}]"))
        } else {
            Ok(format!("{machine}_init_trace {{ {fields} }}"))
        }
    }

    // Generate traces from actual transitions. Shrinking inputs replays the same
    // program instead of splicing unrelated snapshots into a synthetic trace.
    fn trace(&mut self, core: &CoreProgram, machine: &str, complete: bool, any_init_event: bool) -> Result<String, LangError> {
        let tr = format!("tr{}", self.traces);
        self.traces += 1;
        let m = core
            .machines
            .iter()
            .find(|m| m.name == machine)
            .expect("validated machine");
        let init = self.init_trace(core, machine, any_init_event)?;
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
            return Ok(tr);
        }
        if m.rules.is_empty() {
            let _ = writeln!(self.setup, "    let {tr} := {init}");
            return Ok(tr);
        }
        let mut tys = vec!["UInt64".to_owned()];
        let mut binds = vec!["action".to_owned()];
        let mut bounded = vec!["_".to_owned()];
        let mut ranges = Vec::new();
        let mut actions = Vec::new();
        if m.rules
            .iter()
            .any(|r| r.input.is_none() && !r.has_input_parens)
        {
            actions.push(format!("{machine}_eval_label __KayoHooks.empty cur .auto"));
        }
        for (idx, r) in m
            .rules
            .iter()
            .enumerate()
            .filter(|(_, r)| r.input.is_some() || r.has_input_parens)
        {
            let mut label = format!(".input_{}_{idx}", r.name);
            for (_, t) in r.input.iter().chain(&r.extra_inputs) {
                collect_named_types(t, &mut self.needed);
                let arg = format!("a{}", binds.len());
                let range = matches!(t, TypeExpr::Int).then(|| int_range(&arg));
                let before = ranges.len();
                ranges.extend(range.into_iter().chain(admitted(core, t, &arg)?));
                bounded.push(if ranges.len() > before { arg.clone() } else { "_".to_owned() });
                tys.push(format!("({})", lean_type(core, t)));
                let _ = write!(label, " {arg}");
                binds.push(arg);
            }
            actions.push(format!(
                "{machine}_eval_label __KayoHooks.empty cur ({label})"
            ));
        }
        let count = actions.len();
        let mut dispatch = String::new();
        for (i, action) in actions.iter().enumerate() {
            let _ = writeln!(dispatch, "        | {i} => {action}");
        }
        let steps = self.add_steps(&tys);
        let pattern = binds.join(", ");
        let steps = if ranges.is_empty() {
            steps
        } else {
            format!(
                "({steps}.filter fun ({}) => decide ({}))",
                bounded.join(", "),
                ranges.join(" ∧ ")
            )
        };
        // A refused or inapplicable input leaves the configuration unchanged.
        // A timeout or an internal refusal leaves the next configuration unknown.
        let _ = writeln!(
            self.setup,
            r"    let mut {tr} := {init}
    for ({pattern}) in {steps} do
      let some last := {tr}.getLast? | return none
      let cur : {machine}Cfg := {{ tapes := last.tapes, state := last.state }}
      let step := match action.toNat % {count} with
{dispatch}        | _ => .propNone
      match step with
      | .ok (next, ev) =>
        {tr} := {tr} ++ [{{ tapes := next.tapes, state := next.state, event := ev }}]
      | .propNone => pure ()
      | .refused code => if {INTERNAL_REFUSAL} then return none
      | .timeout => return none"
        );
        Ok(tr)
    }
}

/// The predicate that the machine values in `value` are in the states that `ty` admits.
fn admitted(core: &CoreProgram, ty: &TypeExpr, value: &str) -> Result<Option<String>, LangError> {
    state_set_pred(core, ty, value).map_err(LeanUnsupported::into_error)
}

fn int_range(name: &str) -> String {
    format!("(-(2^127) ≤ {name} ∧ {name} < 2^127)")
}

fn predicate(
    core: &CoreProgram,
    law: &LawDecl,
    needed: &mut BTreeSet<String>,
) -> Result<String, LangError> {
    let n = &law.name;
    let call = format!("__kayo_law_{n} __KayoHooks.empty");
    let mut inputs = Inputs::default();
    let body = match &law.body {
        LawBody::Expr(_) => format!("verdict ({call})"),
        LawBody::ForallVal { params, .. } => {
            let args = params
                .iter()
                .map(|p| {
                    if let TypeExpr::Trace(inner) = &p.ty
                        && let TypeExpr::Named(name, _) = inner.unrestricted()
                    {
                        let tr = inputs.trace(core, name, false, false)?;
                        if let Some(p) = admitted(core, &p.ty, &tr)? {
                            let _ = writeln!(inputs.setup, "    if ¬ ({p}) then return none");
                        }
                        return Ok(tr);
                    }
                    inputs.add(core, &p.ty)
                })
                .collect::<Result<Vec<_>, _>>()?
                .join(" ");
            format!("verdict ({call} {args})")
        }
        LawBody::Steps { machine, .. } => {
            let tr = inputs.trace(core, machine, false, true)?;
            let _ = writeln!(inputs.setup, "    if {tr}.length < 2 then return none");
            format!("verdict ({call} {tr})")
        }
        LawBody::Runs { machine, .. } => {
            let tr = inputs.trace(core, machine, true, false)?;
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
    Ok(format!("{args}{condition}{body}{otherwise}"))
}

fn binders(item: &DataItem<'_>) -> String {
    let generics = data::generics(item);
    let mut binders =
        super::lean_implicit_binders(generics, &["BEq", "KayoCanon", "KayoKeyOrd", "KayoCmp"]);
    for p in generics.iter().filter(|p| !super::is_const_nat(p)) {
        let _ = write!(binders, " [Arbitrary {0}] [Shrinkable {0}]", p.name());
    }
    binders
}

// A finite base can include recursive types under an empty container.
// Only use instances from an earlier layer of the dependency graph.
fn draw(
    scope: &impl StepScope,
    field: &TypeExpr,
    available: &BTreeSet<&str>,
    params: &[String],
) -> Option<String> {
    let mut deps = BTreeSet::new();
    collect_named_types(field, &mut deps);
    if deps
        .iter()
        .all(|n| available.contains(n.as_str()) || params.contains(n))
    {
        return Some(format!("(← (arbitrary : Gen {}))", lean_type(scope, field)));
    }
    match field {
        TypeExpr::List(_) => Some("[]".into()),
        TypeExpr::Option(_) => Some("Option.none".into()),
        TypeExpr::Map(..) => Some("KayoMap.empty".into()),
        TypeExpr::Set(_) => Some("KayoSet.empty".into()),
        TypeExpr::Tuple(a, b, ..) => Some(format!(
            "({}, {})",
            draw(scope, a, available, params)?,
            draw(scope, b, available, params)?
        )),
        TypeExpr::Result(ok, err) => draw(scope, ok, available, params)
            .map(|x| format!("(.ok {x})"))
            .or_else(|| draw(scope, err, available, params).map(|x| format!("(.error {x})"))),
        _ => None,
    }
}

fn generator(
    core: &CoreProgram,
    name: &str,
    item: &DataItem<'_>,
    available: &BTreeSet<&str>,
) -> Option<String> {
    let scope = WithTypeParams {
        scope: core,
        params: data::generics(item),
    };
    let mut choices = data::constructors(item)
        .into_iter()
        .filter_map(|(ctor, fields)| {
            let args = fields
                .iter()
                .map(|(_, t)| draw(&scope, t, available, &data::params(item)))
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

fn shrinker(
    core: &CoreProgram,
    name: &str,
    item: &DataItem<'_>,
    generated: &BTreeSet<&str>,
) -> String {
    let scope = WithTypeParams {
        scope: core,
        params: data::generics(item),
    };
    let params = data::params(item);
    let ty = lean_type_app(name, &params);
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
            if lean_type(&scope, field) == ty {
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
                && lean_type(&scope, inner) == ty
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
    let adj = build_data_dep_graph(&items, &BTreeSet::new());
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
                let Some(draw) = generator(core, name, item, &available) else {
                    continue;
                };
                let ty = lean_type_app(name, &data::params(item));
                let params = binders(item);
                if level == depth {
                    let _ = writeln!(out, "instance{params} : Arbitrary {ty} := ⟨{draw}⟩");
                    out.push_str(&shrinker(core, name, item, &generated));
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

#[doc(hidden)]
#[must_use]
pub fn statement(_core: &CoreProgram, law: &LawDecl) -> String {
    let name = &law.name;
    format!("def {name}_stmt : Prop := KayoSpec.law_{name}")
}

/// Top-level laws of `core` that `report` leaves [`LawProofStatus::Unknown`], in declaration
/// order: the laws `check-obligations` samples.
///
/// The verdicts of `report` are matched by name against the SMT laws of
/// [`z3_program`]`(core)` that Z3 discharges (every assumed `premise` excluded, `law_group`
/// members and `abi` laws hoisted), never by position. Hoisted laws have no Lean statement and
/// are never sampled.
///
/// # Errors
/// Returns an error when the names of `report` are not exactly those obligations, once each.
pub fn pending_laws<'a>(
    core: &'a CoreProgram,
    report: &ProveReport,
) -> Result<Vec<&'a LawDecl>, LangError> {
    let program = z3_program(core)?;
    let assumed = assumed_premises(&program);
    let mut expected: Vec<&str> = program
        .smt
        .laws
        .iter()
        .map(|l| l.name.as_str())
        .filter(|name| !assumed.contains(*name))
        .collect();
    let mut reported: Vec<&str> = report.laws.iter().map(|l| l.name.as_str()).collect();
    expected.sort_unstable();
    reported.sort_unstable();
    if expected != reported || reported.windows(2).any(|w| w[0] == w[1]) {
        return Err(backend_error(&"proof report does not match specification"));
    }
    let unknown: BTreeSet<&str> = report
        .laws
        .iter()
        .filter(|l| l.status == LawProofStatus::Unknown)
        .map(|l| l.name.as_str())
        .collect();
    Ok(core
        .laws
        .iter()
        .filter(|l| !l.is_premise && unknown.contains(l.name.as_str()))
        .collect())
}

fn statements(core: &CoreProgram, pending: &[&LawDecl]) -> Result<String, LangError> {
    let mut out = String::new();
    let mut needed = BTreeSet::new();
    let mut checks = vec![];
    for law in pending {
        let n = &law.name;
        let label = lean_str_lit(&law.name);
        let stmt = statement(core, law);
        let pred = predicate(core, law, &mut needed)?;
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
    Ok(format!(
        "{}\n{}{out}",
        include_str!("Obligations.lean"),
        generators(core, needed)
    ))
}

fn obligations_cache_root() -> std::path::PathBuf {
    if let Some(xdg) = kayo_process::env_config::xdg_cache_home()
        && !xdg.is_empty()
    {
        return std::path::PathBuf::from(xdg).join("kayo").join("obligations");
    }
    if let Some(home) = kayo_process::env_config::home_dir()
        && !home.is_empty()
    {
        return std::path::PathBuf::from(home)
            .join(".cache")
            .join("kayo")
            .join("obligations");
    }
    std::env::temp_dir().join("kayo-obligations-cache")
}

fn obligations_cache_key(
    core: &CoreProgram,
    expected: &[&str],
    package_files: &[EmittedFile],
    prelude_dir: &Path,
    plausible_dir: &Path,
) -> Result<String, LangError> {
    let mut h = blake3::Hasher::new();
    kayo_cas_core::update_len_prefixed(&mut h, b"kayo-obligations-v3");
    kayo_cas_core::update_len_prefixed(&mut h, super::TOOLCHAIN.as_bytes());
    kayo_cas_core::update_len_prefixed(&mut h, core.semantic_digest.as_bytes());
    kayo_cas_core::update_len_prefixed(&mut h, &(expected.len() as u64).to_le_bytes());
    for law in expected {
        kayo_cas_core::update_len_prefixed(&mut h, law.as_bytes());
    }
    for file in package_files {
        kayo_cas_core::update_len_prefixed(&mut h, file.path.as_bytes());
        kayo_cas_core::update_len_prefixed(&mut h, file.contents.as_bytes());
    }
    for dir in [prelude_dir, plausible_dir] {
        let digest = super::audit::package_digest(dir).map_err(|e| backend_error(&e))?;
        kayo_cas_core::update_len_prefixed(&mut h, digest.as_bytes());
    }
    Ok(h.finalize().to_hex().to_string())
}

/// Library paths substituted into a templated package, paired with their placeholders.
fn library_slots(prelude: &Path, plausible: &Path) -> [(String, &'static str); 2] {
    [
        (prelude.to_string_lossy().into_owned(), super::audit::PRELUDE_SLOT),
        (plausible.to_string_lossy().into_owned(), super::audit::PLAUSIBLE_SLOT),
    ]
}

/// The package with every placeholder in `lakefile.lean` replaced by its checkout path.
fn instantiate(
    mut package: super::BackendOutput,
    prelude: &Path,
    plausible: &Path,
) -> super::BackendOutput {
    for file in &mut package.files {
        if file.path == "lakefile.lean" {
            for (path, slot) in library_slots(prelude, plausible) {
                file.contents = file
                    .contents
                    .replace(&lean_str_lit(slot), &lean_str_lit(&path));
            }
        }
    }
    package
}

/// The obligations package with its `lakefile.lean` templated over `{{KAYO_PRELUDE}}` and
/// `{{KAYO_PLAUSIBLE}}`; [`instantiate`] substitutes the checkout paths at materialisation.
fn build_package(
    core: &CoreProgram,
    pending: &[&LawDecl],
) -> Result<(super::BackendOutput, std::path::PathBuf, std::path::PathBuf), LangError> {
    let root = kayo_process::find_repo_resource(Some("KAYO_LEAN_DIR"), "lean")
        .ok_or_else(|| backend_error(&"cannot locate lean/ directory (set KAYO_LEAN_DIR or KAYO_REPO_ROOT)"))?;
    let prelude = root
        .join("kayo-prelude")
        .canonicalize()
        .map_err(|e| backend_error(&e))?;
    let plausible = root
        .join("kayo-plausible")
        .canonicalize()
        .map_err(|e| backend_error(&e))?;
    let path = lean_str_lit(super::audit::PLAUSIBLE_SLOT);
    // Proved and refuted laws may still be executable dependencies of pending checks.
    let world = core.with_tests(Vec::new())?;
    let mut package = LeanBackend::emit_modular(&world, &prelude)?;
    let prelude_lit = lean_str_lit(&prelude.to_string_lossy());
    for file in &mut package.files {
        if file.path == "lakefile.lean" {
            file.contents = file
                .contents
                .replace(&prelude_lit, &lean_str_lit(super::audit::PRELUDE_SLOT));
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
        contents: statements(core, pending)?,
    });
    package.files.push(EmittedFile {
        path: "CheckObligations.lean".into(),
        contents: include_str!("CheckObligations.lean").into(),
    });
    Ok((package, prelude, plausible))
}

/// Write a pinned Lake project and return the number of emitted law checks.
///
/// # Errors
/// Returns generation or filesystem errors.
pub fn write(core: &CoreProgram, report: &ProveReport, dir: &Path) -> Result<usize, LangError> {
    let pending = pending_laws(core, report)?;
    let (package, prelude, plausible) = build_package(core, &pending)?;
    LeanBackend::write_project(
        instantiate(package, &prelude, &plausible),
        &SpecRoot::default(),
        dir,
    )?;
    Ok(pending.len())
}

#[doc(hidden)]
pub fn parse_jsonl_diagnostics(
    stdout: &str,
    expected_laws: &[&str],
) -> Result<BTreeMap<String, Check>, LangError> {
    let mut results = BTreeMap::new();
    let mut duplicated = BTreeSet::new();
    for raw in stdout.lines() {
        let line = raw.trim();
        if line.is_empty() {
            continue;
        }
        let diag: Diagnostic = serde_json::from_str(line).map_err(|e| {
            backend_error(&format!(
                "invalid KayoPlausible JSONL diagnostic `{line}`: {e}"
            ))
        })?;
        if results.insert(diag.name.clone(), diag.check).is_some() {
            duplicated.insert(diag.name);
        }
    }
    let missing: Vec<&str> = expected_laws
        .iter()
        .copied()
        .filter(|name| !results.contains_key(*name))
        .collect();
    if !missing.is_empty() {
        return Err(backend_error(&format!(
            "KayoPlausible runner omitted diagnostic(s) for pending law(s): {}",
            missing.join(", ")
        )));
    }
    if !duplicated.is_empty() {
        return Err(backend_error(&format!(
            "KayoPlausible runner repeated diagnostic(s) for law(s): {}",
            duplicated.into_iter().collect::<Vec<_>>().join(", ")
        )));
    }
    let unexpected: Vec<&str> = results
        .keys()
        .map(String::as_str)
        .filter(|name| !expected_laws.contains(name))
        .collect();
    if !unexpected.is_empty() {
        return Err(backend_error(&format!(
            "KayoPlausible runner emitted diagnostic(s) for law(s) that are not pending: {}",
            unexpected.join(", ")
        )));
    }
    Ok(results)
}

/// Diagnostics of one `check-obligations` execution.
///
/// The runner exits 0 when every law passed and 1 otherwise, and prints exactly one diagnostic
/// per pending law. A status outside `{0, 1}`, output that is not UTF-8, a diagnostic stream
/// that omits, repeats, truncates or adds a law, and an exit status that contradicts the
/// diagnostics are all rejected, so no such run can reach the obligations cache.
fn validated_diagnostics(
    code: Option<i32>,
    stdout: &[u8],
    stderr: &[u8],
    expected: &[&str],
) -> Result<BTreeMap<String, Check>, LangError> {
    if !matches!(code, Some(0 | 1)) {
        return Err(backend_error(&format!(
            "check-obligations exited with {code:?}: {}",
            String::from_utf8_lossy(stderr)
        )));
    }
    let stdout = std::str::from_utf8(stdout)
        .map_err(|e| backend_error(&format!("check-obligations output is not UTF-8: {e}")))?;
    let checks = parse_jsonl_diagnostics(stdout, expected)?;
    let all_passed = checks
        .values()
        .all(|check| matches!(check, Check::Passed { .. }));
    if all_passed != (code == Some(0)) {
        return Err(backend_error(&format!(
            "check-obligations exit status {code:?} contradicts its diagnostics"
        )));
    }
    Ok(checks)
}

#[doc(hidden)]
pub fn run(
    core: &CoreProgram,
    report: &ProveReport,
) -> Result<BTreeMap<String, Check>, LangError> {
    run_cached(core, report, None)
}

/// Run the pending checks, caching diagnostics under the same inputs as the executable.
///
/// # Errors
/// Returns package generation, dependency resolution, build or runner errors.
pub fn run_cached(
    core: &CoreProgram,
    report: &ProveReport,
    cache: Option<&dyn ArtifactCache>,
) -> Result<BTreeMap<String, Check>, LangError> {
    let pending = pending_laws(core, report)?;
    let expected: Vec<&str> = pending
        .iter()
        .map(|law| law.name.as_str())
        .collect();
    let (package, prelude, plausible) = build_package(core, &pending)?;
    let key = obligations_cache_key(core, &expected, &package.files, &prelude, &plausible)?;
    let package = instantiate(package, &prelude, &plausible);
    cached_checks(cache, &key, &expected, || run_package(package, &key, &expected))
}

/// Returns `true` for verdicts that are a pure function of the emitted program.
///
/// `CheckObligations.lean` evaluates `run {}` without an `IO` seed, so `Passed`, `Falsified` and
/// `GaveUp` are reproducible; `Error` reflects the runner environment and is never cached.
#[must_use]
pub const fn is_deterministic(check: &Check) -> bool {
    matches!(
        check,
        Check::Passed { .. } | Check::Falsified { .. } | Check::GaveUp { .. }
    )
}

fn is_cacheable(checks: &BTreeMap<String, Check>, expected: &[&str]) -> bool {
    checks.len() == expected.len()
        && expected.iter().all(|name| checks.contains_key(*name))
        && checks.values().all(is_deterministic)
}

fn cached_checks(
    cache: Option<&dyn ArtifactCache>,
    executable_key: &str,
    expected: &[&str],
    run: impl FnOnce() -> Result<BTreeMap<String, Check>, LangError>,
) -> Result<BTreeMap<String, Check>, LangError> {
    let Some(cache) = cache else {
        return run();
    };
    let key = LeanObligationsKey { executable_key }.to_cache_key(detect_external_tools());
    if let Some(cached) = load_outcome_record::<BTreeMap<String, Check>>(cache, &key)
        && is_cacheable(&cached, expected)
    {
        return Ok(cached);
    }
    let checks = run()?;
    if is_cacheable(&checks, expected) {
        store_outcome_record(cache, &key, &checks);
    }
    Ok(checks)
}

fn run_package(
    package: super::BackendOutput,
    key: &str,
    expected: &[&str],
) -> Result<BTreeMap<String, Check>, LangError> {
    let cache_root = obligations_cache_root();
    let cache_dir = cache_root.join(&key[..32]);
    let cached_bin = cache_dir
        .join(".lake")
        .join("build")
        .join("bin")
        .join("check-obligations");

    if !cached_bin.is_file() {
        std::fs::create_dir_all(&cache_root).map_err(|e| backend_error(&e))?;
        let stage = tempfile::Builder::new()
            .prefix("kayo-obligations-stage-")
            .tempdir_in(&cache_root)
            .map_err(|e| backend_error(&e))?;
        LeanBackend::write_project(package, &SpecRoot::default(), stage.path())?;
        let build_out = kayo_process::run(
            &super::audit::lake_command()
                .current_dir(stage.path())
                .args(["build", "check-obligations"])
                .timeout(std::time::Duration::from_secs(300)),
        )
        .map_err(|e| backend_error(&e))?;
        if !build_out.success() {
            return Err(backend_error(&format!(
                "lake build check-obligations failed ({:?}): {}",
                build_out.status.code(),
                String::from_utf8_lossy(&build_out.stderr)
            )));
        }
        let stage_path = stage.keep();
        if std::fs::rename(&stage_path, &cache_dir).is_err() {
            let _ = std::fs::remove_dir_all(&stage_path);
        }
    }

    let out = kayo_process::run(
        &kayo_process::ProcessSpec::new(&cached_bin)
            .current_dir(&cache_dir)
            .arg("--json")
            .timeout(std::time::Duration::from_secs(300)),
    )
    .map_err(|e| backend_error(&e))?;
    validated_diagnostics(out.status.code(), &out.stdout, &out.stderr, expected)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn report_of(entries: &[(&str, LawProofStatus)]) -> ProveReport {
        ProveReport {
            total: entries.len(),
            proved: 0,
            refuted: 0,
            unknown: 0,
            tool_errors: 0,
            cache_hits: 0,
            laws: entries
                .iter()
                .map(|(name, status)| crate::lang::prove::LawProofEntry {
                    name: (*name).to_owned(),
                    status: status.clone(),
                    detail: None,
                })
                .collect(),
            overlaps: Vec::new(),
            bounds_safe: 0,
            bounds_warnings: Vec::new(),
            unsupported_bounds: Vec::new(),
            non_vacuous: BTreeMap::new(),
        }
    }

    const BANK: &str = "machine Bank {
 tapes { balance: Int }
 rule deposit(amount: Int) { balance: b => b + amount }
 rule withdraw(amount: U8, fee: U8) { balance: b => b - 1 }
 rule settle() { balance: b => b }
}
law bank_trace: forall t: Trace<Bank>. t == t;";

    #[test]
    fn trace_draws_fresh_rule_arguments_on_every_step() {
        let core = crate::lang::elaborate_spec(BANK).expect("fixture");
        let law = core.laws.iter().find(|l| l.name == "bank_trace").expect("law");
        let sample = predicate(&core, law, &mut BTreeSet::new()).expect("predicate");
        let (params, body) = sample.split_once("=>").expect("parameters");
        assert_eq!(
            params.matches(" : ").count(),
            2,
            "rule arguments must not be parameters of the sample: {params}"
        );
        assert!(params.contains("(x1 : List (UInt64 × (Int) × (UInt8) × (UInt8)))"), "{params}");
        let (_, in_loop) = body
            .split_once("for (action, a1, a2, a3) in (x1.filter fun (_, a1, _, _) =>")
            .expect("step loop binds the arguments of every rule");
        assert!(in_loop.contains("(.input_deposit_0 a1)"), "{in_loop}");
        assert!(in_loop.contains("(.input_withdraw_1 a2 a3)"), "{in_loop}");
        assert!(in_loop.contains("(.input_settle_2)"), "{in_loop}");
        assert!(in_loop.contains("decide ((-(2^127) ≤ a1 ∧ a1 < 2^127))"), "{sample}");
    }

    #[test]
    fn trace_grades_every_step_result() {
        let core = crate::lang::elaborate_spec(BANK).expect("fixture");
        let law = core.laws.iter().find(|l| l.name == "bank_trace").expect("law");
        let sample = predicate(&core, law, &mut BTreeSet::new()).expect("predicate");
        assert!(!sample.contains("if let .ok"), "{sample}");
        for arm in [
            "| .ok (next, ev) =>",
            "| .propNone => pure ()",
            "| .refused code =>",
            "code == \"hook-unbound\"",
            "code == \"invalid-dispatch\"",
            "code.startsWith \"unsupported-builtin:\"",
            "| .timeout => return none",
        ] {
            assert!(sample.contains(arm), "missing `{arm}` in {sample}");
        }
    }

    #[test]
    fn trace_parameters_without_inputs_have_distinct_names() {
        let core = crate::lang::elaborate_spec(
            "machine Idle { tapes { } }
machine Rest { tapes { } }
law pair: forall a: Trace<Idle>, b: Trace<Rest>. a == a && b == b;",
        )
        .expect("fixture");
        let sample = predicate(&core, &core.laws[0], &mut BTreeSet::new()).expect("predicate");
        assert!(sample.contains("let tr0 := Idle_init_trace"), "{sample}");
        assert!(sample.contains("let tr1 := Rest_init_trace"), "{sample}");
        assert!(sample.contains("__KayoHooks.empty tr0 tr1"), "{sample}");
    }

    #[test]
    fn samples_have_machines_in_the_admitted_states_only() {
        let core = crate::lang::elaborate_spec(
            "machine Conn { tapes { n: U8 } states { Closed, Open } rule open(): Closed -> Open { n: x => x } }
machine Keep { tapes { c: Conn::Open, k: U8 } rule put(d: Conn::Open) { c: _ => d } }
law direct: forall c: Conn::Open. c is Conn::Open;
law any: forall c: Conn. c is Conn::Open;
law steps: forall [a, b] in Keep::steps. b.tapes.c is Conn::Open;
law trace: forall t: Trace<Keep>. match t { [a, ..] => a.tapes.c is Conn::Open, _ => true };",
        )
        .expect("fixture");
        let unknown: Vec<_> =
            core.laws.iter().map(|l| (l.name.as_str(), LawProofStatus::Unknown)).collect();
        if !crate::lang::compare::lean_toolchain_available() {
            return;
        }
        let dir = tempfile::tempdir().expect("tempdir");
        write(&core, &report_of(&unknown), dir.path()).expect("package");
        let run = |spec: &kayo_process::ProcessSpec| kayo_process::run(spec).expect("run");
        let built = run(&super::super::audit::lake_command()
            .current_dir(dir.path())
            .args(["build", "check-obligations"]));
        assert!(built.success(), "{}", String::from_utf8_lossy(&built.stdout));
        let bin = dir.path().join(".lake/build/bin/check-obligations");
        let out = run(&kayo_process::ProcessSpec::new(bin).current_dir(dir.path()).arg("--json"));
        let names: Vec<_> = unknown.iter().map(|(n, _)| *n).collect();
        let checks = parse_jsonl_diagnostics(&String::from_utf8_lossy(&out.stdout), &names)
            .expect("diagnostics");
        for (name, check) in &checks {
            match name.as_str() {
                "any" => assert!(matches!(check, Check::Falsified { .. }), "{name}: {check}"),
                _ => assert!(matches!(check, Check::Passed { .. }), "{name}: {check}"),
            }
        }
        assert_eq!(checks.len(), 4);
    }

    #[test]
    fn pending_laws_match_verdicts_by_name_past_a_top_level_premise() {
        let core = crate::lang::elaborate_spec(
            "premise top: forall a: U8. a + 1 == a;
law first: forall a: U8. a == a;
law second: forall a: U8. a + 0 == a;",
        )
        .expect("fixture");
        let names = |laws: Vec<&LawDecl>| laws.iter().map(|l| l.name.clone()).collect::<Vec<_>>();
        let report = report_of(&[
            ("second", LawProofStatus::Unknown),
            ("first", LawProofStatus::Proved),
        ]);
        assert_eq!(names(pending_laws(&core, &report).expect("matched")), ["second"]);
        let dir = tempfile::tempdir().expect("temporary project");
        assert_eq!(write(&core, &report, dir.path()).expect("emit checks"), 1);
        let report = report_of(&[
            ("first", LawProofStatus::Unknown),
            ("second", LawProofStatus::Proved),
        ]);
        assert_eq!(names(pending_laws(&core, &report).expect("matched")), ["first"]);
        for bad in [
            report_of(&[("first", LawProofStatus::Unknown)]),
            report_of(&[
                ("top", LawProofStatus::Unknown),
                ("first", LawProofStatus::Proved),
                ("second", LawProofStatus::Proved),
            ]),
            report_of(&[
                ("first", LawProofStatus::Unknown),
                ("first", LawProofStatus::Unknown),
            ]),
        ] {
            let err = pending_laws(&core, &bad).expect_err("mismatched report").to_string();
            assert!(err.contains("does not match"), "{err}");
        }
        if crate::lang::prove::z3_available() {
            let live = crate::lang::prove::prove_core_laws_with_z3(&core).expect("z3");
            assert!(pending_laws(&core, &live).expect("live report").is_empty());
        }
    }

    #[test]
    #[expect(clippy::disallowed_methods, reason = "reads a marker set by this test for its child process")]
    fn corrupt_obligations_cache_reports_decode_failure_and_recovers() {
        const CHILD: &str = "KAYO_TEST_CORRUPT_OBLIGATIONS_CACHE";
        if std::env::var_os(CHILD).is_none() {
            let output =
                kayo_process::ProcessSpec::new(std::env::current_exe().expect("test executable"))
                    .args([
                        "corrupt_obligations_cache_reports_decode_failure_and_recovers",
                        "--nocapture",
                    ])
                    .env(CHILD, "1")
                    .run()
                    .expect("test process");
            let stderr = output.stderr_lossy();
            assert!(output.success(), "{stderr}");
            for failure in ["read blob", "decode", "write reference"] {
                assert!(
                    stderr.contains(&format!("cache {failure} failed")),
                    "{stderr}"
                );
            }
            return;
        }
        let cache = crate::lang::cache::MemoryCache::new();
        let key = LeanObligationsKey {
            executable_key: "test",
        }
        .to_cache_key(detect_external_tools());
        cache
            .put_ref(
                key.domain,
                &key,
                kayo_kore::ContentDigest::from_bytes([0; 32]),
            )
            .expect("dangling reference");
        assert!(load_outcome_record::<bool>(&cache, &key).is_none());
        let mut invalid = key.clone();
        invalid.domain = "invalid namespace";
        store_outcome_record(&cache, &invalid, &false);
        store_outcome_record(&cache, &key, &false);
        let checks =
            cached_checks(Some(&cache), "test", &[], || Ok(BTreeMap::new())).expect("recompute");
        assert!(checks.is_empty());
        cached_checks(Some(&cache), "test", &[], || panic!("expected repaired cache"))
            .expect("warm");
    }

    #[test]
    fn check_error_is_never_cached() {
        let cache = crate::lang::cache::MemoryCache::new();
        let runs = std::cell::Cell::new(0_usize);
        let erroring = || {
            runs.set(runs.get() + 1);
            Ok(BTreeMap::from([
                ("a".to_owned(), Check::Passed { tests: 3 }),
                (
                    "b".to_owned(),
                    Check::Error {
                        message: "runner crashed".to_owned(),
                    },
                ),
            ]))
        };
        for _ in 0..2 {
            let checks =
                cached_checks(Some(&cache), "error-key", &["a", "b"], erroring).expect("run");
            assert!(matches!(checks["b"], Check::Error { .. }));
        }
        assert_eq!(runs.get(), 2, "Check::Error must re-execute on every call");

        let deterministic = || {
            runs.set(runs.get() + 1);
            Ok(BTreeMap::from([
                ("a".to_owned(), Check::Passed { tests: 3 }),
                ("b".to_owned(), Check::GaveUp { discards: 9 }),
            ]))
        };
        cached_checks(Some(&cache), "error-key", &["a", "b"], deterministic).expect("cold");
        cached_checks(Some(&cache), "error-key", &["a", "b"], || -> Result<_, LangError> {
            panic!("deterministic verdicts must be served from cache")
        })
        .expect("warm");
        assert_eq!(runs.get(), 3);
    }

    #[test]
    fn incomplete_verdict_map_is_never_cached() {
        let cache = crate::lang::cache::MemoryCache::new();
        let runs = std::cell::Cell::new(0_usize);
        for _ in 0..2 {
            cached_checks(Some(&cache), "partial-key", &["a", "b"], || {
                runs.set(runs.get() + 1);
                Ok(BTreeMap::from([("a".to_owned(), Check::Passed { tests: 1 })]))
            })
            .expect("run");
        }
        assert_eq!(runs.get(), 2);
        assert!(is_deterministic(&Check::Falsified {
            witness: "w".to_owned(),
            shrink_steps: 0,
            seed: "0".to_owned(),
        }));
        assert!(!is_deterministic(&Check::Error {
            message: String::new(),
        }));
    }

    #[test]
    fn partial_or_mismatched_diagnostics_are_rejected_and_never_cached() {
        let passed = |name: &str| {
            format!("{{\"name\":\"{name}\",\"status\":\"passed\",\"tests\":1,\"elapsedMs\":1}}\n")
        };
        let falsified = |name: &str| {
            format!(
                "{{\"name\":\"{name}\",\"status\":\"falsified\",\"witness\":\"w\",\"shrinkSteps\":0,\"seed\":\"0\",\"elapsedMs\":1}}\n"
            )
        };
        let expected = ["a", "b"];
        let complete = [passed("a"), passed("b")].concat();
        let refuted = [passed("a"), falsified("b")].concat();
        let validate =
            |code, stdout: &str| validated_diagnostics(code, stdout.as_bytes(), b"", &expected);
        assert_eq!(validate(Some(0), &complete).expect("all passed").len(), 2);
        assert!(matches!(
            validate(Some(1), &refuted).expect("one falsified")["b"],
            Check::Falsified { .. }
        ));

        let truncated = format!("{}{{\"name\":\"b\",\"status\":\"pas", passed("a"));
        let rejected = [
            ("omitted law", Some(0), passed("a")),
            ("empty output", Some(0), String::new()),
            (
                "duplicate law",
                Some(0),
                [passed("a"), passed("a"), passed("b")].concat(),
            ),
            (
                "conflicting duplicate",
                Some(1),
                [passed("a"), passed("b"), falsified("b")].concat(),
            ),
            (
                "law that is not pending",
                Some(0),
                [passed("a"), passed("b"), passed("c")].concat(),
            ),
            ("truncated diagnostic", Some(0), truncated),
            ("failure status with passing diagnostics", Some(1), complete.clone()),
            ("success status with a falsified law", Some(0), refuted),
            ("unknown status", Some(2), complete.clone()),
            ("killed runner", None, complete.clone()),
        ];
        for (case, code, stdout) in rejected {
            let cache = crate::lang::cache::MemoryCache::new();
            assert!(
                cached_checks(Some(&cache), "strict-key", &expected, || validate(code, &stdout))
                    .is_err(),
                "{case} must be rejected"
            );
            let reran = std::cell::Cell::new(false);
            cached_checks(Some(&cache), "strict-key", &expected, || {
                reran.set(true);
                validate(Some(0), &complete)
            })
            .expect("complete run");
            assert!(reran.get(), "{case} must not be cached");
        }
        assert!(
            validated_diagnostics(Some(0), b"\xff", b"", &[]).is_err(),
            "output that is not UTF-8 must be rejected"
        );

        let both = BTreeMap::from([
            ("a".to_owned(), Check::Passed { tests: 1 }),
            ("b".to_owned(), Check::Passed { tests: 1 }),
        ]);
        assert!(is_cacheable(&both, &expected));
        assert!(!is_cacheable(&both, &["a"]));
    }

    #[test]
    fn obligations_key_is_independent_of_the_checkout_location()
    -> Result<(), Box<dyn std::error::Error>> {
        use std::fs;

        let core = crate::lang::elaborate_spec("law identity: forall n: Int. n == n;")?;
        let template = format!(
            "require «kayo-prelude» from {}\nrequire «kayo-plausible» from {}\n",
            lean_str_lit(super::super::audit::PRELUDE_SLOT),
            lean_str_lit(super::super::audit::PLAUSIBLE_SLOT)
        );
        let files = [EmittedFile {
            path: "lakefile.lean".into(),
            contents: template.clone(),
        }];
        let mut keys = Vec::new();
        for checkout in ["a", "elsewhere/b"] {
            let tmp = tempfile::tempdir()?;
            let base = tmp.path().join(checkout);
            let prelude = base.join("kayo-prelude");
            let plausible = base.join("kayo-plausible");
            let helper = base.join("helper");
            for dir in [&prelude, &plausible, &helper] {
                fs::create_dir_all(dir)?;
                fs::write(dir.join("Proof.lean"), "def n := 0")?;
            }
            fs::write(
                plausible.join("lakefile.toml"),
                "[[require]]\nname='helper'\npath='../helper'",
            )?;
            let (prelude, plausible) = (prelude.canonicalize()?, plausible.canonicalize()?);
            keys.push(obligations_cache_key(&core, &["identity"], &files, &prelude, &plausible)?);

            let package = instantiate(
                crate::lang::backend::BackendOutput {
                    files: files.to_vec(),
                },
                &prelude,
                &plausible,
            );
            let lakefile = &package.files[0].contents;
            assert!(lakefile.contains(&lean_str_lit(&prelude.to_string_lossy())), "{lakefile}");
            assert!(lakefile.contains(&lean_str_lit(&plausible.to_string_lossy())), "{lakefile}");
            assert!(!lakefile.contains("{{KAYO_"), "{lakefile}");
        }
        assert_eq!(keys[0], keys[1]);
        Ok(())
    }

    #[test]
    fn outer_cache_tracks_both_libraries_and_their_dependencies()
    -> Result<(), Box<dyn std::error::Error>> {
        use std::fs;

        let tmp = tempfile::tempdir()?;
        let prelude = tmp.path().join("kayo-prelude");
        let plausible = tmp.path().join("kayo-plausible");
        let helper = tmp.path().join("helper");
        for dir in [&prelude, &plausible, &helper] {
            fs::create_dir(dir)?;
            fs::write(dir.join("Proof.lean"), "def n := 0")?;
        }
        fs::write(
            plausible.join("lakefile.toml"),
            "[[require]]\nname='helper'\npath='../helper'",
        )?;
        let cache = crate::lang::cache::MemoryCache::new();
        let core = crate::lang::elaborate_spec("law identity: forall n: Int. n == n;")?;
        let check = |tests| {
            let key = obligations_cache_key(&core, &["identity"], &[], &prelude, &plausible)?;
            cached_checks(Some(&cache), &key, &["identity"], || {
                Ok(BTreeMap::from([(
                    "identity".into(),
                    Check::Passed { tests },
                )]))
            })
        };
        let initial = check(1)?;
        assert_eq!(initial, check(99)?);
        for (i, dir) in [&prelude, &plausible, &helper].into_iter().enumerate() {
            fs::write(dir.join("Proof.lean"), "def n := 1")?;
            let tests = i + 2;
            assert_eq!(check(tests)?["identity"], Check::Passed { tests });
            assert_eq!(check(99)?["identity"], Check::Passed { tests });
        }
        fs::remove_dir_all(helper)?;
        assert!(check(99).is_err());
        Ok(())
    }

    #[test]
    fn jsonl_roundtrip_handles_escaped_witnesses_and_rejects_omitted_laws() {
        let jsonl = concat!(
            "{\"name\":\"escaped_law\",\"status\":\"falsified\",",
            "\"witness\":\"\\\"a\\\\b\\nc\\td\\\"\",\"shrinkSteps\":3,",
            "\"seed\":\"12345678901234567890\",\"elapsedMs\":1}\n",
            "{\"name\":\"ok_law\",\"status\":\"passed\",\"tests\":500,\"elapsedMs\":2}\n"
        );
        let parsed =
            parse_jsonl_diagnostics(jsonl, &["escaped_law", "ok_law"]).expect("valid jsonl");
        assert_eq!(
            parsed.get("escaped_law"),
            Some(&Check::Falsified {
                witness: "\"a\\b\nc\td\"".to_owned(),
                shrink_steps: 3,
                seed: "12345678901234567890".to_owned(),
            })
        );
        assert_eq!(parsed.get("ok_law"), Some(&Check::Passed { tests: 500 }));

        let err = parse_jsonl_diagnostics(jsonl, &["escaped_law", "ok_law", "missing_law"])
            .expect_err("omitted law must fail closed");
        assert!(err.to_string().contains("missing_law"), "{err}");
    }
}
