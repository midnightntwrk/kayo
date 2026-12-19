//! Certify concrete traces and discharge the available equation and handler proofs.

use super::{
    CoreMachine, CoreProgram, LangError, LeanBackend, LeanEmitCtx, LeanMonad, TOOLCHAIN, TypeCtx,
    VariantDecl, VariantKind, expr::lean_str_lit, lean_ident, lean_type,
};
use crate::lang::{
    backend::{
        Backend, EmittedFile,
        symbolic::{SymbolicBackend, lower::esc},
    },
    core_eval::{EvalOutcome, Val, eval_program},
    core_ir::{Expr, LawBody, TestDecl, TypeExpr, WhereClause},
};
use kayo_bundle::NullTelemetrySink;
use kayo_kore::{Definition, Pattern, Sentence, Sort, parse_definition, parse_pattern};
use kayo_symbolic::{
    ExecutionBudget, NativeSymbolicEngine, RunRequest, RuntimeConfig, StopReason, SymbolicEngine,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
    fs,
    path::Path,
};

fn error(e: impl Into<String>) -> LangError {
    LangError::Backend {
        backend: "certify",
        detail: e.into(),
    }
}

/// A complete Lake project, including the original definition and the trace driver.
pub struct Certification {
    /// Number of certified transitions, including handled inputs.
    pub steps: usize,
    /// Distinct symbol profiles checked against the parsed definition.
    pub constructors: usize,
    /// Project-relative sources.
    pub files: Vec<EmittedFile>,
}

impl Certification {
    /// Write changed sources without disturbing other files or Lake artifacts.
    ///
    /// # Errors
    /// Returns a backend error on filesystem failure.
    pub fn write(&self, dir: &Path) -> Result<usize, LangError> {
        let mut count = 0;
        for file in &self.files {
            let path = dir.join(&file.path);
            if fs::read(&path).is_ok_and(|bytes| bytes == file.contents.as_bytes()) {
                continue;
            }
            if let Some(parent) = path.parent() {
                fs::create_dir_all(parent).map_err(|e| error(e.to_string()))?;
            }
            fs::write(path, &file.contents).map_err(|e| error(e.to_string()))?;
            count += 1;
        }
        Ok(count)
    }
}

fn project_run(expr: &Expr, name: &str) -> Option<Expr> {
    match expr {
        Expr::MachineRun { machine, .. } if machine == name => Some(expr.clone()),
        Expr::Let { value, body, .. } => project_run(value, name).or_else(|| {
            let inner = project_run(body, name)?;
            let mut scoped = expr.clone();
            if let Expr::Let { body, .. } = &mut scoped {
                **body = inner;
            }
            Some(scoped)
        }),
        Expr::Field { base, .. } => project_run(base, name),
        Expr::Call { args, .. } => args.iter().find_map(|arg| project_run(arg, name)),
        Expr::Tuple(a, b, _) => project_run(a, name).or_else(|| project_run(b, name)),
        _ => None,
    }
}

fn driver(core: &CoreProgram, name: &str, run: Option<&Expr>) -> Result<CoreProgram, LangError> {
    let test = if let Some(run) = run {
        if !matches!(run,Expr::MachineRun{machine,..} if machine==name) {
            return Err(error(format!("expected {name}::run")));
        }
        TestDecl {
            name: "certify".into(),

            body: run.clone(),
            hook_binds: vec![],
        }
    } else {
        core.tests
            .iter()
            .find_map(|test| {
                Some(TestDecl {
                    body: project_run(&test.body, name)?,
                    ..test.clone()
                })
            })
            .ok_or_else(|| error(format!("no test runs {name}::run")))?
    };
    let mut program = core.clone();
    program.tests = vec![test];
    Ok(program)
}

fn definition(core: &CoreProgram) -> Result<(String, Definition), LangError> {
    let file = SymbolicBackend
        .emit(core)?
        .files
        .into_iter()
        .find(|f| f.path == "definition.kore")
        .ok_or_else(|| error("missing definition.kore"))?;
    let def = parse_definition(&file.contents).map_err(|e| error(e.to_string()))?;
    Ok((file.contents, def))
}

fn execute(def: &Definition) -> Result<Pattern, LangError> {
    let budget = ExecutionBudget::default()
        .with_max_steps(20_000)
        .with_max_polls(500_000);
    let config = RuntimeConfig::new().with_budget(budget).into_arc();
    let engine = NativeSymbolicEngine::from_kore_definition(def, "KAYO-SPEC", config)
        .map_err(|e| error(e.to_string()))?;
    let entry = parse_pattern("LblTestMain{}()").map_err(|e| error(e.to_string()))?;
    let req = RunRequest::single_path(entry).with_budget(budget);
    let mut result = engine
        .run(&req, &NullTelemetrySink)
        .map_err(|e| error(e.to_string()))?;
    if result.stop_reason != StopReason::Finished || result.states.len() != 1 {
        return Err(error(format!(
            "incomplete symbolic run: {:?}",
            result.stop_reason
        )));
    }
    result
        .states
        .pop()
        .ok_or_else(|| error("missing symbolic result"))
}

fn app<'a>(p: &'a Pattern, head: &str) -> Result<&'a [Pattern], LangError> {
    if let Pattern::Application {
        symbol,
        args,
        sort_args,
    } = p
        && symbol.as_str() == head
        && sort_args.is_empty()
    {
        return Ok(args);
    }
    Err(error(format!(
        "expected {head}, got {}",
        p.to_kore_string()
    )))
}

fn ground(p: &Pattern) -> Result<String, LangError> {
    match p {
        Pattern::Application {
            symbol,
            args,
            sort_args,
        } if sort_args.is_empty() => {
            let ps = args.iter().map(ground).collect::<Result<Vec<_>, _>>()?;
            Ok(format!(
                "ctor {} [{}]",
                lean_str_lit(symbol.as_str()),
                ps.join(", ")
            ))
        }
        Pattern::DomainValue {
            sort: Sort::Actual { name, args },
            value,
        } if args.is_empty() => Ok(format!(
            ".dv (.app {} []) {}",
            lean_str_lit(name.as_str()),
            lean_str_lit(value)
        )),
        _ => Err(error("non-ground symbolic value")),
    }
}

fn symbolic_rows(p: &Pattern, name: &str) -> Result<Vec<String>, LangError> {
    let [head] = app(p, "LblVList")? else {
        return Err(error("invalid symbolic trace"));
    };
    let mut chain = head;
    let mut rows = vec![];
    while let Ok([step, tail]) = app(chain, "LblLCons") {
        let [Pattern::DomainValue { value, sort }, _, _, _] = app(step, "LblVStep")? else {
            return Err(error("invalid symbolic step"));
        };
        if !value.chars().eq(name.bytes().map(char::from)) || *sort != Sort::concrete("SortString")
        {
            return Err(error("wrong symbolic machine"));
        }
        rows.push(ground(step)?);
        chain = tail;
    }
    if !app(chain, "LblLNil")?.is_empty() {
        return Err(error("malformed trace tail"));
    }
    Ok(rows)
}

fn literal(core: &CoreProgram, value: &Val) -> Result<String, LangError> {
    let lit = |v: &Val| literal(core, v);
    let elements = |vs: &[Val]| vs.iter().map(lit).collect::<Result<Vec<_>, _>>();
    Ok(match value {
        Val::Unit => "()".into(),
        Val::Bool(v) => v.to_string(),
        Val::Z(v) => v.to_string(),
        Val::Int(_, v) => v.to_string(),
        Val::U256(v) => v.to_dec_string(),
        Val::Str(v) => lean_str_lit(v),
        Val::None => "none".into(),
        Val::Some(v) => format!("(some {})", lit(v)?),
        Val::Ok(v) => format!("(.ok {})", lit(v)?),
        Val::Err(v) => format!("(.error {})", lit(v)?),
        Val::Tuple(a, b) => format!("({}, {})", lit(a)?, lit(b)?),
        Val::List(vs) => format!("[{}]", elements(vs)?.join(", ")),
        Val::Ctor(_, v, args) if args.is_empty() => format!(".{v}"),
        Val::Ctor(_, v, args) => format!("(.{v} {})", elements(args)?.join(" ")),
        Val::CtorStruct(owner, v, fields) => {
            let variants = core
                .enums
                .iter()
                .find(|e| e.name == *owner)
                .map(|e| &e.variants)
                .or_else(|| {
                    core.machines
                        .iter()
                        .find(|m| m.name == *owner)
                        .map(|m| &m.states)
                });
            let Some(VariantKind::Struct(fs)) = variants
                .and_then(|vs| vs.iter().find(|x| x.name == *v))
                .map(|x| &x.kind)
            else {
                return Err(error("unknown variant"));
            };
            let args = fs
                .iter()
                .map(|f| lit(&fields[&f.name]))
                .collect::<Result<Vec<_>, _>>()?;
            format!("(.{v} {})", args.join(" "))
        }
        Val::Struct(_, fields) => record(core, fields)?,
        Val::Step {
            tapes,
            state,
            event,
            ..
        } => format!(
            "⟨{}, {}, {}⟩",
            record(core, tapes)?,
            lit(state)?,
            lit(event)?
        ),
        _ => return Err(error("unsupported trace value")),
    })
}

fn record(core: &CoreProgram, fields: &BTreeMap<String, Val>) -> Result<String, LangError> {
    let fs = fields
        .iter()
        .map(|(k, v)| Ok(format!("{} := {}", lean_ident(k), literal(core, v)?)))
        .collect::<Result<Vec<_>, LangError>>()?;
    Ok(format!("{{ {} }}", fs.join(", ")))
}

fn encoder(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::I64 => "(valInt 4)".into(),
        TypeExpr::List(t) => format!("(valList ∘ encodeList {})", encoder(t)),
        TypeExpr::Option(t) => format!("(encodeOption {})", encoder(t)),
        TypeExpr::Result(ok, err) => format!("(encodeExcept {} {})", encoder(ok), encoder(err)),
        TypeExpr::Tuple(a, b, ..) => format!("(encodePair {} {})", encoder(a), encoder(b)),
        _ => "toKore".into(),
    }
}

fn field_chain<'a>(fields: impl Iterator<Item = (&'a str, String)>) -> String {
    fields
        .collect::<BTreeMap<_, _>>()
        .into_iter()
        .rev()
        .fold("fieldNil".to_owned(), |tail, (name, value)| {
            format!("(fieldCons {} ({value}) {tail})", lean_str_lit(name))
        })
}

fn record_chain<'a>(fields: impl Iterator<Item = (&'a str, &'a TypeExpr)>) -> String {
    field_chain(fields.map(|(name, ty)| (name, format!("{} x.{}", encoder(ty), lean_ident(name)))))
}

#[derive(Default)]
struct Encoders {
    source: String,
    seen: BTreeSet<String>,
}

impl Encoders {
    fn variants(&mut self, ty: &str, owner: &str, vs: &[VariantDecl]) {
        let _ = writeln!(self.source, "instance : ToKore {ty} where\n  toKore");
        for v in vs {
            let (head, len, payload) = match &v.kind {
                VariantKind::Unit => ("valCtor", 0, "listNil".to_owned()),
                VariantKind::Tuple(ts) => {
                    let args = ts
                        .iter()
                        .enumerate()
                        .rev()
                        .fold("listNil".to_owned(), |tail, (i, t)| {
                            format!("(listCons ({} a{i}) {tail})", encoder(t))
                        });
                    ("valCtor", ts.len(), args)
                }
                VariantKind::Struct(fs) => {
                    let fields = field_chain(
                        fs.iter()
                            .enumerate()
                            .map(|(i, f)| (f.name.as_str(), format!("{} a{i}", encoder(&f.ty)))),
                    );
                    ("valCtorS", fs.len(), fields)
                }
            };
            let pat = (0..len).fold(format!(".{}", v.name), |mut pat, i| {
                let _ = write!(pat, " a{i}");
                pat
            });
            let _ = writeln!(
                self.source,
                "    | {pat} => {head} {} {} {payload}",
                lean_str_lit(owner),
                lean_str_lit(&v.name)
            );
        }
        self.source.push('\n');
    }

    fn data(&mut self, core: &CoreProgram, t: &TypeExpr) -> Result<(), LangError> {
        match t {
            TypeExpr::List(a) | TypeExpr::Option(a) => self.data(core, a)?,
            TypeExpr::Result(a, b) | TypeExpr::Tuple(a, b, ..) => {
                self.data(core, a)?;
                self.data(core, b)?;
            }
            TypeExpr::Named(name, args) if args.is_empty() && self.seen.insert(name.clone()) => {
                if let Some(e) = core.enums.iter().find(|e| e.name == *name) {
                    self.payloads(core, &e.variants)?;
                    self.variants(name, name, &e.variants);
                } else if let Some(s) = core.structs.iter().find(|s| s.name == *name) {
                    for f in &s.fields {
                        self.data(core, &f.ty)?;
                    }
                    let fields = record_chain(s.fields.iter().map(|f| (f.name.as_str(), &f.ty)));
                    let _ = writeln!(
                        self.source,
                        "instance : ToKore {name} where\n  toKore x := valStruct {} {fields}\n",
                        lean_str_lit(name)
                    );
                } else {
                    return Err(error(format!("unknown type {name}")));
                }
            }
            TypeExpr::Named(_, args) if args.is_empty() => (),
            TypeExpr::Unit
            | TypeExpr::U8
            | TypeExpr::U16
            | TypeExpr::U32
            | TypeExpr::U64
            | TypeExpr::U256
            | TypeExpr::I64
            | TypeExpr::Int
            | TypeExpr::Bool
            | TypeExpr::Str => (),
            _ => return Err(error(format!("no ToKore encoder for {t:?}"))),
        }
        Ok(())
    }

    fn payloads(&mut self, core: &CoreProgram, vs: &[VariantDecl]) -> Result<(), LangError> {
        for v in vs {
            match &v.kind {
                VariantKind::Unit => (),
                VariantKind::Tuple(ts) => {
                    for t in ts {
                        self.data(core, t)?;
                    }
                }
                VariantKind::Struct(fs) => {
                    for f in fs {
                        self.data(core, &f.ty)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn machine(core: &CoreProgram, m: &CoreMachine) -> Result<Self, LangError> {
        let mut enc = Self::default();
        let name = &m.name;
        for t in &m.tapes {
            enc.data(core, &t.ty)?;
        }
        if let Some(t) = &m.emits {
            enc.data(core, t)?;
        }
        if !m.states.is_empty() {
            enc.payloads(core, &m.states)?;
            enc.variants(&format!("{name}State"), name, &m.states);
        }
        let tapes = record_chain(m.tapes.iter().map(|t| (t.name.as_str(), &t.ty)));
        let machine = lean_str_lit(name);
        let event = m.emits.as_ref().map_or_else(|| "toKore".into(), encoder);
        let _ = writeln!(
            enc.source,
            r"instance : ToKore {name}Tapes where
  toKore x := {tapes}

instance : ToKore {name}Cfg where
  toKore c := cfg {machine} (toKore c.tapes) (toKore c.state) hooksNil

instance : ToKore {name}StepRec where
  toKore r := valStep {machine} (toKore r.tapes) (toKore r.state) (encodeOption {event} r.event)
"
        );
        Ok(enc)
    }
}

fn check_constructors(def: &Definition) -> Result<usize, LangError> {
    let val = Sort::concrete("SortVal");
    let int = Sort::concrete("SortInt");
    let boolean = Sort::concrete("SortBool");
    let string = Sort::concrete("SortString");
    let cfg = Sort::concrete("SortMCfg");
    let profiles: &[(&str, &[&Sort], &Sort)] = &[
        ("LblVInt", &[&int, &int], &val),
        ("LblVU256", &[&int], &val),
        ("LblVBool", &[&boolean], &val),
        ("LblVStr", &[&string], &val),
        ("LblVUnit", &[], &val),
        ("LblVTuple", &[&val, &val], &val),
        ("LblVSome", &[&val], &val),
        ("LblVNone", &[], &val),
        ("LblVOk", &[&val], &val),
        ("LblVErr", &[&val], &val),
        ("LblLNil", &[], &val),
        ("LblLCons", &[&val, &val], &val),
        ("LblVList", &[&val], &val),
        ("LblFNil", &[], &val),
        ("LblFCons", &[&string, &val, &val], &val),
        ("LblVStruct", &[&string, &val], &val),
        ("LblVCtor", &[&string, &string, &val], &val),
        ("LblVCtorS", &[&string, &string, &val], &val),
        ("LblVStep", &[&string, &val, &val, &val], &val),
        ("LblHNil", &[], &val),
        ("LblMCfg", &[&string, &val, &val, &val], &cfg),
    ];
    for &(name, params, result) in profiles {
        let module = if result == &cfg {
            "KAYO-MACHINE"
        } else {
            "KAYO-SPEC"
        };
        let ok = def
            .modules
            .iter()
            .filter(|m| m.name.as_str() == module)
            .flat_map(|m| &m.sentences)
            .any(|s| {
                let Sentence::SymbolDecl {
                    symbol,
                    sort_vars,
                    arg_sorts,
                    result_sort,
                    attributes,
                } = s
                else {
                    return false;
                };
                symbol.as_str() == name
                    && sort_vars.is_empty()
                    && arg_sorts.iter().eq(params.iter().copied())
                    && result_sort == result
                    && ["constructor", "functional", "injective"]
                        .iter()
                        .all(|a| attributes.find_by_symbol(a).is_some())
            });
        if !ok {
            return Err(error(format!(
                "KORE constructor mismatch for {name}/{}",
                params.len()
            )));
        }
    }
    Ok(profiles.len())
}

fn proofs(
    core: &CoreProgram,
    m: &CoreMachine,
    trace: &[Val],
    encoders: &str,
    root: &str,
) -> Result<String, LangError> {
    let name = &m.name;
    let n = trace.len() - 1;
    let records = trace
        .iter()
        .map(|x| literal(core, x))
        .collect::<Result<Vec<_>, _>>()?
        .join(",\n   ");
    let types = TypeCtx::from_core(core);
    let mut ctx = LeanEmitCtx::new(core, &types, LeanMonad::Res);
    let test = &core.tests[0];
    let hooks = ctx.emit_hooks_override(&test.hook_binds);
    let run = ctx.emit_expr(&test.body, None);
    let ev = m.emits.as_ref().map_or_else(|| "Unit".into(), lean_type);
    let mut out = format!(
        r"import KayoPrelude
import Spec
import KayoBridge

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
open KayoSpec KayoBridge KoreLean KoreLean.Bridge
namespace Bridge.{name}

{encoders}
abbrev Handler := {name}Cfg → Outcome (Option ({name}Cfg × Option {ev}))

def setup : Outcome (__KayoHooks × {name}Tapes × Handler) := do
  let __kayo_hooks := __KayoHooks.empty
  let __kayo_hooks ← {hooks}
  let {name}_run_with := fun (h : __KayoHooks) (t : {name}Tapes) (k : Handler) =>
    Outcome.ok (h, t, k)
  {run}

def hooks : __KayoHooks :=
  match setup with
  | .ok (h, _, _) => h
  | _ => __KayoHooks.empty

def handle (c : {name}Cfg) : Outcome (Option ({name}Cfg × Option {ev})) := do
  let (_, _, k) ← setup
  k c

def trace : List {name}StepRec :=
  [{records}]

theorem run_checked : (do
    let (h, t, k) ← setup
    {name}_run_with h t k) = Outcome.ok trace := rfl

abbrev Node := Fin ({n} + 1)
def row (i : Node) : {name}StepRec := trace.get ⟨i.val, i.isLt⟩
def config (i : Node) : {name}Cfg := ⟨(row i).tapes, (row i).state⟩

def handled (a b : {name}Cfg) : Prop :=
  {name}_step_fn hooks a = .propNone ∧ ∃ ev, handle a = .ok (some (b, ev))

def transition (a b : {name}Cfg) : Prop := {name}StepRel hooks a b ∨ handled a b

def stepOut (c : {name}Cfg) : Option (Option ({name}Cfg × Option {ev})) :=
  match {name}_step_fn hooks c with
  | .ok r => some (some r)
  | .propNone => some none
  | _ => none

def handleOut (c : {name}Cfg) : Option ({name}Cfg × Option {ev}) :=
  match handle c with
  | .ok r => r
  | _ => none

theorem steps : ∀ i : Fin {n}, transition (config i.castSucc) (config i.succ) := fun i =>
  KayoBridge.Trace.replayTrace_steps
    (fun r : {name}StepRec => ({name}Cfg.mk r.tapes r.state))
    (fun c ev => ({name}StepRec.mk c.tapes c.state ev))
    (fun _ _ => rfl)
    stepOut handleOut transition
    (fun {{a b ev}} h => by
      unfold stepOut at h
      cases hs : {name}_step_fn hooks a <;> simp [hs] at h
      rcases h with ⟨rfl, rfl⟩
      exact .inl ⟨ev, {name}_step_sound hs⟩)
    (fun {{a b ev}} hs hh => by
      unfold stepOut at hs
      unfold handleOut at hh
      cases h1 : {name}_step_fn hooks a <;> simp [h1] at hs
      cases h2 : handle a <;> simp [h2] at hh
      exact .inr ⟨h1, ev, by simpa [hh] using h2⟩)
    (show KayoBridge.Trace.replayTrace
      (fun r : {name}StepRec => ({name}Cfg.mk r.tapes r.state))
      (fun c ev => ({name}StepRec.mk c.tapes c.state ev))
      stepOut handleOut {n} (row 0) = trace from rfl)
    i.val (Nat.succ_lt_succ i.isLt)
"
    );
    transfer(&mut out, name, n, root, has_handler(&test.body));
    for law in &core.laws {
        if let LawBody::Steps { machine, .. } = &law.body
            && machine == name
        {
            let l = lean_ident(&law.name);
            let _ = writeln!(
                out,
                "theorem trace_{l} : __kayo_law_{l} hooks trace = .ok true := rfl"
            );
        }
    }
    let _ = writeln!(out, "\nend Bridge.{name}");
    Ok(out)
}

fn has_handler(expr: &Expr) -> bool {
    match expr {
        Expr::Let { body, .. } => has_handler(body),
        Expr::MachineRun { handle_arms, .. } => !handle_arms.is_empty(),
        _ => false,
    }
}

fn transfer(out: &mut String, name: &str, n: usize, root: &str, handled: bool) {
    let (extra, case) = if handled {
        (
            "    (inputs : KayoSpec.Preserved handled I)\n",
            "exact inputs h",
        )
    } else {
        ("", "obtain ⟨_, ev, hit⟩ := h; cases hit")
    };
    let _ = writeln!(
        out,
        r#"
theorem stopped : {name}_step_fn hooks (config {n}) = .propNone ∧
    handle (config {n}) = .ok none := ⟨rfl, rfl⟩

def chart := KayoBridge.Trace.chart "{root}" {n}
abbrev request := chart.request

theorem p3 : P3 KayoBridge.Model.standard request := chart.checked.p3
theorem hasStart : HasStart KayoBridge.Model.standard request := chart.checked.hasStart
theorem client : Client chart.view KayoBridge.Model.standard request 0
    (KayoSpec.Terminal chart.view.step) := chart.checked.client
theorem simulation : Simulation chart.view KayoBridge.Model.standard request 0 := client.toSimulation
theorem coverage : Coverage chart.view KayoBridge.Model.standard request 0 := simulation.toCoverage

theorem safety_transfer {{I : {name}Cfg → Prop}} (pres : {name}Preserved hooks I)
{extra}    (init : I (config 0)) {{w : Frame}} {{ρ : Valuation w.M}}
    (hw : w.Realizes KayoBridge.Model.standard request) (sorted : ρ.Sorted w.sig KSort.var) :
    Included (w.Reachable Chart.ty (w.M.denotes ρ request.start))
      (chart.view.Image w ρ (I ∘ config)) := by
  have inv : KayoSpec.Preserved transition I := by
    rintro a b (h | h)
    · exact pres h
    · {case}
  exact transfer_safety (KayoBridge.Trace.preserved config steps inv) init coverage hw sorted

theorem duration_exact (t : Nat) : Duration KayoBridge.Model.standard request t ↔ t = {n} :=
  KayoBridge.Trace.duration "{root}" {n} t
"#
    );
}

fn equation_head(p: &Pattern) -> Option<&str> {
    if let Pattern::Implies { right, .. } = p
        && let Pattern::Equals { left, .. } = right.as_ref()
        && let Pattern::Application { symbol, .. } = left.as_ref()
    {
        Some(symbol.as_str())
    } else {
        None
    }
}

fn equation_slice(def: &Definition) -> String {
    let mut pending = vec![];
    let mut groups = BTreeMap::<_, Vec<_>>::new();
    for sentence in def.modules.iter().flat_map(|m| &m.sentences) {
        if let Sentence::Axiom { pattern, .. } = sentence {
            if let Some(head) = equation_head(pattern) {
                groups.entry(head).or_default().push(pattern.as_ref());
            } else if matches!(pattern.as_ref(), Pattern::Rewrites { .. }) {
                pending.push(pattern.as_ref());
            }
        }
    }
    let mut heads = BTreeSet::from(["LblPickStep"]);
    pending.extend(groups.remove("LblPickStep").unwrap_or_default());
    while let Some(p) = pending.pop() {
        if let Pattern::Application { symbol, .. } = p
            && heads.insert(symbol.as_str())
            && let Some(eqs) = groups.remove(symbol.as_str())
        {
            pending.extend(eqs);
        }
        p.direct_children(&mut pending);
    }
    let mut slice = def.clone();
    for m in &mut slice.modules {
        m.sentences.retain(|s| match s {
            Sentence::SymbolDecl { symbol, .. } | Sentence::HookedSymbolDecl { symbol, .. } => {
                heads.contains(symbol.as_str())
            }
            Sentence::Axiom { pattern, .. } => {
                matches!(pattern.as_ref(), Pattern::Rewrites { .. })
                    || equation_head(pattern).is_some_and(|head| heads.contains(head))
            }
            Sentence::Import { .. }
            | Sentence::SortDecl { .. }
            | Sentence::HookedSortDecl { .. } => true,
            _ => false,
        });
    }
    slice.to_kore_string()
}

struct EquationAdapter {
    project: &'static str,
    result: &'static str,
    inputs: &'static str,
}

fn equation_adapter(m: &CoreMachine) -> Option<EquationAdapter> {
    let name = m.name.as_str();
    let tapes: &[&str] = match name {
        "TokenBank" => &["alice", "bob", "gas"],
        "DisjointStepper" => &["x", "y", "fuel"],
        "Guarded" => &["x", "done"],
        "Utxo" => &["unspent", "paid"],
        "Sm83Coroutine" => &["ops", "a", "b"],
        _ => return None,
    };
    if !m
        .tapes
        .iter()
        .map(|t| t.name.as_str())
        .eq(tapes.iter().copied())
    {
        return None;
    }
    let inputs = "rfl";
    Some(match name {
        "TokenBank" => EquationAdapter {
            project: r"def project (s : TokenBankCfg) : Reference.TokenBankCfg :=
  ⟨⟨s.tapes.alice, s.tapes.bob, s.tapes.gas⟩, ()⟩",
            result: r"  simp only [project, Reference.TokenBank_step_fn, TokenBank_step_fn, Reference.kayoDispatch,
    kayoDispatch, Reference.TokenBank_rule_transfer_one_0, TokenBank_rule_transfer_one_0,
    Bind.bind, Pure.pure, KayoLift.kLift]
  cases (decide (s.tapes.alice > 0)) <;> cases (decide (s.tapes.gas ≥ 2)) <;>
    cases KayoInt.kSub s.tapes.alice 1 <;> cases KayoInt.kAdd s.tapes.bob 1 <;> cases KayoInt.kSub s.tapes.gas 2 <;> rfl",
            inputs,
        },
        "DisjointStepper" => EquationAdapter {
            project: r"def project (s : DisjointStepperCfg) : Reference.DisjointStepperCfg :=
  ⟨⟨s.tapes.x, s.tapes.y, s.tapes.fuel⟩, ()⟩",
            result: r"  simp only [project, Reference.DisjointStepper_step_fn, DisjointStepper_step_fn, Reference.kayoDispatch,
    kayoDispatch, Reference.DisjointStepper_rule_transfer_left_0, DisjointStepper_rule_transfer_left_0, Reference.DisjointStepper_rule_transfer_right_1, DisjointStepper_rule_transfer_right_1,
    Bind.bind, Pure.pure, KayoLift.kLift]
  cases (decide (s.tapes.fuel > 0)) <;> cases (decide (s.tapes.x > s.tapes.y)) <;> cases (decide (s.tapes.x < s.tapes.y)) <;> try rfl
  all_goals cases KayoInt.kSub s.tapes.fuel 1 <;>
    first | (cases KayoInt.kSub s.tapes.x 1 <;> cases KayoInt.kAdd s.tapes.y 1 <;> rfl)
          | (cases KayoInt.kAdd s.tapes.x 1 <;> cases KayoInt.kSub s.tapes.y 1 <;> rfl)",
            inputs,
        },
        "Guarded" => EquationAdapter {
            project: r"def project (s : GuardedCfg) : Reference.GuardedCfg :=
  ⟨⟨s.tapes.x, s.tapes.done⟩, ()⟩",
            result: r"  cases done : s.tapes.done <;> simp only [done, project, Reference.Guarded_step_fn, Guarded_step_fn, Reference.kayoDispatch,
    kayoDispatch, Reference.Guarded_rule_bad_branch_0, Guarded_rule_bad_branch_0, Reference.Guarded_rule_good_branch_1, Guarded_rule_good_branch_1,
    Bind.bind, Pure.pure, KayoLift.kLift]
  all_goals cases (decide (s.tapes.x > 50)) <;> cases (decide (s.tapes.x ≤ 50)) <;>
    cases KayoInt.kAdd s.tapes.x 100 <;> cases KayoInt.kAdd s.tapes.x 1 <;> rfl",
            inputs,
        },
        "Utxo" => EquationAdapter {
            project: r"def project (s : UtxoCfg) : Reference.UtxoCfg :=
  ⟨⟨s.tapes.unspent, s.tapes.paid⟩, match s.state with | .Available => .Available | .Spent => .Spent⟩",
            result: r"  cases hs : s.state <;> simp only [hs, project, Reference.Utxo_step_fn, Utxo_step_fn, Reference.kayoDispatch,
    kayoDispatch, Reference.Utxo_rule_redeem_0, Utxo_rule_redeem_0,
    Bind.bind, Pure.pure, KayoLift.kLift]
  all_goals cases (decide (s.tapes.unspent > 0)) <;> cases (s.tapes.paid == 0) <;> cases KayoInt.kAdd s.tapes.paid s.tapes.unspent <;> rfl",
            inputs: r"cases s with | mk t st => cases st <;> rfl",
        },
        "Sm83Coroutine" => EquationAdapter {
            project: r"def reg : Reg → Reference.Reg
  | .A => .A
  | .B => .B

def op : Op → Reference.Op
  | .IncA => .IncA
  | .Halt => .Halt
  | .ReadJoy r => .ReadJoy (reg r)

def project (s : Sm83CoroutineCfg) : Reference.Sm83CoroutineCfg :=
  ⟨⟨s.tapes.ops.map op, s.tapes.a, s.tapes.b⟩, match s.state with
    | .Running => .Running
    | .WaitingJoypad r => .WaitingJoypad (reg r)
    | .Halted => .Halted⟩

theorem ops_eq (ops : List Op) :
    encodeList toKore (ops.map op) = encodeList toKore ops := by
  induction ops with
  | nil => rfl
  | cons o os ih =>
    simp only [List.map_cons, encodeList, ih]
    rcases o with ⟨_ | _⟩ | _ | _ <;> rfl",
            result: r"  rcases s with ⟨⟨_ | ⟨⟨_ | _⟩ | _ | _, _⟩, _, _⟩, _ | _ | _⟩ <;>
    first | rfl | (simp only [project, List.map_cons, op, reg,
      Reference.Sm83Coroutine_step_fn, Sm83Coroutine_step_fn,
      Reference.Sm83Coroutine_rule_req_joypad_0, Sm83Coroutine_rule_req_joypad_0,
      Reference.Sm83Coroutine_rule_halt_cpu_3, Sm83Coroutine_rule_halt_cpu_3,
      Reference.Sm83Coroutine_rule_inc_a_2, Sm83Coroutine_rule_inc_a_2,
      Reference.kayoDispatch, kayoDispatch, Bind.bind, Pure.pure,
      convert, Layout.output, layout, fields, toKore, Function.comp_apply]; erw [ops_eq]; rfl)",
            inputs: r"rcases s with ⟨_, _ | ⟨_ | _⟩ | _⟩ <;>
      simp only [project, layout, fields, toKore, Function.comp_apply] <;> erw [ops_eq] <;> rfl",
        },
        _ => return None,
    })
}

fn equation_certificate(name: &str, adapter: &EquationAdapter) -> String {
    let EquationAdapter {
        project,
        result,
        inputs,
    } = adapter;
    format!(
        r"import Bridge.{name}
import KayoBridge.EqSim
import KayoBridge.EqExamples

set_option autoImplicit false
set_option maxHeartbeats 8000000
open KayoSpec KayoBridge KoreLean GeneralSimExamples.{name}
namespace Bridge.{name}.EqCert

def equations : EmittedEqSet := emittedEqs
def rewrite : Rule := rules.emitted
def profiles : List SymbolDecl := rules.symbols
def model := termModel equations
def projected := model.projected rules

theorem eqSound : EqSound model equations := term_sound

{project}

def fields : Layout {name}Cfg := ⟨fun s => toKore s.tapes, fun s => toKore s.state⟩

def convert {{α : Type}} : KayoRule α → Reference.KayoRule α
  | .ok a => .ok a
  | .propNone => .propNone
  | .refused e => .refused e
  | .timeout => .timeout

theorem result_eq (h : __KayoHooks) (s : {name}Cfg) :
    layout.output (Reference.{name}_step_fn .empty (project s)) =
    fields.output (convert ({name}_step_fn h s)) := by
{result}

theorem equationProof (h : __KayoHooks) :
    EquationProof ({name}StepRel h) rules equations fields (convert ∘ {name}_step_fn h) where
  encode := fun _ => rfl
  spec := by
    intro s u
    apply exists_congr
    intro ev
    rw [show {name}Step h s ev u ↔ {name}_step_fn h s = .ok (u, ev) from
      ⟨{name}_step_complete, {name}_step_sound⟩, Function.comp_apply]
    cases {name}_step_fn h s <;> simp [convert]
  reduce := by
    intro M sound s
    rw [Function.comp_apply, ← result_eq, ← picker sound]
    {inputs}
  dispatch := by left

variable (h : __KayoHooks)

theorem verified : EqVerifiedSimulation model equations ({name}StepRel h) rules :=
  (equationProof h).verified eqSound

theorem forward : ForwardSim ({name}StepRel h) toKore projected := (verified h).forward
theorem backward : BackwardSim ({name}StepRel h) toKore projected := (verified h).backward

theorem arbitrary_length (n : Nat) (s : {name}Cfg) (p : Pat) :
    KoreSteps projected n (toKore s) p ↔ ∃ u, p = toKore u ∧ StepsN ({name}StepRel h) n s u :=
  (verified h).steps

theorem invariant_transfer {{P : {name}Cfg → Prop}} {{s : {name}Cfg}} {{p : Pat}}
    (pres : {name}Preserved h P) (init : P s) (run : KoreStar projected (toKore s) p) :
    ∃ u, p = toKore u ∧ P u := (verified h).invariant pres init run

end Bridge.{name}.EqCert
"
    )
}

fn busmem_certificate(core: &CoreProgram, m: &CoreMachine) -> Option<String> {
    let [cpu_tape, bus_tape, fuel] = m.tapes.as_slice() else {
        return None;
    };
    let [rule] = m.rules.as_slice() else {
        return None;
    };
    if !m.states.is_empty()
        || rule.has_input_parens
        || fuel.ty != TypeExpr::U64
        || (
            cpu_tape.name.as_str(),
            bus_tape.name.as_str(),
            fuel.name.as_str(),
        ) != ("cpu", "bus", "fuel")
    {
        return None;
    }
    let instance = |ty: &TypeExpr| {
        let TypeExpr::Named(t, _) = ty else {
            return None;
        };
        let n = t.strip_suffix("__Inst")?;
        core.machines.iter().find(|c| c.name == n)
    };
    let child = instance(&cpu_tape.ty)?;
    let handler = instance(&bus_tape.ty)?;
    if !child.states.is_empty()
        || !handler.states.is_empty()
        || !child
            .tapes
            .iter()
            .map(|t| (t.name.as_str(), &t.ty))
            .eq([("pc", &TypeExpr::U16), ("a", &TypeExpr::U8)])
        || handler.tapes.len() != 1
        || handler.tapes[0].ty != TypeExpr::List(Box::new(TypeExpr::U8))
    {
        return None;
    }
    let (name, cpu, bus) = (&m.name, &child.name, &handler.name);
    let cycle = lean_ident(&rule.name);
    let (specialization, method) = rule.where_clauses.iter().find_map(|clause| {
        let WhereClause::Let(_, Expr::Call { callee, .. }) = clause else {
            return None;
        };
        let method = child
            .rules
            .iter()
            .find(|r| {
                *callee
                    == crate::lang::compose::specialization_name(
                        cpu,
                        &r.name,
                        &[("BusMem".into(), bus.into())],
                    )
            })?
            .name
            .as_str();
        Some((callee, method))
    })?;
    let idx = child.rules.iter().position(|r| r.name == method)?;
    let components = busmem_components(name, cpu, bus, method, idx);
    let swap = busmem_swap(name, cpu, bus);
    Some(format!(
        r"{components}
def splitCfg (s : {name}Cfg) : Cpu × {bus}__Inst := ((s.tapes.cpu, s.tapes.fuel), s.tapes.bus)
def pack (s : Cpu × {bus}__Inst) : {name}Cfg := ⟨⟨s.1.1, s.2, s.1.2⟩, ()⟩

theorem cycle_iff (h : __KayoHooks) (s u : {name}Cfg) :
    {name}StepRel h s u ↔ HandledStep child bus (splitCfg s) (splitCfg u) := by
  rw [show {name}StepRel h s u ↔ ∃ e, {name}_step_fn h s = .ok (u, e) from
    exists_congr fun _ => ⟨{name}_step_complete, {name}_step_sound⟩]
  rcases s with ⟨⟨c,b,f⟩,⟨⟩⟩
  rcases u with ⟨⟨d,a,n⟩,⟨⟩⟩
  have handle : __kayo_fn_{specialization} c b =
      (resume c (read b c.pc), b) := by
    simp [resume, __kayo_fn_{cpu}__call_{method}, __kayo_hook_busmem_read, Bind.bind,
      Pure.pure, KayoRes.bind, KayoLift.kLift]
    rfl
  simp only [{name}_step_fn, {name}_rule_{cycle}_0, Bind.bind, Pure.pure, KayoLift.kLift,
    handle, kayoDispatch, HandledStep, child, bus, splitCfg, KayoInt.kSub, UInt64.lt_iff_toNat_lt]
  by_cases pos : 0 < f.toNat
  · simp [pos, Nat.ne_of_gt pos]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨_, _, ⟨rfl, rfl, rfl⟩, rfl⟩
    · rintro ⟨q, r, ⟨rfl, rfl, rfl⟩, hit⟩
      change (b, read b _) = (a, r) at hit
      cases hit
      exact ⟨rfl, rfl, rfl⟩
  · simp [pos]

{swap}"
    ))
}

fn busmem_components(name: &str, cpu: &str, bus: &str, method: &str, idx: usize) -> String {
    format!(
        r#"import Bridge.{name}
import KayoBridge.EffectSim
open KayoSpec KayoBridge
namespace Bridge.{name}.EffectCert
set_option autoImplicit false

instance : Faithful {cpu}__Inst where
  injective := by
    rintro ⟨p,a⟩ ⟨q,b⟩ h
    change valStruct _ (fieldCons _ (toKore a) (fieldCons _ (toKore p) fieldNil)) =
      valStruct _ (fieldCons _ (toKore b) (fieldCons _ (toKore q) fieldNil)) at h
    simp [valStruct, ctor_inj, GeneralSimExamples.field_inj] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

instance : Faithful {bus}__Inst where
  injective := by
    rintro ⟨xs⟩ ⟨ys⟩ h
    change valStruct _ (fieldCons _ (toKore xs) fieldNil) =
      valStruct _ (fieldCons _ (toKore ys) fieldNil) at h
    simp [valStruct, ctor_inj, GeneralSimExamples.field_inj] at h
    exact congrArg _ h

def BusMem : EffectSpec where
  Req := UInt16
  Resp := UInt8
  View := UInt16 → UInt8
  EffectLaw := fun read q r next => read q = r ∧ next = read

abbrev Cpu := {cpu}__Inst × UInt64
def resume (c : {cpu}__Inst) (byte : UInt8) : {cpu}__Inst :=
  match __kayo_fn_{cpu}__call_{method} {{ busmem_read := [(c.pc, byte)] }} c with
  | .ok d => d
  | .refused _ => c

theorem resume_ok (c : {cpu}__Inst) (byte : UInt8) :
    __kayo_fn_{cpu}__call_{method} {{ busmem_read := [(c.pc, byte)] }} c = .ok (resume c byte) := by
  simp [resume, __kayo_fn_{cpu}__call_{method}, __kayo_hook_busmem_read, Bind.bind,
    Pure.pure, KayoRes.bind, KayoLift.kLift]

def child : EffStep BusMem Cpu := fun s q r u =>
  s.2 > 0 ∧ q = s.1.pc ∧ u = (resume s.1 r, .ofNat (s.2.toNat - 1))

def read (b : {bus}__Inst) (q : UInt16) := (__kayo_fn_{bus}__call_read b q).2

def bus : EffectHandler BusMem {bus}__Inst where
  observe := read
  step := fun b q r u => __kayo_fn_{bus}__call_read b q = (u, r)
  lawful := by
    intro b q r u hit
    change (b, read b q) = (u, r) at hit
    cases hit
    exact ⟨rfl, rfl⟩

def cpuSim : ComponentSim child :=
  component "{cpu}" child (fun q r s u =>
    s.2 > 0 ∧ q = s.1.pc ∧
    {cpu}_rule_{method}_{idx} {{ busmem_read := [(q, r)] }} s.1.toCfg = .ok (u.1.toCfg, none) ∧
    u.2 = .ofNat (s.2.toNat - 1)) (by
      rintro ⟨c, f⟩ q r ⟨d, n⟩
      refine and_congr_right fun _ => and_congr_right fun eq => ?_
      subst q
      change UInt8 at r
      simp [{cpu}_rule_{method}_{idx}, resume, __kayo_fn_{cpu}__call_{method}, Bind.bind, Pure.pure, KayoRes.bind, KayoLift.kLift,
        __kayo_hook_busmem_read, {cpu}__Inst.toCfg, Prod.mk.injEq]
      cases d
      simp [eq_comm])

def internal : HandledMachine child bus :=
  ⟨cpuSim, component "{bus}" bus.step (fun q r b u => (b, read b q) = (u, r))
    (fun _ _ _ _ => Iff.rfl)⟩
"#
    )
}

fn busmem_swap(name: &str, cpu: &str, bus: &str) -> String {
    format!(
        r#"def wasm (w : BusMemHooks) : EffectHandler BusMem Nat :=
  .host (fun _ => w.read) (fun n q => (w.read q, n + 1)) (fun _ _ => ⟨rfl, rfl⟩)

def external (w : BusMemHooks) : HandledMachine child (wasm w) :=
  ⟨cpuSim, component "WasmBusMem" (wasm w).step
    (fun q r n v => (w.read q, n + 1) = (r, v)) (fun _ _ _ _ => Iff.rfl)⟩

def paired (w : BusMemHooks) (b : {bus}__Inst) (_ : Nat) := read b = w.read

theorem equivalent (w : BusMemHooks) : HandlerEquiv bus (wasm w) (paired w) where
  same := fun _ _ h => h
  forth := by
    intro b n q r u eq hit
    change (b, read b q) = (u, r) at hit
    cases hit
    exact ⟨n + 1, Prod.ext (congrFun eq.symm q) rfl, eq⟩
  back := by
    intro b n q r v eq hit
    change (w.read q, n + 1) = (r, v) at hit
    cases hit
    exact ⟨b, Prod.ext rfl (congrFun eq q), eq⟩

theorem effect_swap_equiv (w : BusMemHooks) (c : Cpu) (b : {bus}__Inst) (n : Nat)
    (same : ∀ q, read b q = w.read q) : SwapEquiv internal (external w) (paired w) c b n :=
  KayoBridge.effect_swap_equiv internal (external w) (equivalent w)
    (internal.injective (component_injective "{cpu}") (component_injective "{bus}"))
    ((external w).injective (component_injective "{cpu}") (component_injective "WasmBusMem"))
    c (funext same)

theorem handled_forward_sim (h : __KayoHooks) :
    ForwardSim ({name}StepRel h) (internal.encode ∘ splitCfg) internal.rules :=
  fun {{_ _}} e => KayoBridge.handled_forward_sim internal ((cycle_iff h _ _).mp e)

theorem handled_backward_sim (h : __KayoHooks) :
    BackwardSim ({name}StepRel h) (internal.encode ∘ splitCfg) internal.rules := by
  intro s p e
  obtain ⟨u, eq, hit⟩ := KayoBridge.handled_backward_sim internal (a := splitCfg s) e
  exact ⟨pack u, eq, (cycle_iff h _ _).mpr hit⟩
end Bridge.{name}.EffectCert
"#
    )
}

enum Evidence {
    Trace,
    Equations(EquationAdapter),
    Effect(String),
}

impl Evidence {
    fn select(core: &CoreProgram, m: &CoreMachine) -> Self {
        if let Some(proof) = busmem_certificate(core, m) {
            Self::Effect(proof)
        } else if let Some(adapter) = equation_adapter(m) {
            Self::Equations(adapter)
        } else {
            Self::Trace
        }
    }

    fn theorems(&self, name: &str) -> String {
        let names: &[&str] = match self {
            Self::Trace => &[],
            Self::Equations(_) => &[
                "EqCert.eqSound",
                "EqCert.equationProof",
                "EqCert.verified",
                "EqCert.forward",
                "EqCert.backward",
                "EqCert.arbitrary_length",
                "EqCert.invariant_transfer",
            ],
            Self::Effect(_) => &[
                "EffectCert.resume_ok",
                "EffectCert.cycle_iff",
                "EffectCert.handled_forward_sim",
                "EffectCert.handled_backward_sim",
                "EffectCert.effect_swap_equiv",
            ],
        };
        let mut out = String::new();
        for n in names {
            let _ = write!(out, ",\n      `Bridge.{name}.{n}");
        }
        out
    }

    fn module(&self, name: &str) -> String {
        match self {
            Self::Trace => format!("Bridge.{name}"),
            Self::Equations(_) => format!("Bridge.{name}EqCert"),
            Self::Effect(_) => format!("Bridge.{name}EffectCert"),
        }
    }
}

fn emission_check(name: &str, evidence: &Evidence) -> String {
    let extra = match evidence {
        Evidence::Trace => {
            r#"  IO.println "Concrete trace only. No general proof adapter for this machine.""#
        }
        Evidence::Equations(_) => {
            r#"  unless slice.rules == [EqCert.rewrite] do
    throw <| IO.userError "EqSim rewrite mismatch"
  for decl in EqCert.profiles do
    unless slice.declarations.contains decl do
      throw <| IO.userError s!"EqSim profile mismatch for {decl.name}"
  let mut count := 0
  for group in EqCert.equations do
    for clause in group.clauses do
      let args := clause.args.map fun
        | .var _ t | .dv t _ => KSort.app t []
        | .app _ _ => KayoBridge.sortVal
      let profile : SymbolDecl := ⟨group.name, [], args, group.sort, false, KayoBridge.KoreRuleSet.fnAttrs⟩
      unless slice.declarations.contains profile do
        throw <| IO.userError s!"EqSim function profile mismatch for {group.name}"
      unless slice.axioms.contains (clause.formula group) do
        throw <| IO.userError s!"EqSim equation mismatch for {group.name}"
      count := count + 1
  IO.println s!"EqSim checked {count} defining equations, {EqCert.profiles.length} profiles and rewrite""#
        }
        Evidence::Effect(_) => {
            r#"  IO.println "EffectSim checked handled_forward_sim, handled_backward_sim and effect_swap_equiv""#
        }
    };
    let module = evidence.module(name);
    format!(
        r#"import {module}
import KoreLean.Parser

open KoreLean
namespace Bridge.{name}

private def signature (file : String) : IO Signature := do
  let .ok d := Parser.definition (← IO.FS.readFile file)
    | throw <| IO.userError s!"KORE parse failed for {{file}}"
  return Signature.ofModule d "KAYO-MACHINE"

def checkEmission : IO Unit := do
  let slice ← signature "equations.kore"
  let heads := Std.HashSet.ofList (slice.declarations.map (·.name))
  for file in ["definition.kore", "trace.kore"] do
    let sig ← signature file
    unless sig.rules == slice.rules do
      throw <| IO.userError s!"rewrite mismatch in {{file}}"
    unless sig.declarations.filter (fun d => heads.contains d.name) == slice.declarations do
      throw <| IO.userError s!"symbol profile mismatch in {{file}}"
    let relevant := fun f : Formula =>
      (EquationOrder.lhs? f.body).any fun lhs => heads.contains lhs.head.name
    unless sig.axioms.filter relevant == slice.axioms.filter relevant do
      throw <| IO.userError s!"defining equation mismatch in {{file}}"
{extra}
  IO.println s!"KAYO-MACHINE matched {{slice.axioms.length}} formulas and {{heads.size}} symbol profiles"

#eval checkEmission
end Bridge.{name}
"#
    )
}

fn certificates(name: &str, rows: &[String]) -> String {
    let n = rows.len() - 1;
    let mut out = format!(
        r"import KayoBridge.Certificates
import Bridge.{name}Emission

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
open KayoBridge KoreLean KoreLean.Bridge KoreLean.Exec
namespace Bridge.{name}

def key (i : Node) (p : Pat) (_ : toKore (row i) = p) : Pat := chart.encode i
"
    );
    for (i, p) in rows.iter().enumerate() {
        let _ = writeln!(
            out,
            "def symbolic{i} : Pat := {p}\ndef key{i} : Pat := key {i} symbolic{i} rfl"
        );
    }
    out.push_str("\ndef graph : Certificate :=\n  [");
    for i in 0..n {
        let _ = write!(out, "⟨key{i}, ⟨[], [key{}]⟩⟩,\n   ", i + 1);
    }
    let evidence = if n == 0 {
        "theorem stationary : request.signature.rules = [] := chart.checked.rewrites"
    } else {
        "theorem supported : Exec.Ground.supports request Chart.ty = true :=\n  Certificates.chart_supports chart (by decide +kernel)"
    };
    let (p4, p2) = if n == 0 {
        ("P4.refl _ request", "P2.no_rules stationary")
    } else {
        (
            "Certificates.replay_p4 supported replay (by decide +kernel)",
            "Certificates.replay_p2 supported replay",
        )
    };
    let _ = writeln!(
        out,
        r"⟨key{n}, ⟨[key{n}], []⟩⟩]

{evidence}

theorem replay : check (Exec.Ground.step request) request.start graph = true := by
  unfold Exec.Ground.step Exec.Ground.pool
  rw [chart.checked.rewrites]
  decide +kernel

theorem reach : P4 KayoBridge.Model.standard request (chart.encode {n}) :=
  {p4}

theorem finals : P2 KayoBridge.Model.standard request [chart.encode {n}] :=
  {p2}

theorem output_exact {{w : Frame}} {{ρ : Valuation w.M}} {{z : w.M.Val}} {{i : Node}}
    (hw : w.Realizes KayoBridge.Model.standard request) (sorted : ρ.Sorted w.sig KSort.var)
    (rep : chart.view.Represents w ρ i z)
    (done : w.Fin Chart.ty (w.M.denotes ρ request.start) z) :
    toKore (row i) = symbolic{n} := by
  obtain ⟨p, hp, hz⟩ := (finals w hw Chart.ty chart.checked.typed ρ sorted z).mpr done
  rw [List.mem_singleton] at hp
  subst p
  have eq : i = {n} := chart.checked.decode hw rep hz
  subst i
  rfl

end Bridge.{name}"
    );
    out
}

fn audit(name: &str, evidence: &Evidence) -> String {
    let core_module = evidence.module(name);
    let extra = evidence.theorems(name);
    format!(
        r#"import KayoPrelude.Audit
import Lean.Util.Path
import Bridge.{name}Emission

open Lean KayoPrelude.Audit

def checkProofs : CoreM Unit := do
  let env ← getEnv
  let mut names := #[]
  let mut count := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless (`Bridge).isPrefixOf m || (`Spec).isPrefixOf m do continue
    names := names ++ data.constNames
    count := count + (← exportedTheorems data.constNames).size
  for thm in [`Bridge.{name}.p3, `Bridge.{name}.hasStart, `Bridge.{name}.coverage,
      `Bridge.{name}.simulation, `Bridge.{name}.client, `Bridge.{name}.safety_transfer,
      `Bridge.{name}.duration_exact, `Bridge.{name}.run_checked, `Bridge.{name}.steps,
      `Bridge.{name}.stopped, `Bridge.{name}.replay, `Bridge.{name}.reach,
      `Bridge.{name}.finals, `Bridge.{name}.output_exact{extra}] do
    unless names.contains thm && (env.find? thm).any (·.isTheorem) do
      throwError "missing theorem {{thm}}"
  let used ← checkAxioms names
  IO.println s!"{{names.size}} declarations, {{count}} exported theorems, axioms {{used}}"
  IO.println "P3 hasStart passed, P4 reachability and P2 final-output replay passed"

def main : IO Unit := do
  Bridge.{name}.checkEmission
  initSearchPath (← findSysroot)
  for file in ← System.FilePath.walkDir "." (fun d => pure (d.fileName != some ".lake")) do
    if file.extension != some "lean" then continue
    if let some word := forbiddenToken? (← IO.FS.readFile file) then
      throw <| IO.userError s!"{{file}} contains forbidden token {{word}}"
  let logic ← importModules #[{{ module := `KoreLean.Logic }}] {{}}
  let core ← importModules #[{{ module := `{core_module} }}] {{}}
  let allowed := logic.header.moduleNames.filter ((`KoreLean).isPrefixOf ·)
  if allowed.size > 72 then throw <| IO.userError "KORE logic closure exceeds 72 modules"
  for m in core.header.moduleNames do
    if (`KoreLean).isPrefixOf m then
      for part in m.toString.splitOn "." do
        if ["Exec", "Interpreter", "Parser", "Normalize", "Normalizer"].contains part then
          throw <| IO.userError s!"forbidden dependency {{m}}"
    if (`KayoBridge.Certificates).isPrefixOf m || (`Bridge.{name}Certificates).isPrefixOf m ||
        ((`KoreLean).isPrefixOf m && !allowed.contains m) then
      throw <| IO.userError s!"forbidden dependency {{m}}"
  IO.println s!"Logic-only isolation passed ({{allowed.size}} KORE modules), 0 forbidden tokens"
  let env ← importModules #[{{ module := `Bridge.{name}Certificates }}] {{}}
  checkProofs.toIO' {{ fileName := "<audit>", fileMap := default }} {{ env }}
"#
    )
}

fn lakefile(name: &str, evidence: &Evidence, prelude: &Path, bridge: &Path) -> String {
    let core_roots = match evidence {
        Evidence::Trace => format!("`Bridge.{name}"),
        _ => format!("`Bridge.{name}, `{}", evidence.module(name)),
    };
    format!(
        r#"import Lake
open Lake DSL
package «kayo-spec-bridge»
require «kayo-prelude» from {}
require «kayo-bridge» from {}
require «kayo-spec» from "Spec"

@[default_target] lean_lib SpecBridge where
  roots := #[{core_roots}]

input_file definitionKore where
  path := "definition.kore"
input_file traceKore where
  path := "trace.kore"
input_file equationsKore where
  path := "equations.kore"

@[default_target] lean_lib SpecCertificates where
  needs := #[definitionKore, traceKore, equationsKore]
  roots := #[`Bridge.{name}Emission, `Bridge.{name}Certificates]
"#,
        lean_str_lit(&prelude.to_string_lossy()),
        lean_str_lit(&bridge.to_string_lossy())
    )
}

/// Generate a certification package for the first matching test, or supply a closed
/// `Expr::MachineRun` with concrete initial tapes and optional handler arms.
///
/// # Errors
/// Fails for missing runs, unsupported data, unsuccessful execution or a KORE mismatch.
pub fn certify(
    core: &CoreProgram,
    name: &str,
    run: Option<&Expr>,
) -> Result<Certification, LangError> {
    let m = core
        .machines
        .iter()
        .find(|m| m.name == name)
        .ok_or_else(|| error(format!("unknown machine {name}")))?;
    let lean = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../lean")
        .canonicalize()
        .map_err(|e| error(e.to_string()))?;
    let prelude = lean.join("kayo-prelude");
    let bridge = lean.join("kayo-bridge");
    let mut files = LeanBackend::emit_modular(core, &prelude)?.files;
    for f in &mut files {
        f.path = format!("Spec/{}", f.path);
    }
    let (kore, def) = definition(core)?;
    let enc = Encoders::machine(core, m)?;
    let constructors = check_constructors(&def)?;
    let program = driver(core, name, run)?;
    let (driver_kore, driver_def) = definition(&program)?;
    check_constructors(&driver_def)?;
    let result = execute(&driver_def)?;
    let rows = symbolic_rows(&result, name)?;
    let root = format!(
        "KAYO{}X{}",
        esc(name),
        blake3::hash(result.to_kore_string().as_bytes()).to_hex()
    );
    let EvalOutcome::Finished(Val::List(trace)) = eval_program(&program) else {
        return Err(error("CoreEval did not produce a trace"));
    };
    if trace.len() != rows.len() || trace.is_empty() {
        return Err(error(format!(
            "expected matching traces, CoreEval {} rows, symbolic {} rows",
            trace.len(),
            rows.len()
        )));
    }
    let evidence = Evidence::select(core, m);
    let mut add = |path: &str, contents: String| {
        files.push(EmittedFile {
            path: path.into(),
            contents,
        });
    };
    add("lean-toolchain", format!("{TOOLCHAIN}\n"));
    add(
        "lakefile.lean",
        lakefile(name, &evidence, &prelude, &bridge),
    );
    add("definition.kore", kore);
    add("trace.kore", driver_kore);
    add(
        &format!("Bridge/{name}.lean"),
        proofs(&program, m, &trace, &enc.source, &root)?,
    );
    add(
        &format!("Bridge/{name}Certificates.lean"),
        certificates(name, &rows),
    );
    add("equations.kore", equation_slice(&def));
    add(
        &format!("Bridge/{name}Emission.lean"),
        emission_check(name, &evidence),
    );
    add("tools/AuditBridge.lean", audit(name, &evidence));
    match evidence {
        Evidence::Trace => (),
        Evidence::Equations(adapter) => add(
            &format!("Bridge/{name}EqCert.lean"),
            equation_certificate(name, &adapter),
        ),
        Evidence::Effect(proof) => add(&format!("Bridge/{name}EffectCert.lean"), proof),
    }
    Ok(Certification {
        steps: rows.len() - 1,
        constructors,
        files,
    })
}
