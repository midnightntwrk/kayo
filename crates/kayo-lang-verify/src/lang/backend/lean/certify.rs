//! Certify concrete traces against the emitted `definition.kore` / `trace.kore`
//! via executable replay. The full symbolic driver has a conditional P2 theorem.
//! A separate fixed-input lowering supports a closed stationary theorem.

use super::{
    CoreMachine, CoreProgram, LangError, LeanBackend, LeanEmitCtx, LeanMonad, TOOLCHAIN, TypeCtx,
    VariantDecl, VariantKind, expr::lean_str_lit, lean_ident, lean_type,
};
use crate::lang::{
    backend::{Backend, EmittedFile, symbolic::SymbolicBackend},
    compare::{KORE_LEAN_BUDGET, KORE_LEAN_READINGS, resolve_kore_lean_binary},
    core_eval::{EvalOutcome, Val, eval_program},
    core_ir::{Expr, LawBody, TestDecl, TypeExpr, WhereClause},
};
use crate::lang::val::{CtorStructVal, CtorVal, StepVal};
use kayo_telemetry::NullTelemetrySink;
use kayo_kore::{Definition, Pattern, Sentence, Sort, parse_definition, parse_pattern};
use kayo_process::ProcessSpec;
use kayo_symbolic::{
    ExecutionBudget, NativeSymbolicEngine, RunRequest, RuntimeConfig, StopReason, SymbolicEngine,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
    time::Duration,
};

mod effects;

static CERTIFY_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn error(e: impl Into<String>) -> LangError {
    LangError::Backend {
        backend: "certify",
        detail: e.into(),
    }
}

/// Emission only establishes executable agreement. Higher grades require Lean.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EvidenceGrade {
    /// Symbolic and KORE results agree. CoreEval supplied the same number of rows.
    ExecutableAgreement,
    /// The generated trace and encoding theorems compiled.
    CompiledTrace,
    /// Bridge isolation, emission and trace dependencies passed audit.
    AuditedTrace,
    /// A source-bound P2 theorem passed the kernel and dependency checks.
    ClosedKernelP2,
}

/// Scope of the generated certification evidence, independent of its grade.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CertificateEvidence {
    /// Executable replay of the generated symbolic driver.
    KoreLeanVerified,
    /// Verified trace plus conditional compositional effect-handler simulations.
    EffectComposition,
}

/// A complete Lake project, including the emitted `definition.kore`, `trace.kore`,
/// `start.kore` and Lean proof sources.
pub struct Certification {
    /// Grade attained before writing the Lake project.
    pub grade: EvidenceGrade,
    /// Whether the package includes a closed theorem candidate for stationary/trace.kore.
    pub stationary: bool,
    /// Scope of the generated certificate.
    pub evidence: CertificateEvidence,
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
        if !matches!(run, Expr::MachineRun { machine, .. } if machine == name) {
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
    core.with_tests(vec![test])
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

fn execute_symbolic(def: &Definition) -> Result<Pattern, LangError> {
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

fn execute_kore_lean(kore_lean: &Path, trace_kore: &str, start_kore: &str) -> Result<Pattern, LangError> {
    let tmp = std::env::temp_dir().join(format!(
        "kayo-certify-kore-lean-{}-{}",
        std::process::id(),
        CERTIFY_TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir_all(&tmp).map_err(|e| error(format!("temp dir: {e}")))?;
    let def_path = tmp.join("trace.kore");
    let start_path = tmp.join("start.kore");
    let res = (|| {
        fs::write(&def_path, trace_kore).map_err(|e| error(format!("write trace.kore: {e}")))?;
        fs::write(&start_path, start_kore).map_err(|e| error(format!("write start.kore: {e}")))?;
        let out = kayo_process::run(
            &ProcessSpec::new(kore_lean)
                .arg(&def_path)
                .arg("KAYO-SPEC")
                .arg(&start_path)
                .arg("--eval-mode=cbv")
                .arg("--verify")
                .arg("--json")
                .arg(format!("--budget={KORE_LEAN_BUDGET}"))
                .args(KORE_LEAN_READINGS)
                .timeout(Duration::from_secs(120)),
        )
        .map_err(|e| error(format!("kore-lean invocation failed: {e}")))?;
        if !out.success() {
            return Err(error(format!(
                "kore-lean --verify failed (exit {:?}): {}{}",
                out.status.code(),
                out.stdout_lossy(),
                out.stderr_lossy()
            )));
        }
        let json: serde_json::Value = serde_json::from_slice(&out.stdout)
            .map_err(|e| error(format!("kore-lean JSON parse failed: {e}")))?;
        let finals = json
            .get("finals")
            .and_then(serde_json::Value::as_array)
            .ok_or_else(|| error(format!("kore-lean did not return finals: {json}")))?;
        if finals.len() != 1 {
            return Err(error(format!(
                "expected 1 kore-lean final, got {}",
                finals.len()
            )));
        }
        let raw = finals[0]
            .as_str()
            .ok_or_else(|| error("kore-lean final entry is not a string"))?;
        parse_pattern(raw).map_err(|e| error(format!("kore-lean final parse failed: {e}")))
    })();
    let _ = fs::remove_dir_all(&tmp);
    res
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
        Val::Ctor(cv) if cv.args.is_empty() => {
            let v = &cv.variant;
            format!(".{v}")
        }
        Val::Ctor(cv) => {
            let CtorVal { variant: v, args, .. } = &**cv;
            format!("(.{v} {})", elements(args)?.join(" "))
        }
        Val::CtorStruct(csv) => {
            let CtorStructVal { enum_name: owner, variant: v, fields } = &**csv;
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
        Val::Struct(sv) => {
            let fields = &sv.fields;
            record(core, fields)?
        }
        Val::Step(step) => {
            let StepVal { tapes, state, event, .. } = &**step;
            format!(
                "⟨{}, {}, {}⟩",
                record(core, tapes)?,
                lit(state)?,
                lit(event)?
            )
        }
        _ => return Err(error("unsupported trace value")),
    })
}

fn record(core: &CoreProgram, fields: &BTreeMap<String, Val>) -> Result<String, LangError> {
    let fs = fields
        .iter()
        .map(|(k, v)| Ok(format!("{} := {}", lean_ident(k), literal(core, v)?)))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(format!("{{ {} }}", fs.join(", ")))
}

fn encoder(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::List(t) => format!("(valList ∘ encodeList {})", encoder(t)),
        TypeExpr::MachineStates(t, _) => encoder(t),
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
    faithful: String,
}

impl Encoders {
    fn faithful(&mut self, ty: &str) {
        let _ = writeln!(
            self.faithful,
            r"
set_option linter.unusedSimpArgs false in
instance : Faithful {ty} where
  injective := by
    intro x y
    cases x <;> cases y <;> unfold toKore <;>
      simp [encode{ty}, valCtor, valCtorS, valStruct, ctor_inj, cfg_inj, listCons,
        fieldCons, strDV_inj, valList_inj] <;> grind"
        );
    }

    fn variants(&mut self, ty: &str, owner: &str, vs: &[VariantDecl]) {
        self.faithful(ty);
        let _ = writeln!(
            self.source,
            "instance encode{ty} : ToKore {ty} where\n  toKore"
        );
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
            TypeExpr::List(a) | TypeExpr::Option(a) | TypeExpr::MachineStates(a, _) => {
                self.data(core, a)?;
            }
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
                    self.faithful(name);
                    let fields = record_chain(s.fields.iter().map(|f| (f.name.as_str(), &f.ty)));
                    let _ = writeln!(
                        self.source,
                        "instance encode{name} : ToKore {name} where\n  toKore x := valStruct {} {fields}\n",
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
        for rule in &m.rules {
            for (_, ty) in rule.input.iter().chain(&rule.extra_inputs) {
                enc.data(core, ty)?;
            }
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
            r"instance encode{name}Tapes : ToKore {name}Tapes where
  toKore x := {tapes}

instance encode{name}Cfg : ToKore {name}Cfg where
  toKore c := cfg {machine} (toKore c.tapes) (toKore c.state) hooksNil

instance : ToKore {name}StepRec where
  toKore r := valStep {machine} (toKore r.tapes) (toKore r.state) (encodeOption {event} r.event)
"
        );
        enc.faithful(&format!("{name}Tapes"));
        enc.faithful(&format!("{name}Cfg"));
        enc.source.push_str(&enc.faithful);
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
        ("LblVF32", &[&int], &val),
        ("LblVF64", &[&int], &val),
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
        let allowed_modules: &[&str] = if result == &cfg {
            &["KAYO-MACHINE"]
        } else {
            &["KAYO-SPEC", "KAYO-PRELUDE"]
        };
        let ok = def
            .modules
            .iter()
            .filter(|m| allowed_modules.contains(&m.name.as_str()))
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
    expected_pat: &str,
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
    let ev = m.emits.as_ref().map_or_else(|| "Unit".into(), |t| lean_type(core, t));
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
  KayoBridge.replayTrace_steps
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
    (show KayoBridge.replayTrace
      (fun r : {name}StepRec => ({name}Cfg.mk r.tapes r.state))
      (fun c ev => ({name}StepRec.mk c.tapes c.state ev))
      stepOut handleOut {n} (row 0) = trace from rfl)
    i.val (Nat.succ_lt_succ i.isLt)

theorem stopped : {name}_step_fn hooks (config {n}) = .propNone ∧
    handle (config {n}) = .ok none := ⟨rfl, rfl⟩

def expectedTracePat : Pat :=
  {expected_pat}

theorem trace_encodes : valList (encodeList toKore trace) = expectedTracePat := rfl
"
    );
    for law in &core.laws {
        if let LawBody::Steps { machine, .. } = &law.body
            && machine == name
        {
            let l = &law.name;
            let _ = writeln!(
                out,
                "theorem trace_{l} : __kayo_law_{l} hooks trace = .ok true := rfl"
            );
        }
    }
    let _ = writeln!(out, "\nend Bridge.{name}");
    Ok(out)
}

enum Evidence {
    KoreLeanVerified,
    Effect(String),
}

impl Evidence {
    fn select(core: &CoreProgram, m: &CoreMachine) -> Self {
        if let Some(proof) = effects::certificate(core, m) {
            Self::Effect(proof)
        } else {
            Self::KoreLeanVerified
        }
    }

    fn theorems(&self, name: &str) -> String {
        let names: &[&str] = match self {
            Self::KoreLeanVerified => &[],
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
            Self::KoreLeanVerified => format!("Bridge.{name}"),
            Self::Effect(_) => format!("Bridge.{name}EffectCert"),
        }
    }
}

/// Specialize one autonomous literal transition directly from Core IR.
/// This lowering takes no evaluation result as input.
fn stationary_driver(m: &CoreMachine, test: &TestDecl) -> Option<String> {
    let [tape] = m.tapes.as_slice() else {
        return None;
    };
    let [rule] = m.rules.as_slice() else {
        return None;
    };
    let [diff] = rule.diffs.as_slice() else {
        return None;
    };
    let Expr::MachineRun {
        fields,
        handle_arms,
        hook_binds,
        ..
    } = &test.body
    else {
        return None;
    };
    let [(field, Expr::Int(initial, _))] = fields.as_slice() else {
        return None;
    };
    let crate::lang::core_ir::Pat::Int(from) = &diff.pat else {
        return None;
    };
    let Some(Expr::Int(to, _)) = &diff.after else {
        return None;
    };
    let name = &m.name;
    if !matches!(tape.ty, TypeExpr::U64)
        || field != &tape.name
        || diff.tape != tape.name
        || !m.states.is_empty()
        || m.emits.is_some()
        || !rule.is_autonomous()
        || !rule.where_clauses.is_empty()
        || !handle_arms.is_empty()
        || !hook_binds.is_empty()
        || !test.hook_binds.is_empty()
        || from == to
        || !name.is_ascii()
        || !field.is_ascii()
    {
        return None;
    }
    let row = |value: i128| {
        format!(
            r#"LblVStep{{}}(\dv{{SortString{{}}}}("{name}"),LblFCons{{}}(\dv{{SortString{{}}}}("{field}"),LblVInt{{}}(\dv{{SortInt{{}}}}("3"),\dv{{SortInt{{}}}}("{value}")),LblFNil{{}}()),LblVUnit{{}}(),LblVNone{{}}())"#
        )
    };
    let first = row(*initial);
    let suffix = if initial == from {
        format!("LblLCons{{}}({},LblLNil{{}}())", row(*to))
    } else {
        "LblLNil{}()".to_owned()
    };
    Some(format!(
        r#"[] module KAYO-SPEC
sort SortVal{{}} []
sort SortString{{}} []
sort SortInt{{}} []
symbol LblVList{{}}(SortVal{{}}) : SortVal{{}} []
symbol LblLCons{{}}(SortVal{{}},SortVal{{}}) : SortVal{{}} []
symbol LblLNil{{}}() : SortVal{{}} []
symbol LblVStep{{}}(SortString{{}},SortVal{{}},SortVal{{}},SortVal{{}}) : SortVal{{}} []
symbol LblVUnit{{}}() : SortVal{{}} []
symbol LblVNone{{}}() : SortVal{{}} []
symbol LblFCons{{}}(SortString{{}},SortVal{{}},SortVal{{}}) : SortVal{{}} []
symbol LblFNil{{}}() : SortVal{{}} []
symbol LblVInt{{}}(SortInt{{}},SortInt{{}}) : SortVal{{}} []
alias LblInitial{{}}() : SortVal{{}} where LblInitial{{}}() := {first} []
alias LblTestMain{{}}() : SortVal{{}} where LblTestMain{{}}() := LblVList{{}}(LblLCons{{}}(LblInitial{{}}(),{suffix})) []
endmodule []
"#
    ))
}

#[expect(
    clippy::too_many_lines,
    reason = "Lean source acceptance and stationary proof template"
)]
fn stationary_certificate(source: &str, result: &Pattern) -> Result<String, LangError> {
    let [list] = app(result, "LblVList")? else {
        return Err(error("expected trace list"));
    };
    let [head, tail] = app(list, "LblLCons")? else {
        return Err(error("empty trace"));
    };
    let first = ground(head)?;
    let suffix = ground(tail)?;
    let spelling = lean_str_lit(source);
    Ok(format!(
        r#"
open KoreLean.Parser KoreLean.Proofs.SourceProof
namespace Stationary
set_option maxRecDepth 32768

def v := KSort.app "SortVal" []
def i := KSort.app "SortInt" []
def s := KSort.app "SortString" []
def entry := ctor "LblTestMain" []
def firstRow : Pat := {first}
def suffixRows : Pat := {suffix}
def mainRhs := valList (listCons (ctor "LblInitial" []) suffixRows)
def ss : List Sentence := [
  .sortDecl ⟨"SortVal", [], false, []⟩,
  .sortDecl ⟨"SortString", [], false, []⟩,
  .sortDecl ⟨"SortInt", [], false, []⟩,
  .symbol ⟨"LblVList", [], [v], v, false, []⟩,
  .symbol ⟨"LblLCons", [], [v, v], v, false, []⟩,
  .symbol ⟨"LblLNil", [], [], v, false, []⟩,
  .symbol ⟨"LblVStep", [], [s, v, v, v], v, false, []⟩,
  .symbol ⟨"LblVUnit", [], [], v, false, []⟩,
  .symbol ⟨"LblVNone", [], [], v, false, []⟩,
  .symbol ⟨"LblFCons", [], [s, v, v], v, false, []⟩,
  .symbol ⟨"LblFNil", [], [], v, false, []⟩,
  .symbol ⟨"LblVInt", [], [i, i], v, false, []⟩,
  .aliasDecl ⟨"LblInitial", [], [], v, false, []⟩ (ctor "LblInitial" []) firstRow,
  .aliasDecl ⟨"LblTestMain", [], [], v, false, []⟩ entry mainRhs]
def req : Request := ⟨⟨[], [⟨"KAYO-SPEC",ss,[]⟩]⟩,"KAYO-SPEC",entry,strictReadings,[],.auto⟩
def body := include_str "../stationary/trace.kore"
def initial := include_str "../start.kore"
theorem readEntry : Surface.startViews initial = .ok ⟨entry, .ok entry⟩ := by
  kore_views initial using "LblTestMain{{}}()\n"
theorem readBody : Surface.definitionViews body = .ok ⟨req.definition, .ok req.definition⟩ := by
  kore_views body using {spelling}

theorem scopeEq : Signature.ofModule req.definition req.root = Signature.ofSentences ss := by
  simp [req, Signature.ofModule, Definition.scope, KModule.imports, ss]
theorem sigEq : req.signature = {{ Signature.ofSentences ss with writtenStart := some entry, writtenCensus := [], predicateRequires := none }} := by
  rw [Request.signature, scopeEq]
  rfl

theorem valid : P1.Answerable req := by
  apply (P1.refusal_none _).mp
  rw [P1.refusal, P1.definitionChecks, P1.requestChecks, sigEq]
  have unique : P1.uniqueNames req.definition = true := by
    apply (P1.uniqueNames_iff _).mpr
    exact ⟨by decide, by decide, by simp [req, ss, Sentence.params]⟩
  rw [unique]
  have sc := scopeEq
  unfold req at sc
  simp only [req, List.map_cons, List.map_nil, List.all_cons, List.all_nil, sc,
    Signature.axioms, Signature.sentences_ofSentences]
  simp only [ss, v, s, i, entry, mainRhs, valList, listCons, suffixRows, firstRow, ctor, List.all_cons, List.all_nil,
    P1.declSorts, Sentence.params, P1.patterns, P1.namesOK, P1.patternOK, Pat.every,
    Pat.fold, Pat.foldList, P1.nodeOK, Pat.localSorts, Signature.sortOK, KSort.fold,
    KSort.foldList, Std.HashMap.contains_eq_isSome_getElem?, P1.argumentsOK, List.zip, List.zipWith,
    P1.aliasOK, P1.aliasOKWith, Signature.result?, Signature.profile?,
    Signature.lookup_symbol, Signature.lookup_sort]
  rw [P1.firstFailure_none]
  simp only [P1.Passes, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true]
  repeat' first | rfl | constructor
theorem readOK : RuleAliases.read body "KAYO-SPEC" initial strictReadings =
    .ok (.accepted req req) := by
  have accept := accepted readBody readEntry valid (by rfl) (by rfl) (by rfl)
  rw [RuleAliases.read, show surfaceRequest body "KAYO-SPEC" initial strictReadings = _ from accept]
  have clear : P1.survivors (P1.aliasDependencies ss) (P1.aliasDependencies ss).length = [] := by
    change P1.survivors (P1.aliasDependencies ss) 2 = _
    simp only [P1.survivors, survivorLookup]
    rfl
  have acyclic : Alias.acyclic ss = true := by simp only [Alias.acyclic, clear]; rfl
  have survive : RuleAliases.surviving req = true := by
    simp only [RuleAliases.surviving, sigEq, Signature.sentences_ofSentences, acyclic]
    rfl
  have elabOK : RuleAliases.elaborate (RuleAliases.theoryInput body req) = .ok req := by
    have active : RuleAliases.theoryInput body req = req := by
      simp only [RuleAliases.theoryInput, Alias.active, req, clear]
      rfl
    rw [active]
    have prot : Alias.protectedRules req = true := by
      simp only [Alias.protectedRules, req, List.flatMap_cons, List.flatMap_nil, List.append_nil, acyclic]
      rfl
    rw [RuleAliases.elaborate, ite_eq_left prot, RuleAliases.elaborateModule,
      show Alias.eliminate? req = some req from rfl]
    simp only [show Alias.contained req = true from rfl, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, show Alias.expandRules? req = some req from rfl, survive, (P1.refusal_none req).mpr valid]
  simp only [elabOK]
  rfl

end Stationary

open Stationary

theorem p2_closed (priority : Choice → Formula → Option Nat) :
    ∃ x y, SourceRequest body "KAYO-SPEC" initial strictReadings x ∧ P1.Answerable y ∧
      (RuleAliases.written body x).meaning = some y ∧
      Writable {{ y with evalMode := .cbv }} [valList (encodeList toKore trace)] ∧
      P2 (Structural.deployed priority) {{ y with evalMode := .cbv }} [valList (encodeList toKore trace)] := by
  rw [trace_encodes]
  refine ⟨req, req, sourceStationary (s := v) priority readOK ?_ ?_ ?_ ?_⟩
  · change req.signature.result? (.app ⟨"LblTestMain", []⟩ []) = _
    rw [Signature.result?, Signature.profile?, sigEq, Signature.lookup_symbol]
    rfl
  · rw [Signature.rules, Signature.axioms, sigEq, Signature.sentences_ofSentences]
    rfl
  · apply (writable_iff _ _).mp
    change writable req [expectedTracePat] = true
    simp only [writable, List.all_cons, expectedTracePat, ctor, P1.patternOK, Pat.every,
      Pat.fold, Pat.foldList, P1.nodeOK, Pat.localSorts, Signature.sortOK, P1.argumentsOK, List.zip, List.zipWith, Signature.result?, Signature.profile?,
      sigEq, Signature.lookup_symbol, Signature.lookup_sort]
    rfl
  · have decls : ({{ req with evalMode := .cbv }} : Request).signature.sentences = ss := by
      change req.signature.sentences = _
      rw [sigEq, Signature.sentences_ofSentences]
    have first := aliasEq (std := Structural.deployed priority)
      (x := {{ req with evalMode := .cbv }}) (name := "LblInitial") (s := v) (rhs := firstRow)
      (by rw [decls]; simp [ss])
    exact (aliasEq (name := "LblTestMain") (s := v) (rhs := mainRhs)
      (by rw [decls]; simp [ss, entry])).trans
        ((first.arg ⟨"LblLCons", []⟩ [] [suffixRows]).unary ⟨"LblVList", []⟩)

"#
    ))
}

fn certificates(name: &str, evidence: &Evidence, stationary: &str) -> String {
    let source_import = if stationary.is_empty() {
        ""
    } else {
        "import KoreLean.Proofs.SourceProof\n"
    };
    let module = evidence.module(name);
    format!(
        r"import KayoBridge.Certificates
{source_import}import {module}

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
open KayoBridge KayoBridge.Certificates KoreLean KoreLean.Bridge KoreLean.Rulings
namespace Bridge.{name}

/-- Conditional P2. Executable agreement alone does not discharge the
    evaluation hypothesis for the full symbolic driver. -/
theorem p2_from_kore_lean (priority : Choice → Formula → Option Nat) (rules : Judgments)
    {{koreText startText : String}} {{limit : Option Nat}}
    (ok : CLI.evaluate koreText {root} startText strictReadings limit true .cbv =
      .answer (.finals [expectedTracePat]) true) :
    ∃ x y, Parser.SourceRequest koreText {root} startText strictReadings x ∧
      P1.Answerable y ∧
      (Parser.RuleAliases.written koreText x).meaning = some y ∧
      Writable {{ y with evalMode := .cbv }} [valList (encodeList toKore trace)] ∧
      P2 (catalogueFor Backend.runtime (Structural.deployed priority) rules).standard
        {{ y with evalMode := .cbv }} [valList (encodeList toKore trace)] := by
  simpa only [trace_encodes] using verified_finals_p2 priority rules ok

/-- Budget-independent uniqueness of verified `kore-lean` finals for this machine run. -/
theorem finals_unique {{koreText startText : String}} {{n m : Nat}} {{other : Pat}}
    (h₁ : CLI.evaluate koreText {root} startText strictReadings (some n) true .cbv =
      .answer (.finals [expectedTracePat]) true)
    (h₂ : CLI.evaluate koreText {root} startText strictReadings (some m) true .cbv =
      .answer (.finals [other]) true) :
    other = valList (encodeList toKore trace) := by
  rw [trace_encodes]
  exact (verified_finals_unique h₁ h₂).symm

{stationary}end Bridge.{name}
",
        root = lean_str_lit("KAYO-SPEC")
    )
}

#[expect(
    clippy::too_many_lines,
    reason = "emits the self-contained AuditBridge.lean script in one template"
)]
fn audit(name: &str, evidence: &Evidence, kore_lean: &Path, stationary: bool) -> String {
    let closed = if stationary {
        format!(", `Bridge.{name}.p2_closed")
    } else {
        String::new()
    };
    let grade = if stationary {
        "ClosedKernelP2 for stationary/trace.kore and start.kore"
    } else {
        "P2 for trace.kore remains conditional on CLI.evaluate"
    };
    let core_module = evidence.module(name);
    let (audit_module, check_source) = if stationary {
        (
            format!("Bridge.{name}Certificates"),
            format!(
                r#"open KayoBridge KayoBridge.Certificates KoreLean.Rulings Bridge.{name} in
example (priority : Choice → Formula → Option Nat) :
    ∃ x y, Parser.SourceRequest Stationary.body "KAYO-SPEC" Stationary.initial strictReadings x ∧
      P1.Answerable y ∧ (Parser.RuleAliases.written Stationary.body x).meaning = some y ∧
      Writable {{ y with evalMode := .cbv }} [valList (encodeList toKore trace)] ∧
      P2 (Structural.deployed priority) {{ y with evalMode := .cbv }} [valList (encodeList toKore trace)] :=
  p2_closed priority

private def checkSource : IO Unit := do
  unless (← IO.FS.readFile "stationary/trace.kore") == Bridge.{name}.Stationary.body &&
      (← IO.FS.readFile "start.kore") == Bridge.{name}.Stationary.initial do
    throw <| IO.userError "stationary certificate source mismatch"
"#
            ),
        )
    } else {
        (
            core_module.clone(),
            "private def checkSource : IO Unit := pure ()".to_owned(),
        )
    };
    let extra = evidence.theorems(name);
    let kore_lean_lit = lean_str_lit(&kore_lean.to_string_lossy());
    let readings_args = KORE_LEAN_READINGS
        .iter()
        .map(|r| lean_str_lit(r))
        .collect::<Vec<_>>()
        .join(", ");
    let emission_banner = match evidence {
        Evidence::KoreLeanVerified => {
            r#"  IO.println "Verified trace.kore against definition.kore via kore-lean --verify --eval-mode=cbv""#
        }
        Evidence::Effect(_) => {
            r#"  IO.println "EffectSim checked handled_forward_sim, handled_backward_sim and effect_swap_equiv""#
        }
    };
    let banner = match evidence {
        Evidence::KoreLeanVerified => {
            "Three-leg trace agreement checked against trace.kore via kore-lean --verify"
        }
        Evidence::Effect(_) => {
            "Three-leg trace agreement (kore-lean --verify) and effect-composition certificate passed"
        }
    };
    format!(
        r#"import Lean
import Lean.Data.Json
import {audit_module}
import KoreLean.Parser

open Lean KoreLean

{check_source}
private def signature (file : String) : IO Signature := do
  let .ok d := Parser.definition (← IO.FS.readFile file)
    | throw <| IO.userError s!"KORE parse failed for {{file}}"
  return Signature.ofModule d "KAYO-MACHINE"

private def verifyWithKoreLean : IO Unit := do
  let out ← IO.Process.output {{
    cmd := {kore_lean_lit}
    args := #["trace.kore", "KAYO-SPEC", "start.kore", "--eval-mode=cbv", "--verify", "--json",
      "--budget={KORE_LEAN_BUDGET}", {readings_args}]
  }}
  if out.exitCode != 0 then
    throw <| IO.userError s!"kore-lean --verify failed (exit {{out.exitCode}}): {{out.stdout}}{{out.stderr}}"
  let .ok json := Lean.Json.parse out.stdout
    | throw <| IO.userError s!"kore-lean output is not valid JSON: {{out.stdout}}"
  let .ok finals := json.getObjValAs? (Array String) "finals"
    | throw <| IO.userError s!"kore-lean did not return finals: {{out.stdout}}"
  let #[rawFinal] := finals
    | throw <| IO.userError s!"expected 1 kore-lean final, got {{finals.size}}"
  let .ok actualPat := Parser.pattern rawFinal
    | throw <| IO.userError s!"failed to parse kore-lean final pattern"
  unless actualPat == Bridge.{name}.expectedTracePat do
    throw <| IO.userError "kore-lean --verify final pattern mismatch with Lean trace encoding"

private partial def patHeads (acc : Std.HashSet String) : Pat → Std.HashSet String
  | .app h args => args.foldl patHeads (acc.insert h.name)
  | .un _ _ p | .bind _ _ _ p | .test _ _ _ p => patHeads acc p
  | .bin _ _ p q | .cmp _ _ _ p q => patHeads (patHeads acc p) q
  | _ => acc

private partial def machineClosure (sig : Signature) (frontier : List String)
    (seen : Std.HashSet String) : Std.HashSet String :=
  match frontier with
  | [] => seen
  | h :: rest =>
    let (seen', rest') := sig.axioms.foldl (init := (seen, rest)) fun (s, q) f =>
      match EquationOrder.lhs? f.body with
      | some lhs =>
        if lhs.head.name == h then
          (patHeads ({{}} : Std.HashSet String) f.body).fold (init := (s, q)) fun (s', q') n =>
            if s'.contains n then (s', q') else (s'.insert n, n :: q')
        else (s, q)
      | none => (s, q)
    machineClosure sig rest' seen'

private def checkEmission : IO Unit := do
  let defSig ← signature "definition.kore"
  let traceSig ← signature "trace.kore"
  unless defSig.rules == traceSig.rules do
    throw <| IO.userError "KAYO-MACHINE rewrite mismatch between definition.kore and trace.kore"
  let seeds := defSig.rules.foldl
    (fun s r => patHeads (patHeads s r.lhs) r.rhs)
    (Std.HashSet.ofList ["LblPickStep"])
  let heads := machineClosure defSig seeds.toList seeds
  let defDecls := defSig.declarations.filter (fun d => heads.contains d.name)
  let traceDecls := traceSig.declarations.filter (fun d => heads.contains d.name)
  unless defDecls == traceDecls do
    throw <| IO.userError "KAYO-MACHINE symbol profile mismatch between definition.kore and trace.kore"
  let relevant := fun f : Formula =>
    (EquationOrder.lhs? f.body).any fun lhs => heads.contains lhs.head.name
  let defAxioms := defSig.axioms.filter relevant
  let traceAxioms := traceSig.axioms.filter relevant
  unless defAxioms == traceAxioms do
    throw <| IO.userError "KAYO-MACHINE defining equation mismatch between definition.kore and trace.kore"
  verifyWithKoreLean
{emission_banner}
  IO.println s!"KAYO-MACHINE matched {{defAxioms.length}} formulas and {{defDecls.length}} symbol profiles"

def checkProofs : CoreM Unit := do
  let env ← getEnv
  let mut names := #[]
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless (`Bridge).isPrefixOf m || (`Spec).isPrefixOf m do continue
    names := names ++ data.constNames
  for thm in [`Bridge.{name}.run_checked, `Bridge.{name}.steps, `Bridge.{name}.stopped,
      `Bridge.{name}.trace_encodes, `Bridge.{name}.p2_from_kore_lean,
      `Bridge.{name}.finals_unique{extra}{closed}] do
    unless names.contains thm && (env.find? thm).any (·.isTheorem) do
      throwError "missing theorem {{thm}}"
    for dep in ← collectAxioms thm do
      unless [`propext, `Classical.choice, `Quot.sound].contains dep do
        throwError "unexpected dependency {{dep}} in {{thm}}"
  IO.println s!"{{names.size}} declarations checked"
  IO.println "ExecutableAgreement, CompiledTrace and AuditedTrace passed. {grade}. P3 unassessed."
  IO.println "{banner}"

def main : IO Unit := do
  checkSource
  checkEmission
  initSearchPath (← findSysroot)
  let logic ← importModules #[{{ module := `KoreLean.Logic }}] {{}}
  let core ← importModules #[{{ module := `{core_module} }}] {{}}
  let allowed := logic.header.moduleNames.filter ((`KoreLean).isPrefixOf ·)
  unless allowed.size == 73 do
    throw <| IO.userError s!"KORE logic closure changed: expected 73, got {{allowed.size}}"
  unless allowed.contains `KoreLean.Semantics.BinarySpec do
    throw <| IO.userError "missing pure BinarySpec in KORE logic closure"
  for m in core.header.moduleNames do
    if (`KoreLean).isPrefixOf m then
      for part in m.toString.splitOn "." do
        if ["Exec", "Interpreter", "Parser", "Normalize", "Normalizer"].contains part then
          throw <| IO.userError s!"forbidden dependency {{m}}"
    if (`KayoBridge.Certificates).isPrefixOf m || (`Bridge.{name}Certificates).isPrefixOf m ||
        ((`KoreLean).isPrefixOf m && !allowed.contains m) then
      throw <| IO.userError s!"forbidden dependency {{m}}"
  IO.println s!"Logic-only isolation passed ({{allowed.size}} KORE modules)"
  let env ← importModules #[{{ module := `Bridge.{name}Certificates }}] {{}}
  checkProofs.toIO' {{ fileName := "<audit>", fileMap := default }} {{ env }}
"#
    )
}

fn lakefile(
    name: &str,
    evidence: &Evidence,
    prelude: &Path,
    bridge: &Path,
    stationary: bool,
) -> String {
    let (extra, needs) = if stationary {
        (
            r#"input_file stationaryKore where
  path := "stationary/trace.kore"
"#,
            ", stationaryKore",
        )
    } else {
        ("", "")
    };
    let core_roots = match evidence {
        Evidence::KoreLeanVerified => format!("`Bridge.{name}"),
        Evidence::Effect(_) => format!("`Bridge.{name}, `{}", evidence.module(name)),
    };
    format!(
        r#"import Lake
open Lake DSL
package «kayo-spec-bridge» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require «kayo-prelude» from {}
require «kayo-bridge» from {}
require «kayo-spec» from "Spec"

@[default_target] lean_lib SpecBridge where
  roots := #[{core_roots}]

{extra}input_file definitionKore where
  path := "definition.kore"
input_file traceKore where
  path := "trace.kore"
input_file startKore where
  path := "start.kore"

@[default_target] lean_lib SpecCertificates where
  needs := #[definitionKore, traceKore, startKore{needs}]
  roots := #[`Bridge.{name}Certificates]
"#,
        lean_str_lit(&prelude.to_string_lossy()),
        lean_str_lit(&bridge.to_string_lossy())
    )
}

fn resolve_kore_lean_for_certify() -> Result<PathBuf, LangError> {
    resolve_kore_lean_binary()
        .ok_or_else(|| {
            error("cannot locate kore-lean binary (build kore-in-lean or set KAYO_KORE_LEAN)")
        })?
        .canonicalize()
        .map_err(|e| error(format!("canonicalize kore-lean: {e}")))
}

/// Generate a certification package for the first matching test, or supply a closed
/// `Expr::MachineRun` with concrete initial tapes and optional handler arms.
///
/// # Errors
/// Fails for missing runs, unsupported data, unsuccessful execution, missing `kore-lean`,
/// or any disagreement across `CoreEval`, `kayo-symbolic`, and `kore-lean --verify`.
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
    let lean = kayo_process::find_repo_resource(Some("KAYO_LEAN_DIR"), "lean")
        .ok_or_else(|| {
            error("cannot locate lean/ directory (set KAYO_LEAN_DIR or KAYO_REPO_ROOT)")
        })?
        .canonicalize()
        .map_err(|e| error(e.to_string()))?;
    let kore_lean = resolve_kore_lean_for_certify()?;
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
    let start_kore = "LblTestMain{}()\n";
    let symbolic_result = execute_symbolic(&driver_def)?;
    let kore_lean_result = execute_kore_lean(&kore_lean, &driver_kore, start_kore)?;
    if symbolic_result != kore_lean_result {
        return Err(error(format!(
            "kayo-symbolic and kore-lean --verify disagreed on trace.kore:\n  symbolic:  {}\n  kore-lean: {}",
            symbolic_result.to_kore_string(),
            kore_lean_result.to_kore_string()
        )));
    }
    let rows = symbolic_rows(&kore_lean_result, name)?;
    let expected_pat = ground(&kore_lean_result)?;
    let EvalOutcome::Finished(Val::List(trace)) = eval_program(&program) else {
        return Err(error("CoreEval did not produce a trace"));
    };
    if trace.len() != rows.len() || trace.is_empty() {
        return Err(error(format!(
            "expected matching traces, CoreEval {} rows, kore-lean {} rows",
            trace.len(),
            rows.len()
        )));
    }
    let driver = stationary_driver(m, &program.tests[0]);
    let stationary = if let Some(source) = &driver {
        if execute_kore_lean(&kore_lean, source, start_kore)? != symbolic_result {
            return Err(error("stationary driver disagrees with symbolic trace"));
        }
        stationary_certificate(source, &symbolic_result)?
    } else {
        String::new()
    };
    let evidence = Evidence::select(core, m);
    let kind = match &evidence {
        Evidence::KoreLeanVerified => CertificateEvidence::KoreLeanVerified,
        Evidence::Effect(_) => CertificateEvidence::EffectComposition,
    };
    let mut add = |path: &str, contents: String| {
        files.push(EmittedFile {
            path: path.into(),
            contents,
        });
    };
    add("lean-toolchain", format!("{TOOLCHAIN}\n"));
    let lake = lakefile(name, &evidence, &prelude, &bridge, driver.is_some());
    if let Some(source) = driver {
        add("stationary/trace.kore", source);
    }
    add("lakefile.lean", lake);
    add("definition.kore", kore);
    add("trace.kore", driver_kore);
    add("start.kore", start_kore.to_owned());
    add(
        &format!("Bridge/{name}.lean"),
        proofs(&program, m, &trace, &enc.source, &expected_pat)?,
    );
    add(
        &format!("Bridge/{name}Certificates.lean"),
        certificates(name, &evidence, &stationary),
    );
    add(
        "tools/AuditBridge.lean",
        audit(name, &evidence, &kore_lean, !stationary.is_empty()),
    );
    if let Evidence::Effect(proof) = evidence {
        add(&format!("Bridge/{name}EffectCert.lean"), proof);
    }
    Ok(Certification {
        grade: EvidenceGrade::ExecutableAgreement,
        stationary: !stationary.is_empty(),
        evidence: kind,
        steps: rows.len() - 1,
        constructors,
        files,
    })
}

#[cfg(test)]
#[expect(clippy::unwrap_used, reason = "test fixtures assert expected success directly")]
mod tests {
    use super::*;

    #[test]
    fn lakefile_disables_auto_implicit_for_the_bridge_package() {
        let cases = [
            (Evidence::KoreLeanVerified, "roots := #[`Bridge.M]\n"),
            (
                Evidence::Effect(String::new()),
                "roots := #[`Bridge.M, `Bridge.MEffectCert]\n",
            ),
        ];
        for (evidence, core_roots) in cases {
            let text = lakefile(
                "M",
                &evidence,
                Path::new("/p/kayo-prelude"),
                Path::new("/p/kayo-bridge"),
                false,
            );
            assert!(
                text.contains(
                    "package «kayo-spec-bridge» where\n  leanOptions := #[⟨`autoImplicit, false⟩]\n\nrequire «kayo-prelude» from "
                ),
                "{text}"
            );
            assert_eq!(text.matches("autoImplicit").count(), 1, "{text}");
            assert_eq!(text.matches("@[default_target]").count(), 2, "{text}");
            assert!(text.contains(core_roots), "{text}");
            let package_block = text
                .split("@[default_target]")
                .next()
                .unwrap()
                .lines()
                .skip_while(|line| !line.starts_with("package "))
                .skip(1);
            for line in package_block.filter(|line| !line.trim().is_empty()) {
                assert!(
                    line.starts_with("  ") || line.starts_with("require "),
                    "{line}"
                );
            }
        }
    }
}
