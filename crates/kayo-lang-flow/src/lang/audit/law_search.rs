#![forbid(unsafe_code)]
//! Counterexample search for laws that Z3 leaves `unknown`, evaluated by `CoreEval` in process.
//!
//! Inputs come from [`TypeGen`], seeded by the guard constants of the law and its dependencies.
//! Machine laws run on traces recorded from real transitions.
//! A search that finds nothing leaves the law open: it is not a proof.

use std::borrow::Cow;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::sync::Arc;
use std::time::{Duration, Instant};

use kayo_lang_eval::lang::core_eval::{
    INIT_RULE_NAME, MachineTraceRecorder, NormativeLimits, TraceAction, TraceEnd, TypeGen,
    eval_query_by_name,
};
use kayo_lang_eval::lang::reduce::{reduce_trace, reduce_val_in};

use crate::lang::LangError;
use crate::lang::backend::lean::obligations::Check;
use crate::lang::canonical::{canonicalize_val, escape_canonical_str};
use crate::lang::core_ir::{
    CalleeTarget, CoreMachine, CoreProgram, CoreTy, DeclNamespace, Expr, LawBody, LawDecl, Param,
    QueryDecl, TypeExpr, VarId,
};
use crate::lang::prove::z3_program;
use crate::lang::slice::SliceProfile;
use crate::lang::u256::KayoU256;
use crate::lang::val::{CtorStructVal, CtorVal, EvalOutcome, StructVal, Val, mask_width};

/// Trials that must hold before a law with an unbounded domain counts as passed.
const TRIALS: usize = 500;
/// Discarded trials before the search gives up.
const MAX_DISCARDS: usize = 1000;
/// Trials stopped by an evaluation limit before the search gives up.
const MAX_LIMITED: usize = 8;
/// Law evaluations that shrinking one counterexample may use.
const MAX_REDUCE_CALLS: usize = 4000;
/// Trials that must hold before a law whose search ran out of time counts as passed.
const MIN_TRIALS: usize = 8;
/// Time after which no further trial of a law starts.
const TIME_LIMIT: Duration = Duration::from_secs(2);
/// Sampled values per input type.
const POOL: usize = 64;
/// Automatic transitions of one recorded run.
const RUN_STEPS: u64 = 128;
/// Name of the query that evaluates the law; no source declaration can have it.
const QUERY: &str = "kayo::law";

/// Searches a counterexample for each law of `core` in `names`.
///
/// The result has one [`Check`] per name; a law that cannot be searched has a [`Check::Error`].
///
/// # Errors
/// Returns the refusal of [`z3_program`], whose monomorphic machines the search runs.
pub fn search_laws(
    core: &CoreProgram,
    names: &[&str],
) -> Result<BTreeMap<String, Check>, LangError> {
    let program = z3_program(core)?;
    Ok(names
        .iter()
        .map(|name| {
            let check = search_law(&program, name).unwrap_or_else(|message| Check::Error { message });
            ((*name).to_owned(), check)
        })
        .collect())
}

fn search_law(core: &CoreProgram, name: &str) -> Result<Check, String> {
    let law = core
        .laws
        .iter()
        .find(|l| l.name == name)
        .ok_or_else(|| format!("law `{name}` is not in the program"))?;
    let program = law_program(core, law).map_err(|e| e.to_string())?;
    let values = TypeGen::new(&program);
    let search = Search {
        core: &program,
        domains: domains(&program, &values, law)?,
    };
    Ok(match finite_inputs(&values, law) {
        Some(inputs) => search.run(inputs.into_iter(), true, TIME_LIMIT),
        None => search.run((0..).map(|trial| search.sample(trial)), false, TIME_LIMIT),
    })
}

/// The dependencies of `law` with a query [`QUERY`] that evaluates it.
///
/// A law that calls a query keeps the whole program, because a slice has no queries.
fn law_program(core: &CoreProgram, law: &LawDecl) -> Result<CoreProgram, LangError> {
    let root = (DeclNamespace::Law, law.name.clone());
    let base = core
        .try_slice(&[root], SliceProfile::Eval)
        .ok()
        .filter(|p| p.laws.iter().any(|l| l.name == law.name))
        .map_or(Cow::Borrowed(core), Cow::Owned);
    let (params, body) = match &law.body {
        LawBody::Expr(body) => (Vec::new(), body.clone()),
        LawBody::ForallVal { params, body } => (params.clone(), body.clone()),
        LawBody::Steps { machine, .. } | LawBody::Runs { machine, .. } => {
            let named = TypeExpr::Named(machine.clone(), Vec::new());
            let trace = Param {
                name: "trace".to_owned(),
                id: 0,
                ty: TypeExpr::Trace(Box::new(named)),
            };
            let var = VarId {
                id: trace.id,
                name_hint: trace.name.clone(),
            };
            let call = Expr::Call {
                builtin: None,
                target: CalleeTarget::Law(law.name.clone()),
                callee: law.name.clone(),
                args: vec![Expr::Var(var, CoreTy::Trace(machine.clone()))],
                result_ty: CoreTy::Bool,
            };
            (vec![trace], call)
        }
    };
    base.try_reseal(|d| {
        d.tests.clear();
        d.queries.push(QueryDecl {
            name: QUERY.to_owned(),
            params,
            ret_ty: TypeExpr::Bool,
            body,
        });
        // The added query has no source module.
        d.decl_modules = crate::lang::ast::DeclModules::default();
    })
}

/// Which traces a law ranges over.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TraceKind {
    /// Every trace, including a lone initial state (`Trace<M>` parameters).
    Any,
    /// Traces with a transition, whose first event is arbitrary (`M::steps`).
    Steps,
    /// Traces with a transition that end quiescent when `M` has no input rule (`M::runs`).
    Runs,
}

struct RunDomain<'a> {
    machine: &'a CoreMachine,
    kind: TraceKind,
    tapes: Vec<Vec<Val>>,
    events: Vec<Val>,
    /// Input rules with the sampled values of each parameter.
    inputs: Vec<(&'a str, Vec<Vec<Val>>)>,
    has_automatic: bool,
}

enum Domain<'a> {
    Values(Vec<Val>),
    Runs(Box<RunDomain<'a>>),
}

#[derive(Clone, Debug, PartialEq)]
enum Action {
    Fire(String, Vec<Val>),
    Resume,
}

#[derive(Clone, Debug, PartialEq)]
struct Run {
    tapes: Vec<Val>,
    event: Val,
    actions: Vec<Action>,
}

#[derive(Clone, Debug, PartialEq)]
enum Input {
    Value(Val),
    Run(Run),
}

fn traced_machine(ty: &TypeExpr) -> Option<&str> {
    match ty {
        TypeExpr::Trace(machine) => match &**machine {
            TypeExpr::Named(name, _) => Some(name),
            _ => None,
        },
        _ => None,
    }
}

fn domains<'a>(
    core: &'a CoreProgram,
    values: &TypeGen<'_>,
    law: &LawDecl,
) -> Result<Vec<Domain<'a>>, String> {
    let runs = |name: &str, kind| run_domain(core, values, name, kind);
    match &law.body {
        LawBody::Expr(_) => Ok(Vec::new()),
        LawBody::ForallVal { params, .. } => params
            .iter()
            .map(|p| match traced_machine(&p.ty) {
                Some(machine) => runs(machine, TraceKind::Any),
                None => pool(values, &p.ty).map(Domain::Values),
            })
            .collect(),
        LawBody::Steps { machine, .. } => Ok(vec![runs(machine, TraceKind::Steps)?]),
        LawBody::Runs { machine, .. } => Ok(vec![runs(machine, TraceKind::Runs)?]),
    }
}

fn run_domain<'a>(
    core: &'a CoreProgram,
    values: &TypeGen<'_>,
    name: &str,
    kind: TraceKind,
) -> Result<Domain<'a>, String> {
    let machine = core
        .machines
        .iter()
        .find(|m| m.name == name)
        .ok_or_else(|| format!("machine `{name}` is not in the program"))?;
    let tapes = machine.tapes.iter().map(|t| pool(values, &t.ty)).collect::<Result<_, _>>()?;
    let events = match &machine.emits {
        Some(ty) if kind == TraceKind::Steps => {
            pool(values, &TypeExpr::Option(Box::new(ty.clone())))?
        }
        _ => vec![Val::None],
    };
    let is_input = |r: &&crate::lang::core_ir::RuleDecl| r.input.is_some() || r.has_input_parens;
    let inputs = machine
        .rules
        .iter()
        .filter(is_input)
        .map(|r| {
            let args = r.input.iter().chain(&r.extra_inputs);
            let args = args.map(|(_, ty)| pool(values, ty)).collect::<Result<_, _>>()?;
            Ok((r.name.as_str(), args))
        })
        .collect::<Result<Vec<_>, String>>()?;
    Ok(Domain::Runs(Box::new(RunDomain {
        machine,
        kind,
        tapes,
        events,
        has_automatic: machine.rules.len() > inputs.len(),
        inputs,
    })))
}

fn pool(values: &TypeGen<'_>, ty: &TypeExpr) -> Result<Vec<Val>, String> {
    if matches!(ty, TypeExpr::Pool(_)) {
        return Ok(vec![Val::Map(Arc::default())]);
    }
    [4, 8]
        .into_iter()
        .map(|depth| values.samples(ty, depth, POOL))
        .find(|pool| !pool.is_empty())
        .ok_or_else(|| format!("no generated value for law input type {ty:?}"))
}

/// Every input of a law whose whole domain has at most [`TRIALS`] elements.
fn finite_inputs(values: &TypeGen<'_>, law: &LawDecl) -> Option<Vec<Vec<Input>>> {
    let params = match &law.body {
        LawBody::Expr(_) => &[][..],
        LawBody::ForallVal { params, .. } => params,
        LawBody::Steps { .. } | LawBody::Runs { .. } => return None,
    };
    let mut rows = vec![Vec::new()];
    for param in params {
        let column = values.exhaustive(&param.ty)?;
        if rows.len().checked_mul(column.len())? > TRIALS {
            return None;
        }
        rows = rows
            .iter()
            .flat_map(|row: &Vec<Input>| {
                column.iter().map(move |v| {
                    let mut row = row.clone();
                    row.push(Input::Value(v.clone()));
                    row
                })
            })
            .collect();
    }
    Some(rows)
}

/// `SplitMix64`, seeded by the trial number, so that every trial can be replayed alone.
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut x = self.0;
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^= x >> 31;
        usize::try_from(x % n.max(1) as u64).unwrap_or(0)
    }

    fn pick<'t, T>(&mut self, items: &'t [T]) -> &'t T {
        &items[self.below(items.len())]
    }

    /// The sample at index `trial`, then random samples and combinations of them.
    fn value(&mut self, pool: &[Val], trial: usize) -> Val {
        if trial < POOL {
            return pool[trial % pool.len()].clone();
        }
        let mut value = self.pick(pool).clone();
        for _ in 0..self.below(4) {
            let other = self.pick(pool).clone();
            value = self.combine(value, other);
        }
        value
    }

    /// A value of the shared type of `a` and `b`, built from both.
    fn combine(&mut self, a: Val, b: Val) -> Val {
        match (a, b) {
            (Val::Z(a), Val::Z(b)) => Val::Z(if self.below(2) == 0 { a + b } else { a - b }),
            (Val::Int(w, a), Val::Int(_, b)) => {
                Val::Int(w, mask_width(w, if self.below(2) == 0 { a + b } else { a - b }))
            }
            (Val::U256(KayoU256(a)), Val::U256(b)) => Val::U256(KayoU256(a).wrapping_add(b)),
            (Val::Str(a), Val::Str(b)) => Val::str(Arc::unwrap_or_clone(a) + &b),
            (Val::Bytes(a), Val::Bytes(b)) => Val::Bytes(Arc::new([&a[..], &b[..]].concat())),
            (Val::List(a), Val::List(b)) => Val::List([&a[..], &b[..]].concat().into()),
            (Val::Set(a), Val::Set(b)) => {
                let mut set = Arc::unwrap_or_clone(a);
                set.extend(Arc::unwrap_or_clone(b));
                Val::set(set)
            }
            (Val::Map(a), Val::Map(b)) => {
                let mut map = Arc::unwrap_or_clone(a);
                map.extend(Arc::unwrap_or_clone(b));
                Val::Map(Arc::new(map))
            }
            (Val::Some(a), Val::Some(b)) => Val::Some(Box::new(self.combine(*a, *b))),
            (Val::Ok(a), Val::Ok(b)) => Val::Ok(Box::new(self.combine(*a, *b))),
            (Val::Err(a), Val::Err(b)) => Val::Err(Box::new(self.combine(*a, *b))),
            (Val::Tuple(a, c), Val::Tuple(b, d)) => {
                Val::Tuple(Box::new(self.combine(*a, *b)), Box::new(self.combine(*c, *d)))
            }
            (Val::Struct(sv), Val::Struct(sv2)) => {
                let StructVal { name, fields: a } = Arc::unwrap_or_clone(sv);
                let b = Arc::unwrap_or_clone(sv2).fields;
                Val::structure(name, self.fields(a, b))
            }
            (Val::Ctor(cv), Val::Ctor(cv2)) if cv.variant == cv2.variant => {
                let CtorVal { enum_name: name, variant, args: a } = Arc::unwrap_or_clone(cv);
                let b = Arc::unwrap_or_clone(cv2).args;
                let args = a.into_iter().zip(b).map(|(a, b)| self.combine(a, b)).collect();
                Val::ctor(name, variant, args)
            }
            (Val::CtorStruct(csv), Val::CtorStruct(csv2)) if csv.variant == csv2.variant => {
                let CtorStructVal { enum_name: name, variant, fields: a } = Arc::unwrap_or_clone(csv);
                let b = Arc::unwrap_or_clone(csv2).fields;
                Val::ctor_struct(name, variant, self.fields(a, b))
            }
            (a, b) => {
                if self.below(2) == 0 {
                    a
                } else {
                    b
                }
            }
        }
    }

    fn fields(
        &mut self,
        a: BTreeMap<String, Val>,
        b: BTreeMap<String, Val>,
    ) -> BTreeMap<String, Val> {
        a.into_iter()
            .zip(b.into_values())
            .map(|((name, a), b)| (name, self.combine(a, b)))
            .collect()
    }

    fn run(&mut self, domain: &RunDomain<'_>, trial: usize) -> Run {
        let mut actions = Vec::new();
        if domain.inputs.is_empty() {
            actions.push(Action::Resume);
        } else {
            let longest = match trial {
                0..100 => 4,
                100..400 => 12,
                _ => 40,
            };
            let choices = domain.inputs.len() + usize::from(domain.has_automatic);
            for _ in 0..=self.below(longest) {
                let action = domain.inputs.get(self.below(choices)).map_or(
                    Action::Resume,
                    |(rule, args)| {
                        let args = args.iter().map(|pool| self.value(pool, POOL)).collect();
                        Action::Fire((*rule).to_owned(), args)
                    },
                );
                actions.push(action);
            }
        }
        Run {
            tapes: domain.tapes.iter().map(|pool| self.value(pool, trial)).collect(),
            event: domain.events[trial % domain.events.len()].clone(),
            actions,
        }
    }
}

enum Verdict {
    Holds,
    /// The law is false (`None`) or refused with this code.
    Fails(Option<String>),
    /// The input is outside the domain, or the law needs a hook or relation that has no value.
    Discarded,
    /// An evaluation limit was reached.
    Limited,
}

struct Search<'a> {
    core: &'a CoreProgram,
    domains: Vec<Domain<'a>>,
}

impl Search<'_> {
    fn sample(&self, trial: usize) -> Vec<Input> {
        let mut rng = Rng(trial as u64);
        self.domains
            .iter()
            .map(|domain| match domain {
                Domain::Values(pool) => Input::Value(rng.value(pool, trial)),
                Domain::Runs(runs) => Input::Run(rng.run(runs, trial)),
            })
            .collect()
    }

    /// Runs at least one trial and starts no further one after `time_limit`.
    /// A search cut short below [`MIN_TRIALS`] is inconclusive, which [`Check::GaveUp`] reports.
    fn run(
        &self,
        inputs: impl Iterator<Item = Vec<Input>>,
        exhaustive: bool,
        time_limit: Duration,
    ) -> Check {
        let start = Instant::now();
        let (mut tests, mut discards, mut limited) = (0, 0, 0);
        for (trial, input) in inputs.enumerate() {
            if trial > 0 && start.elapsed() >= time_limit {
                if tests < MIN_TRIALS {
                    return Check::GaveUp { discards: discards + limited };
                }
                break;
            }
            match self.verdict(&input) {
                Verdict::Holds => tests += 1,
                Verdict::Fails(code) => return self.falsified(trial, input, code.as_deref()),
                Verdict::Discarded => discards += 1,
                Verdict::Limited => limited += 1,
            }
            if discards >= MAX_DISCARDS || limited >= MAX_LIMITED {
                return Check::GaveUp { discards: discards + limited };
            }
            if !exhaustive && tests >= TRIALS {
                break;
            }
        }
        if tests == 0 {
            return Check::GaveUp { discards: discards + limited };
        }
        Check::Passed { tests }
    }

    fn verdict(&self, inputs: &[Input]) -> Verdict {
        let Some(args) = self.arguments(inputs) else {
            return Verdict::Discarded;
        };
        match eval_query_by_name(self.core, QUERY, args, &BTreeMap::new()) {
            EvalOutcome::Finished(Val::Bool(true)) => Verdict::Holds,
            EvalOutcome::Finished(Val::Bool(false)) => Verdict::Fails(None),
            EvalOutcome::Finished(_) => Verdict::Fails(Some("law-non-bool".to_owned())),
            EvalOutcome::Refused(code)
                if matches!(code.as_str(), "hook-unbound" | "proof-only-relation-in-exec") =>
            {
                Verdict::Discarded
            }
            EvalOutcome::Refused(code) => Verdict::Fails(Some(code)),
            EvalOutcome::Incomplete { .. } => Verdict::Limited,
        }
    }

    fn arguments(&self, inputs: &[Input]) -> Option<Vec<Val>> {
        inputs
            .iter()
            .zip(&self.domains)
            .map(|(input, domain)| match (input, domain) {
                (Input::Value(v), _) => Some(v.clone()),
                (Input::Run(run), Domain::Runs(domain)) => self.trace(run, domain),
                (Input::Run(_), Domain::Values(_)) => None,
            })
            .collect()
    }

    /// Records `run`, leaving out the input actions that the machine refuses.
    fn trace(&self, run: &Run, domain: &RunDomain<'_>) -> Option<Val> {
        let machine = domain.machine;
        let names = machine.tapes.iter().map(|t| t.name.clone());
        let tapes: BTreeMap<_, _> = names.zip(run.tapes.iter().cloned()).collect();
        let limits = NormativeLimits {
            machine_steps: RUN_STEPS,
            ..NormativeLimits::DEFAULT
        };
        let mut actions: Vec<TraceAction<'_>> = run
            .actions
            .iter()
            .map(|action| match action {
                Action::Fire(rule, args) => TraceAction::Invoke {
                    rule,
                    args: args.clone(),
                },
                Action::Resume => TraceAction::Resume { handle_arms: &[] },
            })
            .collect();
        let recorded = loop {
            let recorded = MachineTraceRecorder::record(
                self.core,
                &machine.name,
                tapes.clone(),
                &actions,
                &BTreeMap::new(),
                limits,
            );
            if !matches!(recorded.end(), TraceEnd::Refused(_)) {
                break recorded;
            }
            let fired = recorded
                .steps()
                .iter()
                .filter(|s| domain.inputs.iter().any(|(rule, _)| *rule == s.rule_name))
                .count();
            let refused = actions
                .iter()
                .enumerate()
                .filter(|(_, a)| matches!(a, TraceAction::Invoke { .. }))
                .nth(fired)
                .map(|(i, _)| i);
            match refused {
                Some(i) => drop(actions.remove(i)),
                None => break recorded,
            }
        };
        let quiescent = matches!(recorded.end(), TraceEnd::Ok);
        if domain.kind == TraceKind::Runs && domain.inputs.is_empty() && !quiescent {
            return None;
        }
        let mut steps: Vec<Val> = recorded.steps().iter().map(|s| s.state_after.clone()).collect();
        debug_assert!(recorded.steps().first().is_none_or(|s| s.rule_name == INIT_RULE_NAME));
        if steps.len() < 2 && domain.kind != TraceKind::Any {
            return None;
        }
        if let Some(Val::Step(step)) = steps.first_mut() {
            Arc::make_mut(step).event = run.event.clone();
        }
        Some(Val::List(steps.into()))
    }

    fn falsified(&self, trial: usize, input: Vec<Input>, code: Option<&str>) -> Check {
        let mut reducer = Reducer {
            search: self,
            code,
            smallest: input,
            shrink_steps: 0,
            calls: 0,
        };
        reducer.reduce();
        let mut witness = self.show(&reducer.smallest);
        if let Some(code) = code {
            witness = format!("{witness} (refused: {code})");
        }
        Check::Falsified {
            witness,
            shrink_steps: reducer.shrink_steps,
            seed: trial.to_string(),
        }
    }

    fn show(&self, inputs: &[Input]) -> String {
        let show = |(input, domain): (&Input, &Domain<'_>)| match (input, domain) {
            (Input::Run(run), Domain::Runs(domain)) => show_run(run, domain.machine),
            (Input::Run(run), Domain::Values(_)) => format!("{run:?}"),
            (Input::Value(v), _) => show_val(v),
        };
        let shown: Vec<String> = inputs.iter().zip(&self.domains).map(show).collect();
        if shown.is_empty() {
            return "no inputs".to_owned();
        }
        if let [only] = &shown[..] {
            return only.clone();
        }
        let query = self.core.queries.iter().find(|q| q.name == QUERY);
        let params = query.into_iter().flat_map(|q| &q.params);
        let shown: Vec<String> =
            params.zip(shown).map(|(p, v)| format!("{} = {v}", p.name)).collect();
        shown.join(", ")
    }
}

/// Shrinks a counterexample while the law keeps failing with the same `code`.
struct Reducer<'s, 'a> {
    search: &'s Search<'a>,
    code: Option<&'s str>,
    smallest: Vec<Input>,
    shrink_steps: usize,
    calls: usize,
}

impl Reducer<'_, '_> {
    fn reduce(&mut self) {
        loop {
            let before = self.smallest.clone();
            for i in 0..before.len() {
                match self.smallest[i].clone() {
                    Input::Value(v) => self.reduce_part(i, &v, |v| Input::Value(v.clone())),
                    Input::Run(run) => self.reduce_run(i, run),
                }
            }
            if self.smallest == before {
                return;
            }
        }
    }

    fn reduce_run(&mut self, i: usize, mut run: Run) {
        run.actions = reduce_trace(&run.actions, |actions| {
            let actions = actions.to_vec();
            self.fails(i, Input::Run(Run { actions, ..run.clone() }))
        });
        let parts = 1 + run.tapes.len() + run.actions.len();
        for part in 0..parts {
            let slots = match self.smallest[i].clone() {
                Input::Run(mut run) => part_values(&mut run, part).len(),
                Input::Value(_) => 0,
            };
            for slot in 0..slots {
                let Input::Run(mut run) = self.smallest[i].clone() else {
                    return;
                };
                let value = part_values(&mut run, part)[slot].clone();
                self.reduce_part(i, &value, |v| {
                    let mut run = run.clone();
                    part_values(&mut run, part)[slot] = v.clone();
                    Input::Run(run)
                });
            }
        }
    }

    fn reduce_part(&mut self, i: usize, value: &Val, build: impl Fn(&Val) -> Input) {
        let core = self.search.core;
        let _ = reduce_val_in(core, value, |v| self.fails(i, build(v)));
    }

    fn fails(&mut self, i: usize, input: Input) -> bool {
        if self.calls >= MAX_REDUCE_CALLS {
            return false;
        }
        self.calls += 1;
        let mut candidate = self.smallest.clone();
        candidate[i] = input;
        let fails = matches!(self.search.verdict(&candidate), Verdict::Fails(code) if code.as_deref() == self.code);
        if fails && candidate != self.smallest {
            self.shrink_steps += 1;
            self.smallest = candidate;
        }
        fails
    }
}

/// The values of one part of a run: the event, one tape, or the arguments of one action.
fn part_values(run: &mut Run, part: usize) -> &mut [Val] {
    let tapes = run.tapes.len();
    match part {
        0 => std::slice::from_mut(&mut run.event),
        p if p <= tapes => std::slice::from_mut(&mut run.tapes[p - 1]),
        p => match &mut run.actions[p - 1 - tapes] {
            Action::Fire(_, args) => args,
            Action::Resume => &mut [],
        },
    }
}

fn show_run(run: &Run, machine: &CoreMachine) -> String {
    let tapes = machine.tapes.iter().zip(&run.tapes);
    let tapes: Vec<String> = tapes.map(|(t, v)| format!("{}: {}", t.name, show_val(v))).collect();
    let mut out = format!("{}::init({{ {} }})", machine.name, tapes.join(", "));
    for action in &run.actions {
        let _ = match action {
            Action::Fire(rule, args) => write!(out, ".{rule}({})", show_vals(args)),
            Action::Resume => write!(out, ".resume()"),
        };
    }
    if run.event != Val::None {
        let _ = write!(out, " with first event {}", show_val(&run.event));
    }
    out
}

fn show_vals<'v>(vals: impl IntoIterator<Item = &'v Val>) -> String {
    let shown: Vec<String> = vals.into_iter().map(show_val).collect();
    shown.join(", ")
}

fn show_fields(fields: &BTreeMap<String, Val>) -> String {
    let shown: Vec<String> = fields.iter().map(|(k, v)| format!("{k}: {}", show_val(v))).collect();
    shown.join(", ")
}

/// Source-like spelling of `v`.
fn show_val(v: &Val) -> String {
    match v {
        Val::Unit => "()".to_owned(),
        Val::Bool(b) => b.to_string(),
        Val::Z(n) => n.to_string(),
        Val::Int(_, n) => n.to_string(),
        Val::U256(n) => n.to_dec_string(),
        Val::Str(s) => format!("\"{}\"", escape_canonical_str(s)),
        Val::Bytes(b) => format!("Bytes::from_list({b:?})"),
        Val::None => "Option::None".to_owned(),
        Val::Some(x) => format!("Option::Some({})", show_val(x)),
        Val::Ok(x) => format!("Result::Ok({})", show_val(x)),
        Val::Err(x) => format!("Result::Err({})", show_val(x)),
        Val::Tuple(a, b) => format!("({}, {})", show_val(a), show_val(b)),
        Val::List(xs) => format!("[{}]", show_vals(xs)),
        Val::Set(xs) => format!("{{{}}}", show_vals(xs.iter())),
        Val::Map(m) => {
            let entries = m.iter().map(|(k, v)| format!("{} => {}", show_val(k), show_val(v)));
            format!("{{{}}}", entries.collect::<Vec<_>>().join(", "))
        }
        Val::Struct(sv) => {
            let StructVal { name, fields } = &**sv;
            format!("new {name} {{ {} }}", show_fields(fields))
        }
        Val::Ctor(cv) if cv.args.is_empty() => {
            let CtorVal { enum_name: name, variant, .. } = &**cv;
            format!("{name}::{variant}")
        }
        Val::Ctor(cv) => {
            let CtorVal { enum_name: name, variant, args } = &**cv;
            format!("{name}::{variant}({})", show_vals(args))
        }
        Val::CtorStruct(csv) => {
            let CtorStructVal { enum_name: name, variant, fields } = &**csv;
            format!("{name}::{variant} {{ {} }}", show_fields(fields))
        }
        Val::F32(_) | Val::F64(_) | Val::Step(_) => canonicalize_val(v),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::elaborate_spec;
    use crate::lang::prove::{LawProofStatus, prove_core_laws_with_z3, z3_available};

    fn check(source: &str, law: &str) -> Check {
        let core = elaborate_spec(source).expect("spec");
        search_laws(&core, &[law]).expect("search").remove(law).expect("one check per law")
    }

    fn witness(source: &str, law: &str) -> String {
        match check(source, law) {
            Check::Falsified { witness, .. } => witness,
            other => panic!("`{law}` is not falsified: {other:?}"),
        }
    }

    const LISTS: &str = "
law identity_list: forall xs: List<Int>. List::len(List::concat(xs, [])) == List::len(xs);
law too_short: forall xs: List<Int>. List::len(xs) < 3;
law longer: forall xs: List<Int>. List::len(xs) < 7;
";

    const LEDGER: &str = "
enum Ev { Paid(Int) }
machine Ledger emits Ev {
    tapes { balance: Int, open: Bool, }
    rule close() { open: true => false, }
    rule reopen() { open: false => true, }
    rule pay(n: Int) { balance: b => b + n, open: true, }
        where { requires n > 0; emit Ev::Paid(n); }
    rule take(n: Int) { balance: b => b - n, open: true, }
        where { requires n > 40; }
}
law steps_grow: forall [s, t] in Ledger::steps. t.tapes.balance >= s.tapes.balance;
law runs_grow: forall [s, .., t] in Ledger::runs. t.tapes.balance >= s.tapes.balance;
law first_kept: forall tr: Trace<Ledger>. tr.first == tr.first;
";

    const LEDGER_WITNESS: &str = "Ledger::init({ balance: 0, open: false }).reopen().take(41)";

    #[test]
    fn broken_laws_outside_the_z3_fragment_are_shrunk_within_50_ms() {
        for (source, law, expected) in [
            (LISTS, "too_short", "[0, 0, 0]"),
            (LISTS, "longer", "[0, 0, 0, 0, 0, 0, 0]"),
            (LEDGER, "steps_grow", LEDGER_WITNESS),
            (LEDGER, "runs_grow", LEDGER_WITNESS),
        ] {
            let core = elaborate_spec(source).expect("spec");
            if z3_available() {
                let report = prove_core_laws_with_z3(&core).expect("Z3");
                let row = report.laws.iter().find(|l| l.name == law).expect("Z3 row");
                if law != "steps_grow" {
                    assert_eq!(row.status, LawProofStatus::Unknown, "{law}");
                }
            }
            // The fastest of several runs measures the search rather than the load of the host.
            let mut fastest = Duration::MAX;
            for _ in 0..5 {
                let start = Instant::now();
                let checks = search_laws(&core, &[law]).expect("search");
                fastest = fastest.min(start.elapsed());
                match &checks[law] {
                    Check::Falsified { witness, .. } => assert_eq!(witness, expected),
                    other => panic!("`{law}` is not falsified: {other:?}"),
                }
            }
            assert!(fastest < Duration::from_millis(50), "{law}: {fastest:?}");
        }
    }

    #[test]
    fn valid_laws_pass_every_trial() {
        assert_eq!(check(LISTS, "identity_list"), Check::Passed { tests: TRIALS });
        assert_eq!(check(LEDGER, "first_kept"), Check::Passed { tests: TRIALS });
    }

    #[test]
    fn a_small_domain_is_checked_completely() {
        let source = "
            law all_bytes: forall b: U8. List::len([b]) == 1;
            law one_byte: forall b: U8, c: Bool. List::len([b]) == 1 && (b != 173 || c);
            law wide: forall b: U8. List::len([b]) == 1 && b != 173;";
        assert_eq!(check(source, "all_bytes"), Check::Passed { tests: 256 });
        assert_eq!(witness(source, "wide"), "173");
        assert_eq!(witness(source, "one_byte"), "b = 173, c = false");
    }

    #[test]
    fn a_search_out_of_time_needs_the_minimum_trials_to_pass() {
        let source = "
            law same: forall xs: List<Int>. xs == xs;
            law both: forall a: Bool, b: Bool. a == a && b == b;
            law wrong: forall b: U8. List::len([b]) == 2;";
        let spec = elaborate_spec(source).expect("spec");
        let core = z3_program(&spec).expect("program");
        let run = |name: &str, time_limit| {
            let law = core.laws.iter().find(|l| l.name == name).expect("law");
            let program = law_program(&core, law).expect("law program");
            let values = TypeGen::new(&program);
            let search = Search {
                core: &program,
                domains: domains(&program, &values, law).expect("domains"),
            };
            match finite_inputs(&values, law) {
                Some(inputs) => search.run(inputs.into_iter(), true, time_limit),
                None => search.run((0..).map(|t| search.sample(t)), false, time_limit),
            }
        };
        assert_eq!(run("same", Duration::ZERO), Check::GaveUp { discards: 0 });
        assert_eq!(run("both", Duration::ZERO), Check::GaveUp { discards: 0 });
        assert_eq!(run("both", TIME_LIMIT), Check::Passed { tests: 4 });
        assert!(matches!(run("wrong", Duration::ZERO), Check::Falsified { .. }));
    }

    #[test]
    fn guard_constants_seed_the_search() {
        let source = "
            fn is_magic(x: U64, s: Str) -> Bool { x == 918273645 && s == \"halt\" }
            law no_magic: forall x: U64, s: Str. !is_magic(x, s);";
        assert_eq!(witness(source, "no_magic"), "x = 918273645, s = \"halt\"");
    }

    #[test]
    fn recursive_values_shrink_to_the_smallest_tree() {
        let source = "
            enum Tree { Leaf(Int), Node(Tree, Tree) }
            fn leaves(t: Tree) -> Int { match t { Tree::Leaf(_) => 1, Tree::Node(a, b) => leaves(a) + leaves(b) } }
            law narrow: forall t: Tree. leaves(t) < 3;";
        let shown = witness(source, "narrow");
        let two = "Tree::Node(Tree::Leaf(0), Tree::Leaf(0))";
        assert!(
            shown == format!("Tree::Node(Tree::Leaf(0), {two})")
                || shown == format!("Tree::Node({two}, Tree::Leaf(0))"),
            "{shown}"
        );
    }

    #[test]
    fn a_law_that_calls_queries_or_laws_is_searched() {
        let source = "query q() -> Bool { base() } law base: false; law bad: q();";
        assert_eq!(witness(source, "bad"), "no inputs");
    }

    #[test]
    fn a_refused_law_is_falsified_and_keeps_its_code() {
        let source = "law fits: forall a: U64, b: U64. a + b >= a;";
        let shown = witness(source, "fits");
        assert!(shown.contains("int-overflow"), "{shown}");
    }

    #[test]
    fn an_unbound_hook_discards_the_trial() {
        let source = "effect Io { fn ask(x: U64) -> U64; }
            law asked: forall x: U64. Io::ask(x) == Io::ask(x);
            law not_zero: forall x: U64. (x > 0 ==> Io::ask(x) == 1) && (x == 0 ==> false);";
        assert!(matches!(check(source, "asked"), Check::GaveUp { .. }));
        assert_eq!(witness(source, "not_zero"), "0");
    }

    #[test]
    fn runs_of_a_machine_without_inputs_end_quiescent() {
        let source = "
            machine Count { tapes { x: Int, } rule tick { x: n => n + 1, } where { requires n < 5; } }
            law ends: forall [s, .., t] in Count::runs. t.tapes.x == 5;
            law below: forall [s, .., t] in Count::runs. t.tapes.x < 5;";
        assert!(!matches!(check(source, "ends"), Check::Falsified { .. }));
        assert_eq!(witness(source, "below"), "Count::init({ x: 0 }).resume()");
    }

    #[test]
    fn unknown_laws_and_missing_types_report_an_error() {
        assert!(matches!(check(LISTS, "absent"), Check::Error { .. }));
        let core = elaborate_spec(LISTS).expect("spec");
        let values = TypeGen::new(&core);
        assert!(pool(&values, &TypeExpr::Named("Absent".to_owned(), vec![])).is_err());
    }

    #[test]
    fn corpus_verdicts_agree_with_z3() {
        if !z3_available() {
            return;
        }
        let source =
            include_str!("../../../../../semantics/kayo-lang/corpus/z3-laws/arithmetic.kayo");
        let core = elaborate_spec(source).expect("corpus spec");
        let report = prove_core_laws_with_z3(&core).expect("Z3");
        let names: Vec<&str> = core.laws.iter().map(|l| l.name.as_str()).collect();
        let checks = search_laws(&core, &names).expect("search");
        assert!(report.proved > 0 && report.refuted > 0);
        for law in &report.laws {
            let falsified = matches!(checks[&law.name], Check::Falsified { .. });
            match law.status {
                LawProofStatus::Proved => assert!(!falsified, "{}", law.name),
                LawProofStatus::Refuted => assert!(falsified, "{}", law.name),
                LawProofStatus::Unknown | LawProofStatus::ToolError => {}
            }
        }
        let hook_law =
            include_str!("../../../../../semantics/kayo-lang/corpus/16-extern-hook-and-law.kayo");
        assert_eq!(witness(hook_law, "doubled_hash_even"), "0");
    }
}
