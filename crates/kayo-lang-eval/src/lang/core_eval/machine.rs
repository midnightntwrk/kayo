#![forbid(unsafe_code)]
//! Machine initialization, rule/step execution loop, typestate matching, and `handle` arms.

use super::expr::eval_expr;
use super::pattern::{Scope, match_field_pats, match_into};
use super::state_sets::SoundnessFault;
use super::{
    Boundary, Env, EvalFlow, EvalOutcome, NormativeLimits, StepFlow, StepResult, Val,
    WasmHookRuntime, World, closed_program, function_world_with_limits, outcome_at, with_mode,
};
use crate::lang::val::{CtorStructVal, CtorVal, StepVal};
use crate::lang::val::ListVal;
use crate::lang::core_ir::CoreMachine;
use crate::lang::core_ir::{
    CoreOrigins, CoreProgram, CoreTape, Expr, FieldPat, HandleArm, Pat, RuleDecl, StatePat, StateTrans, TypeExpr,
    WhereClause,
};
use crate::lang::u256::KayoU256;
use crate::lang::val::ExhaustReason;
use std::collections::BTreeMap;
use std::sync::Arc;

/// [`StepTraceEntry::rule_name`] of the initial state; no rule can have this name.
pub const INIT_RULE_NAME: &str = "kayo::init";

/// One recorded machine state and the transition that produced it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StepTraceEntry {
    /// Position in the trace; the initial state is `0`.
    pub step_index: usize,
    /// Rule that fired, or [`INIT_RULE_NAME`].
    pub rule_name: String,
    /// Rule arguments after coercion to the parameter types; empty for an automatic rule.
    pub inputs: Vec<Val>,
    /// The [`Val::Step`] that evaluation appends to the trace value.
    pub state_after: Val,
    /// Events the rule emitted.
    pub emitted_events: Vec<Val>,
}

/// Why a recorded run ended.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TraceEnd {
    /// Every action completed.
    Ok,
    /// Evaluation refused with this reason.
    Refused(String),
    /// The wall-clock budget ran out.
    Timeout,
    /// Another resource limit was reached.
    Incomplete(String),
    /// Evaluation stopped at [`EvalOutcome::SoundnessFault`].
    SoundnessFault(String),
}

impl From<EvalOutcome> for TraceEnd {
    fn from(outcome: EvalOutcome) -> Self {
        match outcome {
            EvalOutcome::Finished(_) => Self::Ok,
            EvalOutcome::Refused(reason) => Self::Refused(reason),
            EvalOutcome::Incomplete { reason } => match ExhaustReason::classify(&reason) {
                ExhaustReason::Timeout => Self::Timeout,
                ExhaustReason::Fuel | ExhaustReason::Oom => Self::Incomplete(reason),
            },
            EvalOutcome::SoundnessFault { reason } => Self::SoundnessFault(reason),
        }
    }
}

/// One operation on a machine trace, as in `M::init({ .. }).rule(args).resume()`.
#[derive(Debug, Clone)]
pub enum TraceAction<'a> {
    /// Fires the input rule `rule`.
    Invoke {
        /// Input rule name.
        rule: &'a str,
        /// Rule arguments.
        args: Vec<Val>,
    },
    /// Runs to quiescence.
    /// The arms are evaluated without an enclosing scope, so reading a captured variable refuses.
    Resume {
        /// Arms that supply input rules when no automatic rule is enabled.
        handle_arms: &'a [HandleArm],
    },
    /// Runs at most `max_steps` automatic rule steps (returning `Ok` when the step cap is reached).
    ResumeSteps {
        /// Arms that supply input rules when no automatic rule is enabled.
        handle_arms: &'a [HandleArm],
        /// Maximum number of automatic steps to take before pausing cleanly.
        max_steps: u64,
    },
}

/// Side table of a machine run: every completed step and the reason the run ended.
///
/// The recorded rule names and inputs are not part of any [`Val`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineTraceRecorder {
    steps: Vec<StepTraceEntry>,
    end: TraceEnd,
}

impl MachineTraceRecorder {
    /// Runs `actions` on `machine` from `tapes`; a refusal or limit keeps the steps before it.
    ///
    /// `machine` is the name of an instance, or of a generic machine with exactly one instance.
    #[must_use]
    pub fn record(
        program: &CoreProgram,
        machine: &str,
        tapes: BTreeMap<String, Val>,
        actions: &[TraceAction<'_>],
        wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
        limits: NormativeLimits,
    ) -> Self {
        let program = match closed_program(program) {
            Ok(closed) => closed,
            Err(refused) => {
                return Self {
                    steps: Vec::new(),
                    end: refused.into(),
                };
            }
        };
        let mut instances = program.machines.iter().filter(|m| m.source_name() == machine);
        let machine = match (instances.next(), instances.next()) {
            (Some(only), None) => only.name.as_str(),
            _ => machine,
        };
        let mut world = function_world_with_limits(program, wasm_hooks, limits);
        world.mode = 2;
        let mut steps = Vec::new();
        let flow = kayo_par::with_worker_stack(|| {
            record_actions(machine, tapes, actions, &world, &mut steps)
        });
        Self {
            steps,
            end: outcome_at(Boundary::Test, flow).into(),
        }
    }

    /// Constructs a trace recorder from already-recorded steps and termination reason.
    #[must_use]
    pub const fn from_parts(steps: Vec<StepTraceEntry>, end: TraceEnd) -> Self {
        Self { steps, end }
    }

    /// Completed steps, starting with the initial state.
    #[must_use]
    pub fn steps(&self) -> &[StepTraceEntry] {
        &self.steps
    }

    /// Why the run ended.
    #[must_use]
    pub const fn end(&self) -> &TraceEnd {
        &self.end
    }
}

fn record_actions(
    machine: &str,
    mut tapes: BTreeMap<String, Val>,
    actions: &[TraceAction<'_>],
    w: &World<'_>,
    steps: &mut Vec<StepTraceEntry>,
) -> EvalFlow {
    let Some(&m) = w.machines.get(machine) else {
        return EvalFlow::Refused("unknown-machine".to_owned());
    };
    if let Err(flow) = coerce_tapes(m, &mut tapes, w) {
        return flow;
    }
    let mut last = Val::step(StepVal {
        machine: m.name.clone(),
        tapes,
        state: init_machine_state(m, &w.program.machines),
        event: Val::None,
    });
    record_step(
        steps,
        FiredRule {
            name: INIT_RULE_NAME.to_owned(),
            inputs: Vec::new(),
        },
        &last,
    );
    let caller = Env::new();
    for action in actions {
        let Val::Step(step) = &last else {
            return EvalFlow::Refused("invalid-trace-method".to_owned());
        };
        let StepVal { tapes, state, .. } = &**step;
        last = match action {
            TraceAction::Invoke { rule, args } => {
                let mut fired = FiredRule::default();
                match fire_input_rule(m, rule, args.clone(), tapes, state, w, Some(&mut fired)) {
                    StepFlow::Stepped(step) => {
                        let step = step_val(m, step.tapes, step.state, step.event);
                        record_step(steps, fired, &step);
                        step
                    }
                    StepFlow::Stuck => {
                        return EvalFlow::Refused("input-rule-not-enabled".to_owned());
                    }
                    StepFlow::Refused(r) => return EvalFlow::Refused(r),
                    StepFlow::Incomplete(r) => return EvalFlow::Incomplete(r),
                    StepFlow::SoundnessFault(r) => return EvalFlow::SoundnessFault(r),
                }
            }
            TraceAction::Resume { handle_arms } => {
                let rule_world = with_mode(w, 1);
                let site = RunSite {
                    m,
                    handle_arms,
                    caller: &caller,
                    rule_world: &rule_world,
                    w,
                };
                let trace = ListVal::from(vec![last.clone()]);
                match machine_loop(&site, tapes.clone(), state.clone(), trace, Some(steps), None) {
                    EvalFlow::Ok(Val::List(trace)) => match trace.last() {
                        Some(step) => step.clone(),
                        None => return EvalFlow::Refused("invalid-trace-method".to_owned()),
                    },
                    other => return other,
                }
            }
            TraceAction::ResumeSteps {
                handle_arms,
                max_steps,
            } => {
                let rule_world = with_mode(w, 1);
                let site = RunSite {
                    m,
                    handle_arms,
                    caller: &caller,
                    rule_world: &rule_world,
                    w,
                };
                let trace = ListVal::from(vec![last.clone()]);
                match machine_loop(
                    &site,
                    tapes.clone(),
                    state.clone(),
                    trace,
                    Some(steps),
                    Some(*max_steps),
                ) {
                    EvalFlow::Ok(Val::List(trace)) => match trace.last() {
                        Some(step) => step.clone(),
                        None => return EvalFlow::Refused("invalid-trace-method".to_owned()),
                    },
                    other => return other,
                }
            }
        };
    }
    EvalFlow::Ok(last)
}

/// Coerces `v` to the type of the tape `t` of `m` and checks its machine state sets.
pub(super) fn coerced_tape(
    m: &CoreMachine,
    t: &CoreTape,
    v: Val,
    w: &World<'_>,
) -> Result<Val, SoundnessFault> {
    w.coerce_and_check(&t.ty, v, || format!("tape `{}` of `{}`", t.name, m.name))
}

/// Coerces `tapes` to the tape types of `m`; refuses a missing or an unknown tape.
pub(super) fn coerce_tapes(
    m: &CoreMachine,
    tapes: &mut BTreeMap<String, Val>,
    w: &World<'_>,
) -> Result<(), EvalFlow> {
    if tapes.len() != m.tapes.len() || m.tapes.iter().any(|t| !tapes.contains_key(&t.name)) {
        return Err(EvalFlow::Refused("tape-initializer-mismatch".to_owned()));
    }
    for t in &m.tapes {
        if let Some(v) = tapes.remove(&t.name) {
            tapes.insert(t.name.clone(), coerced_tape(m, t, v, w)?);
        }
    }
    Ok(())
}

#[derive(Default)]
struct FiredRule {
    name: String,
    inputs: Vec<Val>,
}

fn record_step(steps: &mut Vec<StepTraceEntry>, fired: FiredRule, state_after: &Val) {
    let emitted_events = match state_after {
        Val::Step(step) => emitted_events(&step.event),
        _ => Vec::new(),
    };
    steps.push(StepTraceEntry {
        step_index: steps.len(),
        rule_name: fired.name,
        inputs: fired.inputs,
        state_after: state_after.clone(),
        emitted_events,
    });
}

pub(super) fn emitted_events(event: &Val) -> Vec<Val> {
    match event {
        Val::Some(event) => vec![(**event).clone()],
        _ => Vec::new(),
    }
}

pub(super) fn step_val(m: &CoreMachine, tapes: BTreeMap<String, Val>, state: Val, event: Val) -> Val {
    Val::step(StepVal {
        machine: m.name.clone(),
        tapes,
        state,
        event,
    })
}

struct RunSite<'a, 'p> {
    m: &'a CoreMachine,
    handle_arms: &'a [HandleArm],
    caller: &'a Env,
    rule_world: &'a World<'p>,
    w: &'a World<'p>,
}

/// Initial state of `m`: the first state of its [`CoreMachine::state_enum`], or `()` when stateless.
pub(super) fn init_machine_state(m: &CoreMachine, machines: &[CoreMachine]) -> Val {
    match m.states.first() {
        Some(v) => Val::ctor(m.state_enum(machines).to_owned(), v.name.clone(), Vec::new()),
        None => Val::Unit,
    }
}

/// Evaluates tape initializers in source order.
///
/// Every non-`Ok` flow propagates unchanged, so a failing `?` completes the enclosing boundary
/// and an exhausted normative limit stays `Incomplete`.
pub(super) fn eval_init_tapes(
    fields: &[(String, Expr)],
    m: &CoreMachine,
    w: &World<'_>,
    env: &mut Env,
) -> Result<BTreeMap<String, Val>, EvalFlow> {
    let mut out = BTreeMap::new();
    for (k, e) in fields {
        let v = match eval_expr(e, w, env) {
            EvalFlow::Ok(val) => val,
            other => return Err(other),
        };
        let coerced = if let Some(t) = m.tapes.iter().find(|t| t.name == *k) {
            coerced_tape(m, t, v, w)?
        } else {
            v
        };
        out.insert(k.clone(), coerced);
    }
    Ok(out)
}

/// The next enabled transition of `m`: an automatic rule, else the first matching `handle` arm.
///
/// `Ok(None)` means `m` is quiescent; `Err` carries a refusal or an incomplete outcome.
pub(super) fn next_machine_step(
    m: &CoreMachine,
    tapes: &BTreeMap<String, Val>,
    cur_st: &Val,
    handle_arms: &[HandleArm],
    caller: &Env,
    rule_world: &World<'_>,
    w: &World<'_>,
) -> Result<Option<Box<StepResult>>, EvalFlow> {
    let site = RunSite {
        m,
        handle_arms,
        caller,
        rule_world,
        w,
    };
    machine_step(&site, tapes, cur_st, None)
}

fn machine_step(
    site: &RunSite<'_, '_>,
    tapes: &BTreeMap<String, Val>,
    cur_st: &Val,
    mut fired: Option<&mut FiredRule>,
) -> Result<Option<Box<StepResult>>, EvalFlow> {
    if let Some(stop) = site.w.charge_work(1) {
        return Err(stop);
    }
    let flow = match fire_auto_rule(site.m, tapes, cur_st, site.rule_world, fired.as_deref_mut()) {
        StepFlow::Stuck if site.handle_arms.is_empty() => return Ok(None),
        StepFlow::Stuck => try_handle_arms(site, tapes, cur_st, fired),
        other => other,
    };
    match flow {
        StepFlow::Stepped(step) => Ok(Some(step)),
        StepFlow::Stuck => Ok(None),
        StepFlow::Refused(r) => Err(EvalFlow::Refused(r)),
        StepFlow::Incomplete(r) => Err(EvalFlow::Incomplete(r)),
        StepFlow::SoundnessFault(r) => Err(EvalFlow::SoundnessFault(r)),
    }
}

/// Runs `m` to quiescence; `caller` is the environment of the `run` site, read by `handle` arms.
///
/// At most `machine_steps` transitions are taken. A run that is quiescent after exactly
/// `machine_steps` transitions is `Ok`; a transition still enabled after that is `Incomplete`.
pub(super) fn run_machine_loop(
    m: &CoreMachine,
    tapes: BTreeMap<String, Val>,
    cur_st: Val,
    handle_arms: &[HandleArm],
    caller: &Env,
    trace: ListVal,
    w: &World<'_>,
) -> EvalFlow {
    let rule_world = with_mode(w, 1);
    let site = RunSite {
        m,
        handle_arms,
        caller,
        rule_world: &rule_world,
        w,
    };
    machine_loop(&site, tapes, cur_st, trace, None, None)
}

fn machine_loop(
    site: &RunSite<'_, '_>,
    mut tapes: BTreeMap<String, Val>,
    mut cur_st: Val,
    mut trace: ListVal,
    mut recorded: Option<&mut Vec<StepTraceEntry>>,
    max_steps: Option<u64>,
) -> EvalFlow {
    let w = site.w;
    let mut prev_rule_id: Option<u32> = None;
    let mut taken: u64 = 0;
    loop {
        if let Some(cap) = max_steps
            && taken >= cap
        {
            return EvalFlow::Ok(Val::List(trace));
        }
        let mut fired = recorded.is_some().then(FiredRule::default);
        let step = match machine_step(site, &tapes, &cur_st, fired.as_mut()) {
            Ok(Some(step)) => step,
            Ok(None) => return EvalFlow::Ok(Val::List(trace)),
            Err(flow) => return flow,
        };
        if taken == w.limits.machine_steps {
            return EvalFlow::Incomplete(w.limits.fuel_exhausted_reason());
        }
        taken += 1;
        if let Some(cur_rid) = step.fired_rule_id {
            if let (Some(prev_rid), Some(rc)) = (prev_rule_id, &w.rich_cov) {
                rc.borrow_mut().record_rule_window(prev_rid, cur_rid);
            }
            prev_rule_id = Some(cur_rid);
        }
        let StepResult {
            tapes: next_tapes,
            state,
            event,
            ..
        } = *step;
        tapes = next_tapes;
        cur_st = state;
        let step = step_val(site.m, tapes.clone(), cur_st.clone(), event);
        if let (Some(steps), Some(fired)) = (recorded.as_deref_mut(), fired) {
            record_step(steps, fired, &step);
        }
        if let Some(stop) = w.charge_bytes(std::mem::size_of::<Val>()) {
            return stop;
        }
        trace.push(step);
    }
}

pub(super) fn pat_quick_matches(pat: &Pat, val: &Val) -> bool {
    match (pat, val) {
        (
            Pat::Wild
            | Pat::Bind(_)
            | Pat::EqVar(_)
            | Pat::Struct { .. }
            | Pat::Bits(_)
            | Pat::BigZ(_)
            | Pat::U256(_),
            _,
        )
        | (Pat::None, Val::None) => true,
        (Pat::At(_, p), v) => pat_quick_matches(p, v),
        (Pat::Or(p1, p2), v) => pat_quick_matches(p1, v) || pat_quick_matches(p2, v),
        (Pat::Bool(b1), Val::Bool(b2)) => b1 == b2,
        (Pat::Int(n), Val::Z(m)) => *m == (*n).into(),
        (Pat::Int(n), Val::Int(_, m)) => n == m,
        (Pat::Int(n), Val::U256(u)) => KayoU256::from_i128(*n) == Some(*u),
        (Pat::Float(crate::lang::core_ir::FloatWidth::F32, bits), Val::F32(x)) => {
            u64::from(x.to_bits()) == *bits
        }
        (Pat::Float(crate::lang::core_ir::FloatWidth::F64, bits), Val::F64(x)) => {
            x.to_bits() == *bits
        }
        (Pat::Str(s1), Val::Str(s2)) => *s1 == **s2,
        (Pat::Some(p), Val::Some(v)) | (Pat::Ok(p), Val::Ok(v)) | (Pat::Err(p), Val::Err(v)) => {
            pat_quick_matches(p, v)
        }
        (Pat::Tuple(p1, p2), Val::Tuple(v1, v2)) => {
            pat_quick_matches(p1, v1) && pat_quick_matches(p2, v2)
        }
        (
            Pat::Ctor {
                enum_name: e1,
                variant: v1,
                args: ps,
                ..
            },
            Val::Ctor(cv),
        ) => {
            let CtorVal { enum_name: e2, variant: v2, args: vs } = &**cv;
            e1 == e2
                && v1 == v2
                && ps.len() == vs.len()
                && ps.iter().zip(vs).all(|(p, v)| pat_quick_matches(p, v))
        }
        (
            Pat::CtorStruct {
                enum_name: e1,
                variant: v1,
                fields: fps,
                ..
            },
            Val::CtorStruct(csv),
        ) => {
            let CtorStructVal { enum_name: e2, variant: v2, fields: map } = &**csv;
            e1 == e2
                && v1 == v2
                && fps.iter().all(|fp| match fp {
                    FieldPat::Rest => true,
                    FieldPat::Named(f, p) => map.get(f).is_some_and(|v| pat_quick_matches(p, v)),
                    FieldPat::Shorthand(f) => map.contains_key(&f.name_hint),
                })
        }
        (Pat::ListEmpty, Val::List(vs)) => vs.is_empty(),
        (Pat::ListSingle(p), Val::List(vs)) => vs.len() == 1 && pat_quick_matches(p, &vs[0]),
        (Pat::ListCons { head, tail, .. }, Val::List(vs)) => {
            !vs.is_empty()
                && pat_quick_matches(head, &vs[0])
                && match tail.as_ref() {
                    Pat::ListEmpty => vs.len() == 1,
                    Pat::ListSingle(p) => vs.len() == 2 && pat_quick_matches(p, &vs[1]),
                    Pat::ListCons { head: h2, .. } => {
                        vs.len() >= 2 && pat_quick_matches(h2, &vs[1])
                    }
                    _ => true,
                }
        }
        _ => false,
    }
}

pub(super) fn try_auto_rules(
    m: &CoreMachine,
    tapes: &BTreeMap<String, Val>,
    cur_st: &Val,
    w: &World<'_>,
) -> StepFlow {
    fire_auto_rule(m, tapes, cur_st, w, None)
}

fn fire_auto_rule(
    m: &CoreMachine,
    tapes: &BTreeMap<String, Val>,
    cur_st: &Val,
    w: &World<'_>,
    fired: Option<&mut FiredRule>,
) -> StepFlow {
    for r in &m.rules {
        if r.has_input_parens || r.input.is_some() {
            continue;
        }
        let quick_ok = r.diffs.iter().all(|d| {
            tapes
                .get(&d.tape)
                .is_some_and(|tv| pat_quick_matches(&d.pat, tv))
        });
        if !quick_ok {
            continue;
        }
        match try_one_rule(m, r, tapes, cur_st, &Env::new(), w) {
            StepFlow::Stuck => {}
            other => {
                if let Some(fired) = fired {
                    fired.name.clone_from(&r.name);
                }
                return other;
            }
        }
    }
    StepFlow::Stuck
}

/// Fires the first `handle` arm whose state pattern matches; its argument sees the captured
/// run-site variables of `caller` and the state-pattern binders.
fn try_handle_arms(
    site: &RunSite<'_, '_>,
    tapes: &BTreeMap<String, Val>,
    cur_st: &Val,
    fired: Option<&mut FiredRule>,
) -> StepFlow {
    let &RunSite { m, caller, w, .. } = site;
    let w2 = with_mode(w, 2);
    for arm in site.handle_arms {
        let mut bind_env = Env::new();
        for x in &arm.captures {
            if let Some(v) = caller.get(x.id) {
                bind_env.insert(x.id, v.clone());
            }
        }
        if match_state_pat(&arm.state_pat, m.state_enum(&w.program.machines), cur_st, &mut bind_env) {
            let arg_v = match eval_expr(&arm.arg, &w2, &mut bind_env) {
                EvalFlow::Ok(v) => v,
                EvalFlow::Refused(r) => return StepFlow::Refused(r),
                EvalFlow::Incomplete(r) => return StepFlow::Incomplete(r),
                EvalFlow::SoundnessFault(r) => return StepFlow::SoundnessFault(r),
                _ => return StepFlow::Refused("handle-arg-eval-error".to_owned()),
            };
            return fire_input_rule(m, &arm.rule_name, vec![arg_v], tapes, cur_st, w, fired);
        }
    }
    StepFlow::Stuck
}

pub(super) fn invoke_input_rule(
    m: &CoreMachine,
    rule_name: &str,
    arg_vals: Vec<Val>,
    tapes: &BTreeMap<String, Val>,
    cur_st: &Val,
    w: &World<'_>,
) -> StepFlow {
    fire_input_rule(m, rule_name, arg_vals, tapes, cur_st, w, None)
}

fn fire_input_rule(
    m: &CoreMachine,
    rule_name: &str,
    arg_vals: Vec<Val>,
    tapes: &BTreeMap<String, Val>,
    cur_st: &Val,
    w: &World<'_>,
    mut fired: Option<&mut FiredRule>,
) -> StepFlow {
    if let Some(EvalFlow::Incomplete(reason)) = w.charge_work(1) {
        return StepFlow::Incomplete(reason);
    }
    let Some(rule) = m
        .rules
        .iter()
        .find(|r| r.name == rule_name && (r.has_input_parens || r.input.is_some()))
    else {
        return StepFlow::Refused("unknown-input-rule".to_owned());
    };
    let mut params: Vec<(&String, &TypeExpr)> = Vec::new();
    if let Some((pname, pty)) = &rule.input {
        params.push((pname, pty));
    }
    for (pname, pty) in &rule.extra_inputs {
        params.push((pname, pty));
    }
    if params.len() != arg_vals.len() {
        return StepFlow::Refused("input-rule-arity-mismatch".to_owned());
    }
    if let Some(fired) = fired.as_deref_mut() {
        fired.name.clone_from(&rule.name);
    }
    let mut init_env = Env::new();
    for ((pname, pty), arg_v) in params.into_iter().zip(arg_vals) {
        let place = || format!("input `{pname}` of `{}::{rule_name}`", m.name);
        let arg = match w.coerce_and_check(pty, arg_v, place) {
            Ok(arg) => arg,
            Err(fault) => return fault.into(),
        };
        if let Some(fired) = fired.as_deref_mut() {
            fired.inputs.push(arg.clone());
        }
        init_env.insert(rule.inputs[pname], arg);
    }
    let rule_world = with_mode(w, 1);
    match try_one_rule(m, rule, tapes, cur_st, &init_env, &rule_world) {
        StepFlow::Stuck => StepFlow::Refused("input-rule-not-enabled".to_owned()),
        other => other,
    }
}

/// Matches a typestate pattern against every live binding of `env`; undoes its bindings on failure.
///
/// `mname` is the machine's [`CoreMachine::state_enum`].
pub(super) fn match_state_pat(sp: &StatePat, mname: &str, cur_st: &Val, env: &mut Env) -> bool {
    let m = env.mark();
    let ok = match (sp, cur_st) {
        (StatePat::Unit(s), Val::Ctor(cv)) => {
            let CtorVal { enum_name: m2, variant: s2, args: vs } = &**cv;
            mname == m2 && s == s2 && vs.is_empty()
        }
        (StatePat::Tuple(s, ps), Val::Ctor(cv))
            if *mname == cv.enum_name && s == &cv.variant && ps.len() == cv.args.len() =>
        {
            let vs = &cv.args;
            ps.iter()
                .zip(vs)
                .all(|(p, v)| match_into(p, v, env, Scope::All, None, None))
        }
        (StatePat::Struct(s, fps), Val::CtorStruct(csv)) if *mname == csv.enum_name && s == &csv.variant => {
            let fm = &csv.fields;
            match_field_pats(fps, fm, env, Scope::All)
        }
        _ => false,
    };
    if !ok {
        env.undo_to(m);
    }
    ok
}

pub(super) fn eval_next_state(
    st: Option<&StateTrans>,
    machine: &CoreMachine,
    cur_st: &Val,
    w: &World<'_>,
    env: &mut Env,
) -> EvalFlow {
    let Some(trans) = st else {
        return EvalFlow::Ok(cur_st.clone());
    };
    eval_state_expr(&trans.to, machine, w, env)
}

pub(super) fn eval_state_expr(
    se: &Expr,
    machine: &CoreMachine,
    w: &World<'_>,
    env: &mut Env,
) -> EvalFlow {
    let state_enum = machine.state_enum(&w.program.machines);
    match se {
        Expr::QualCall {
            op: s, args: None, ..
        } => EvalFlow::Ok(Val::ctor(state_enum, s.clone(), Vec::new())),
        Expr::QualCall {
            op: s,
            args: Some(es),
            ..
        } => {
            let mut vs = Vec::with_capacity(es.len());
            for (e, ty) in es.iter().zip(machine.state_tuple(s)) {
                let v = match eval_expr(e, w, env) {
                    EvalFlow::Ok(v) => v,
                    other => return other,
                };
                match w.coerce_and_check(ty, v, || format!("state `{s}` of `{}`", machine.name)) {
                    Ok(v) => vs.push(v),
                    Err(fault) => return fault.into(),
                }
            }
            EvalFlow::Ok(Val::ctor(state_enum, s.clone(), vs))
        }
        Expr::CtorStruct {
            variant: s, fields, ..
        } => {
            let mut fm = BTreeMap::new();
            for (k, e) in fields {
                match eval_expr(e, w, env) {
                    EvalFlow::Ok(v) => {
                        let Some(field) = machine.state_fields(s).iter().find(|f| f.name == *k)
                        else {
                            return EvalFlow::Refused("unknown-struct-field".into());
                        };
                        let place = || format!("field `{k}` of state `{s}` of `{}`", machine.name);
                        match w.coerce_and_check(&field.ty, v, place) {
                            Ok(v) => fm.insert(k.clone(), v),
                            Err(fault) => return fault.into(),
                        };
                    }
                    other => return other,
                }
            }
            EvalFlow::Ok(Val::ctor_struct(state_enum, s.clone(), fm))
        }
        Expr::If {
            cond,
            then_br: then_st,
            else_br: else_st,
            ..
        } => match eval_expr(cond, w, env) {
            EvalFlow::Ok(Val::Bool(taken)) => {
                if let Some(rc) = &w.rich_cov {
                    rc.borrow_mut().record_if_branch(se, taken);
                }
                eval_state_expr(if taken { then_st } else { else_st }, machine, w, env)
            }
            EvalFlow::Ok(_) => EvalFlow::Refused("if-non-bool".to_owned()),
            other => other,
        },
        Expr::Match {
            scrutinee, arms, ..
        } => {
            let sv = match eval_expr(scrutinee, w, env) {
                EvalFlow::Ok(v) => v,
                other => return other,
            };
            for (arm_idx, (pat, st)) in arms.iter().enumerate() {
                let m = env.mark();
                let scope = Scope::fresh(env);
                if match_into(pat, &sv, env, scope, None, None) {
                    if let Some(rc) = &w.rich_cov {
                        rc.borrow_mut().record_match_arm(se, arm_idx);
                    }
                    let res = eval_state_expr(st, machine, w, env);
                    env.undo_to(m);
                    return res;
                }
            }
            EvalFlow::Refused("non-exhaustive-match".to_owned())
        }
        _ => unreachable!("invalid state expression"),
    }
}

struct RuleFrameGuard<'a> {
    cov: Option<&'a std::rc::Rc<std::cell::RefCell<crate::lang::coverage::RichCoverageCollector>>>,
    rid: Option<u32>,
    committed: bool,
}

impl RuleFrameGuard<'_> {
    fn commit(mut self) -> Option<u32> {
        self.committed = true;
        if let Some(rc) = self.cov {
            rc.borrow_mut().commit_rule(self.rid)
        } else {
            None
        }
    }
}

impl Drop for RuleFrameGuard<'_> {
    fn drop(&mut self) {
        if !self.committed
            && let Some(rc) = self.cov
        {
            rc.borrow_mut().abort_rule(self.rid);
        }
    }
}

fn pool_machine_name<'a>(ty: &'a TypeExpr, origins: &'a CoreOrigins) -> Option<&'a str> {
    match ty {
        TypeExpr::Pool(inner) => match inner.unrestricted() {
            TypeExpr::Named(m, _) => Some(m.as_str()),
            _ => None,
        },
        TypeExpr::Map(_, val_ty) => match val_ty.as_ref() {
            TypeExpr::Named(s, _) => origins.machine_of_states(s),
            _ => None,
        },
        _ => None,
    }
}

#[expect(clippy::too_many_lines, reason = "atomic rule match, where-clause, state/tape commit, and Pool coverage")]
pub(super) fn try_one_rule(
    machine: &CoreMachine,
    rule: &RuleDecl,
    tapes: &BTreeMap<String, Val>,
    cur_st: &Val,
    init_env: &Env,
    world: &World<'_>,
) -> StepFlow {
    let mut env = Env::new();
    for (n, v) in tapes {
        if let Some(id) = rule.inputs.get(n) {
            env.insert(*id, v.clone());
        }
    }

    // 0. Match typestate `From`
    if let Some(st) = &rule.state_trans
        && !match_state_pat(&st.from, machine.state_enum(&world.program.machines), cur_st, &mut env)
    {
        return StepFlow::Stuck;
    }

    // 1. Match all tape `before` patterns simultaneously
    for diff in &rule.diffs {
        let Some(tv) = tapes.get(&diff.tape) else {
            return StepFlow::Stuck;
        };
        if !match_into(&diff.pat, tv, &mut env, Scope::All, None, None) {
            return StepFlow::Stuck;
        }
    }

    // Begin rollback-pure rule coverage frame ONLY after state + tape patterns matched.
    let frame_rid = world
        .rich_cov
        .as_ref()
        .and_then(|rc| {
            let mut cov = rc.borrow_mut();
            let rid = cov.begin_rule_match(&machine.name, &rule.name);
            cov.index_rule(rid, &machine.name, rule);
            rid
        });
    let frame_guard = RuleFrameGuard {
        cov: world.rich_cov.as_ref(),
        rid: frame_rid,
        committed: false,
    };

    env.absorb(init_env);
    // 2. Evaluate all `where` clauses atomically
    let mut emitted = Val::None;
    for (wi, wc) in rule.where_clauses.iter().enumerate() {
        match wc {
            WhereClause::Requires(cond) => {
                let gid = if rule.else_of.is_none() {
                    world.rich_cov.as_ref().and_then(|rc| {
                        rc.borrow()
                            .guard_id(&format!("rule::{}::{}#{wi}", machine.name, rule.name))
                    })
                } else {
                    None
                };
                match super::expr::eval_guard_with_mcdc(cond, world, &mut env, gid) {
                    EvalFlow::Ok(Val::Bool(true)) => {}
                    EvalFlow::Ok(Val::Bool(false)) | EvalFlow::PropNone => return StepFlow::Stuck,
                    EvalFlow::Refused(reason) => return StepFlow::Refused(reason),
                    EvalFlow::Incomplete(reason) => return StepFlow::Incomplete(reason),
                    EvalFlow::SoundnessFault(reason) => return StepFlow::SoundnessFault(reason),
                    _ => return StepFlow::Refused("requires-non-bool".to_owned()),
                }
            }
            WhereClause::Let(pat, expr) => match eval_expr(expr, world, &mut env) {
                EvalFlow::Ok(val) => {
                    let scope = Scope::fresh(&env);
                    if !match_into(pat, &val, &mut env, scope, None, None) {
                        return StepFlow::Stuck;
                    }
                }
                EvalFlow::PropNone => return StepFlow::Stuck,
                EvalFlow::Refused(reason) => return StepFlow::Refused(reason),
                EvalFlow::Incomplete(reason) => return StepFlow::Incomplete(reason),
                EvalFlow::SoundnessFault(reason) => return StepFlow::SoundnessFault(reason),
                EvalFlow::PropErr(_) => return StepFlow::Refused("where-let-error".to_owned()),
            },
            WhereClause::Emit(ev_expr) => match eval_expr(ev_expr, world, &mut env) {
                EvalFlow::Ok(val) => {
                    let place = || format!("event of `{}::{}`", machine.name, rule.name);
                    let val = match &machine.emits {
                        Some(ty) => match world.coerce_and_check(ty, val, place) {
                            Ok(val) => val,
                            Err(fault) => return fault.into(),
                        },
                        None => val,
                    };
                    emitted = Val::Some(Box::new(val));
                }
                EvalFlow::PropNone => return StepFlow::Stuck,
                EvalFlow::Refused(reason) => return StepFlow::Refused(reason),
                EvalFlow::Incomplete(reason) => return StepFlow::Incomplete(reason),
                EvalFlow::SoundnessFault(reason) => return StepFlow::SoundnessFault(reason),
                EvalFlow::PropErr(_) => return StepFlow::Refused("emit-eval-error".to_owned()),
            },
        }
    }

    // 3. Evaluate target state + ALL `after` RHS expressions against the SAME pre-step env!
    let next_st = match eval_next_state(rule.state_trans.as_ref(), machine, cur_st, world, &mut env)
    {
        EvalFlow::Ok(s) => s,
        EvalFlow::PropNone => return StepFlow::Stuck,
        EvalFlow::Refused(reason) => return StepFlow::Refused(reason),
        EvalFlow::Incomplete(reason) => return StepFlow::Incomplete(reason),
        EvalFlow::SoundnessFault(reason) => return StepFlow::SoundnessFault(reason),
        EvalFlow::PropErr(_) => return StepFlow::Refused("state-eval-error".to_owned()),
    };

    let mut next_tapes = tapes.clone();
    for diff in &rule.diffs {
        if let Some(after) = &diff.after {
            match eval_expr(after, world, &mut env) {
                EvalFlow::Ok(val) => {
                    let coerced =
                        if let Some(t) = machine.tapes.iter().find(|t| t.name == diff.tape) {
                            match coerced_tape(machine, t, val, world) {
                                Ok(v) => v,
                                Err(fault) => return fault.into(),
                            }
                        } else {
                            val
                        };
                    next_tapes.insert(diff.tape.clone(), coerced);
                }
                EvalFlow::PropNone => return StepFlow::Stuck,
                EvalFlow::Refused(reason) => return StepFlow::Refused(reason),
                EvalFlow::Incomplete(reason) => return StepFlow::Incomplete(reason),
                EvalFlow::SoundnessFault(reason) => return StepFlow::SoundnessFault(reason),
                EvalFlow::PropErr(_) => return StepFlow::Refused("after-eval-error".to_owned()),
            }
        }
    }

    let mut returned = None;
    if let Some(ret) = &rule.ret_expr {
        match eval_expr(ret, world, &mut env) {
            EvalFlow::Ok(v) => {
                let place = || format!("result of `{}::{}`", machine.name, rule.name);
                returned = Some(match &rule.ret_ty {
                    Some(ty) => match world.coerce_and_check(ty, v, place) {
                        Ok(v) => v,
                        Err(fault) => return fault.into(),
                    },
                    None => v,
                });
            }
            EvalFlow::PropNone => return StepFlow::Stuck,
            EvalFlow::Refused(reason) => return StepFlow::Refused(reason),
            EvalFlow::Incomplete(reason) => return StepFlow::Incomplete(reason),
            EvalFlow::SoundnessFault(reason) => return StepFlow::SoundnessFault(reason),
            EvalFlow::PropErr(_) => return StepFlow::Refused("ret-eval-error".to_owned()),
        }
    }

    *world
        .rule_hits
        .borrow_mut()
        .entry(format!("{}::{}", machine.name, rule.name))
        .or_default() += 1;
    let fired_rule_id = frame_guard.commit();
    if let Some(rc) = &world.rich_cov {
        let mut cov = rc.borrow_mut();
        for t in &machine.tapes {
            if let Some(pm) = pool_machine_name(&t.ty, &world.program.origins)
                && let (Some(Val::Map(pre_m)), Some(Val::Map(post_m))) =
                    (tapes.get(&t.name), next_tapes.get(&t.name))
            {
                let pre_len = pre_m.len();
                let post_len = post_m.len();
                for len in [pre_len, post_len] {
                    match len {
                        0 => cov.record_pool_event(pm, "size_0"),
                        1 => cov.record_pool_event(pm, "size_1"),
                        _ => cov.record_pool_event(pm, "size_ge2"),
                    }
                }
                if pre_len >= 2 && post_len > 0 && post_len < pre_len {
                    let removed = pre_m.keys().filter(|k| !post_m.contains_key(*k)).count();
                    let changed = pre_m
                        .iter()
                        .filter(|(k, v)| post_m.get(*k).is_some_and(|pv| pv != *v))
                        .count();
                    if removed > 0 && changed > 0 {
                        cov.record_pool_event(pm, "mixed_fate");
                    }
                }
            }
        }
    }
    StepFlow::Stepped(Box::new(StepResult {
        tapes: next_tapes,
        state: next_st,
        event: emitted,
        fired_rule_id,
        fired_rule_name: Some(rule.name.clone()),
        returned,
    }))
}

#[cfg(test)]
mod tests {
    use super::super::eval_program_all_tests;
    use super::*;
    use crate::lang::core_ir::IntWidth;

    #[test]
    fn rule_head_name_shared_by_state_and_tape_is_an_equality_constraint() {
        let core = crate::lang::elaborate_spec(
            "machine M {
                 tapes { x: U8, }
                 states { Start, Ready { v: U8 }, terminal Done, }
                 rule begin(): Start -> Ready { v: 7 } { x: n => n, }
                 rule set(): Ready { v } -> Done { x: v => 1, }
             }
             test hit { M::init({ x: 7 }).begin().set().last.tapes.x }
             test miss { M::init({ x: 3 }).begin().set().last.tapes.x }",
        )
        .expect("valid spec");
        let got: Vec<_> = eval_program_all_tests(&core)
            .into_iter()
            .map(|(_, o)| o)
            .collect();
        assert_eq!(got.len(), 2);
        assert_eq!(got[0], EvalOutcome::Finished(Val::Int(IntWidth::U8, 1)));
        assert!(
            matches!(&got[1], EvalOutcome::Refused(r) if r.contains("not-enabled")),
            "{:?}",
            got[1]
        );
    }

    #[test]
    fn rule_ret_expr_is_evaluated_and_its_refusal_refuses_the_rule() {
        let core = crate::lang::elaborate_spec(
            "machine M {
                 tapes { x: U8, d: U8, }
                 rule get() -> U8 { x: n, d: k, } where { n + k }
                 rule peek() -> U8 { x: n, } where { List::get([n], 1)? }
             }
             test ok { M::init({ x: 1, d: 2 }).get().last.tapes.x }
             test overflow { M::init({ x: 200, d: 100 }).get() }
             test stuck { M::init({ x: 1, d: 2 }).peek() }",
        )
        .expect("valid spec");
        let got: Vec<_> = eval_program_all_tests(&core)
            .into_iter()
            .map(|(_, o)| o)
            .collect();
        assert_eq!(got.len(), 3);
        assert_eq!(got[0], EvalOutcome::Finished(Val::Int(IntWidth::U8, 1)));
        assert!(
            matches!(&got[1], EvalOutcome::Refused(r) if r.contains("int-overflow")),
            "{:?}",
            got[1]
        );
        assert!(
            matches!(&got[2], EvalOutcome::Refused(r) if r.contains("not-enabled")),
            "{:?}",
            got[2]
        );
    }

    #[test]
    fn rule_bodies_record_local_branches_and_primitive_outcomes() {
        let core = core(
            "machine M {
                 tapes { x: U8, }
                 states { Idle, Busy, }
                 rule step(d: U8): Idle -> if d > 1 { Busy } else { Idle } {
                     x: n => match d { 0 => n / d, _ => n % d, },
                 }
             }
             test ok { M::init({ x: 7 }).step(2).last.tapes.x }
             test low { M::init({ x: 7 }).step(1).last.tapes.x }
             test trap { M::init({ x: 7 }).step(0).last.tapes.x }",
        );
        let records: std::collections::BTreeSet<String> =
            crate::lang::coverage::branch_records(&core)
                .into_iter()
                .map(|b| b.id)
                .collect();
        let schema = Arc::new(crate::lang::coverage::CoverageSchema::from_program(&core));
        let want: [&[&str]; 3] = [
            &["arm::rule::M::step#0::1", "if::rule::M::step#1::then", "prim::rule::M::step#1::rem::ok"],
            &["arm::rule::M::step#0::1", "if::rule::M::step#1::else", "prim::rule::M::step#1::rem::ok"],
            &["arm::rule::M::step#0::0", "if::rule::M::step#1::else", "prim::rule::M::step#0::div::trap"],
        ];
        for (test, want) in core.tests.iter().zip(want) {
            let (_, cov) = super::super::eval_test_with_shared_schema(
                &core,
                test,
                &schema,
                &BTreeMap::new(),
            );
            let hits: Vec<&str> = cov.branch_hits.keys().map(String::as_str).collect();
            assert_eq!(hits, want, "{}", test.name);
            assert!(hits.iter().all(|id| records.contains(*id)));
        }
    }

    const COUNTER: &str = "machine M emits U8 {
             tapes { x: U8, }
             states { Idle, Busy { n: U8 }, }
             rule add(k: U8): Idle -> Busy { n: k } { x: v => v + k, } where { emit v; }
             rule finish: Busy { n } -> Idle { x: v => v, }
         }";

    fn core(source: &str) -> CoreProgram {
        crate::lang::elaborate_spec(source).expect("valid spec")
    }

    fn u8_val(n: i128) -> Val {
        Val::Int(IntWidth::U8, n)
    }

    fn record(
        program: &CoreProgram,
        x: i128,
        actions: &[TraceAction<'_>],
        limits: NormativeLimits,
    ) -> MachineTraceRecorder {
        MachineTraceRecorder::record(
            program,
            "M",
            BTreeMap::from([("x".to_owned(), u8_val(x))]),
            actions,
            &BTreeMap::new(),
            limits,
        )
    }

    fn add(k: i128) -> TraceAction<'static> {
        TraceAction::Invoke {
            rule: "add",
            args: vec![Val::Z(k.into())],
        }
    }

    const RESUME: TraceAction<'static> = TraceAction::Resume { handle_arms: &[] };

    fn rule_names(trace: &MachineTraceRecorder) -> Vec<&str> {
        trace.steps().iter().map(|s| s.rule_name.as_str()).collect()
    }

    #[test]
    fn machine_trace_records_rules_inputs_and_events_beside_the_evaluated_trace() {
        let program = core(&format!(
            "{COUNTER} test t {{ M::init({{ x: 1 }}).add(2).resume().add(3).resume() }}"
        ));
        let trace = record(
            &program,
            1,
            &[add(2), RESUME, add(3), RESUME],
            NormativeLimits::DEFAULT,
        );
        assert_eq!(trace.end(), &TraceEnd::Ok);
        assert_eq!(
            rule_names(&trace),
            [INIT_RULE_NAME, "add", "finish", "add", "finish"]
        );
        assert!(trace.steps().iter().enumerate().all(|(i, s)| s.step_index == i));
        assert_eq!(trace.steps()[1].inputs, [u8_val(2)]);
        assert_eq!(trace.steps()[1].emitted_events, [u8_val(1)]);
        assert_eq!(trace.steps()[2].inputs, []);
        assert_eq!(trace.steps()[2].emitted_events, []);

        let recorded: Vec<Val> = trace.steps().iter().map(|s| s.state_after.clone()).collect();
        let (_, evaluated) = eval_program_all_tests(&program).remove(0);
        assert_eq!(evaluated, EvalOutcome::Finished(Val::List(recorded.into())));
    }

    #[test]
    fn machine_trace_keeps_the_steps_before_a_refusal() {
        let program = core(COUNTER);
        let trace = record(
            &program,
            250,
            &[add(5), RESUME, add(1), RESUME],
            NormativeLimits::DEFAULT,
        );
        assert_eq!(rule_names(&trace), [INIT_RULE_NAME, "add", "finish"]);
        assert!(
            matches!(trace.end(), TraceEnd::Refused(r) if r.contains("int-overflow")),
            "{:?}",
            trace.end()
        );

        let disabled = record(&program, 0, &[add(1), add(1)], NormativeLimits::DEFAULT);
        assert_eq!(rule_names(&disabled), [INIT_RULE_NAME, "add"]);
        assert_eq!(
            disabled.end(),
            &TraceEnd::Refused("input-rule-not-enabled".to_owned())
        );
    }

    #[test]
    fn machine_trace_keeps_the_steps_before_a_limit_or_a_refusal_inside_one_run() {
        let program = core(
            "machine M { tapes { x: U8, } rule tick { x: v => v + 1, } }",
        );
        let limits = NormativeLimits {
            machine_steps: 3,
            ..NormativeLimits::DEFAULT
        };
        let limited = record(&program, 0, &[RESUME], limits);
        assert_eq!(rule_names(&limited), [INIT_RULE_NAME, "tick", "tick", "tick"]);
        assert_eq!(
            limited.end(),
            &TraceEnd::Incomplete(limits.fuel_exhausted_reason())
        );

        let refused = record(&program, 253, &[RESUME], NormativeLimits::DEFAULT);
        assert_eq!(rule_names(&refused), [INIT_RULE_NAME, "tick", "tick"]);
        assert!(matches!(refused.end(), TraceEnd::Refused(_)), "{:?}", refused.end());
    }

    #[test]
    fn machine_trace_records_the_inputs_of_handle_arms() {
        let program = core(
            "machine M {
                 tapes { x: U8, }
                 states { Ask, terminal Done, }
                 rule start(k: U8): Ask -> Done { x: v => k, }
             }
             test t { M::run({ x: 0 }) handle { Ask => start(7), } }",
        );
        let Expr::MachineRun { handle_arms, .. } = &program.tests[0].body else {
            panic!("expected a machine run: {:?}", program.tests[0].body);
        };
        let trace = record(
            &program,
            0,
            &[TraceAction::Resume { handle_arms }],
            NormativeLimits::DEFAULT,
        );
        assert_eq!(rule_names(&trace), [INIT_RULE_NAME, "start"]);
        assert_eq!(trace.steps()[1].inputs, [u8_val(7)]);
    }

    #[test]
    fn machine_trace_refuses_a_wrong_machine_or_tape_set() {
        let program = core(COUNTER);
        for (machine, tapes, reason) in [
            ("Absent", BTreeMap::new(), "unknown-machine"),
            ("M", BTreeMap::new(), "tape-initializer-mismatch"),
            (
                "M",
                BTreeMap::from([("y".to_owned(), u8_val(0))]),
                "tape-initializer-mismatch",
            ),
        ] {
            let trace = MachineTraceRecorder::record(
                &program,
                machine,
                tapes,
                &[],
                &BTreeMap::new(),
                NormativeLimits::DEFAULT,
            );
            assert_eq!(trace.steps(), []);
            assert_eq!(trace.end(), &TraceEnd::Refused(reason.to_owned()));
        }
    }

    #[test]
    fn machine_trace_end_separates_timeout_from_other_limits() {
        let end = |reason: &str| {
            TraceEnd::from(EvalOutcome::Incomplete {
                reason: reason.to_owned(),
            })
        };
        assert_eq!(end("timeout"), TraceEnd::Timeout);
        assert_eq!(
            end("fuel-exhausted:3"),
            TraceEnd::Incomplete("fuel-exhausted:3".to_owned())
        );
    }
}
