#![forbid(unsafe_code)]
//! Checkpoint and restore of a machine run, for fault-injection tests of `CoreEval` only.
//!
//! No `.kayo` program can observe a checkpoint: `run` and `resume` do not use this module, so
//! their semantics stay the same in every implementation.

use super::expr::eval_expr;
use super::machine::{
    coerce_tapes, emitted_events, eval_init_tapes, init_machine_state, invoke_input_rule,
    next_machine_step, step_val,
};
use super::pattern::{Scope, match_into};
use super::{
    Boundary, Budget, Env, EvalFlow, EvalOutcome, HookScope, NormativeLimits, PreparedProgram,
    StepFlow, StepResult, Val, WasmHookRuntime, World, closed_program, eval_hook_binds,
    function_world_with_limits, outcome_at, with_hooks, with_mode,
};
use crate::lang::core_ir::{CoreMachine, CoreProgram, Expr, HandleArm, TestDecl};
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;
use std::sync::Arc;

/// Refusal of a test that does not run a machine in a `let` or as its result.
pub const NO_MACHINE_RUN: &str = "checkpoint-needs-machine-run";

/// Refusal of a test outside a program that evaluation has to close first.
pub const NO_PROGRAM_TEST: &str = "checkpoint-needs-program-test";

/// Result of one [`MachineSession::step`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SessionStep {
    /// A rule fired; holds the [`Val::Step`] that evaluation appends to the trace.
    Stepped(Val),
    /// No rule and no `handle` arm is enabled.
    Quiescent,
    /// The run was refused or reached a limit.
    Stopped(EvalOutcome),
}

/// A transition taken by [`MachineSession::fire`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FiredStep {
    /// The [`Val::Step`] that evaluation appends to the trace.
    pub state_after: Val,
    /// Events the rule emitted.
    pub events: Vec<Val>,
    /// Value of the rule's return expression, which no trace holds.
    pub returned: Option<Val>,
    /// Name of the rule that fired.
    pub fired_rule_name: Option<String>,
}

/// Remaining steps of a run and its counters at the end.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RunSuffix {
    /// Steps taken, in order.
    pub steps: Vec<Val>,
    /// [`SessionStep::Quiescent`] or [`SessionStep::Stopped`].
    pub end: SessionStep,
    /// Transitions taken since the initial state.
    pub step_count: u64,
    /// Call fuel left: function calls and `List::fold` elements before `call-fuel-exhausted`.
    pub remaining_call_fuel: u64,
}

/// A machine run that is advanced one transition at a time.
///
/// Sessions can carry `with` hook bindings or pre-positioned [`WasmHookRuntime`] instances
/// supplied via [`Self::init_with_hooks`], [`Self::from_state_with_hooks`], or
/// [`Self::restore_with_hooks`].
pub struct MachineSession<'p> {
    machine: &'p CoreMachine,
    handle_arms: &'p [HandleArm],
    caller: Env,
    world: World<'p>,
    tapes: BTreeMap<String, Val>,
    state: Val,
    step_count: u64,
    /// Transitions of the current run to quiescence, which `machine_steps` limits.
    run_steps: u64,
    /// Coverage ID of the last rule of the current run.
    prev_rule: Option<u32>,
    /// Name of the most recently fired rule.
    last_fired_rule_name: Option<String>,
    end: Option<SessionStep>,
}

/// Progress of a [`MachineSession`] that does not borrow its program.
///
/// Holds everything that decides later outcomes and fuel use, but no hit counts, coverage, or
/// host-side [`Budget`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SavedSession {
    tapes: BTreeMap<String, Val>,
    state: Val,
    step_count: u64,
    run_steps: u64,
    call_fuel: u64,
    consts: Vec<Option<Val>>,
    end: Option<SessionStep>,
    hook_cursors: BTreeMap<String, usize>,
}

impl SavedSession {
    /// Constructs a [`SavedSession`] from its constituent fields.
    #[must_use]
    #[expect(clippy::too_many_arguments, reason = "full pure-Rust SavedSession constructor")]
    pub const fn from_parts(
        tapes: BTreeMap<String, Val>,
        state: Val,
        step_count: u64,
        run_steps: u64,
        call_fuel: u64,
        consts: Vec<Option<Val>>,
        end: Option<SessionStep>,
        hook_cursors: BTreeMap<String, usize>,
    ) -> Self {
        Self {
            tapes,
            state,
            step_count,
            run_steps,
            call_fuel,
            consts,
            end,
            hook_cursors,
        }
    }

    /// Attaches per-hook cursor positions to this saved session.
    #[must_use]
    pub fn with_hook_cursors(mut self, hook_cursors: BTreeMap<String, usize>) -> Self {
        self.hook_cursors = hook_cursors;
        self
    }

    /// Saved tape values.
    #[must_use]
    pub const fn tapes(&self) -> &BTreeMap<String, Val> {
        &self.tapes
    }

    /// Saved machine state.
    #[must_use]
    pub const fn state(&self) -> &Val {
        &self.state
    }

    /// Transitions taken since the initial state.
    #[must_use]
    pub const fn step_count(&self) -> u64 {
        self.step_count
    }

    /// Transitions taken in the current run to quiescence.
    #[must_use]
    pub const fn run_steps(&self) -> u64 {
        self.run_steps
    }

    /// Remaining call fuel.
    #[must_use]
    pub const fn call_fuel(&self) -> u64 {
        self.call_fuel
    }

    /// Memoized top-level constant slots.
    #[must_use]
    pub fn consts(&self) -> &[Option<Val>] {
        &self.consts
    }

    /// Terminal session state, if the run has ended.
    #[must_use]
    pub const fn end(&self) -> Option<&SessionStep> {
        self.end.as_ref()
    }

    /// Saved per-hook replay cursor positions keyed by hook namespace.
    #[must_use]
    pub const fn hook_cursors(&self) -> &BTreeMap<String, usize> {
        &self.hook_cursors
    }
}

impl<'p> MachineSession<'p> {
    /// Evaluates `test` up to the initial state of its first machine run.
    ///
    /// The run must be the value of a top-level `let` or the result of the test, with optional
    /// field accesses on it.
    ///
    /// # Errors
    ///
    /// Returns the outcome of the test when it ends before the initial state, or a refusal with
    /// [`NO_MACHINE_RUN`], or with [`NO_PROGRAM_TEST`] when `program` is not closed and `test` is
    /// not one of its tests.
    pub fn start(
        program: &'p CoreProgram,
        test: &'p TestDecl,
        limits: NormativeLimits,
    ) -> Result<Self, EvalOutcome> {
        let closed = closed_program(program)?;
        let (program, test) = if std::ptr::eq(closed, program) {
            (program, test)
        } else {
            let own = program.tests.iter().position(|t| t == test);
            let test = own.and_then(|i| closed.tests.get(i));
            let test = test.ok_or_else(|| EvalOutcome::Refused(NO_PROGRAM_TEST.to_owned()))?;
            (closed, test)
        };
        kayo_par::with_worker_stack(|| start_session(program, test, limits))
            .map_err(|flow| outcome_at(Boundary::Test, flow))
    }

    /// Session of `machine` in its initial state, like `M::init(tapes)` in a `test`.
    ///
    /// # Errors
    ///
    /// Refuses an unknown machine, and tapes that are not exactly those of the machine.
    pub fn init(
        program: &'p PreparedProgram<'p>,
        machine: &str,
        tapes: BTreeMap<String, Val>,
        limits: NormativeLimits,
    ) -> Result<Self, EvalOutcome> {
        Self::init_with_hooks(program, machine, tapes, BTreeMap::new(), limits)
    }

    /// Session of `machine` in its initial state with pre-positioned Wasm hook runtimes.
    ///
    /// # Errors
    ///
    /// Refuses an unknown machine, and tapes that are not exactly those of the machine.
    pub fn init_with_hooks(
        program: &'p PreparedProgram<'p>,
        machine: &str,
        tapes: BTreeMap<String, Val>,
        wasm_hooks: BTreeMap<String, Arc<WasmHookRuntime>>,
        limits: NormativeLimits,
    ) -> Result<Self, EvalOutcome> {
        program.check_closed()?;
        session_at(program, machine, tapes, None, wasm_hooks, limits)
            .map_err(|flow| outcome_at(Boundary::Test, flow))
    }

    /// Session of `machine` in `state`, with every counter of a fresh evaluation.
    ///
    /// # Errors
    ///
    /// Like [`Self::init`]; also refuses a `state` that is not a typestate of the machine.
    pub fn from_state(
        program: &'p PreparedProgram<'p>,
        machine: &str,
        tapes: BTreeMap<String, Val>,
        state: Val,
        limits: NormativeLimits,
    ) -> Result<Self, EvalOutcome> {
        Self::from_state_with_hooks(program, machine, tapes, state, BTreeMap::new(), limits)
    }

    /// Session of `machine` in `state` with pre-positioned Wasm hook runtimes.
    ///
    /// # Errors
    ///
    /// Like [`Self::init_with_hooks`]; also refuses a `state` that is not a typestate of the
    /// machine.
    pub fn from_state_with_hooks(
        program: &'p PreparedProgram<'p>,
        machine: &str,
        tapes: BTreeMap<String, Val>,
        state: Val,
        wasm_hooks: BTreeMap<String, Arc<WasmHookRuntime>>,
        limits: NormativeLimits,
    ) -> Result<Self, EvalOutcome> {
        program.check_closed()?;
        session_at(program, machine, tapes, Some(state), wasm_hooks, limits)
            .map_err(|flow| outcome_at(Boundary::Test, flow))
    }

    /// Attaches a host-side [`Budget`] to this session (excluded from [`SavedSession`]).
    #[must_use]
    pub fn with_budget(mut self, budget: Arc<Budget>) -> Self {
        self.world.set_budget(budget);
        self
    }

    /// Progress of a session whose last call completed.
    #[must_use]
    pub fn save(&self) -> SavedSession {
        SavedSession {
            tapes: self.tapes.clone(),
            state: self.state.clone(),
            step_count: self.step_count,
            run_steps: self.run_steps,
            call_fuel: self.remaining_call_fuel(),
            consts: self.world.const_slots.iter().map(|c| c.get().cloned()).collect(),
            end: self.end.clone(),
            hook_cursors: BTreeMap::new(),
        }
    }

    /// Continues `saved`, which a session of the same program, machine and limits gave.
    ///
    /// # Errors
    ///
    /// Like [`Self::from_state`].
    pub fn restore(
        program: &'p PreparedProgram<'p>,
        machine: &str,
        saved: &SavedSession,
        limits: NormativeLimits,
    ) -> Result<Self, EvalOutcome> {
        Self::restore_with_hooks(program, machine, saved, BTreeMap::new(), limits)
    }

    /// Continues `saved` with pre-positioned Wasm hook runtimes.
    ///
    /// # Errors
    ///
    /// Like [`Self::from_state_with_hooks`]; also refuses `saved` when [`SavedSession::end`] is
    /// [`SessionStep::Stepped`].
    pub fn restore_with_hooks(
        program: &'p PreparedProgram<'p>,
        machine: &str,
        saved: &SavedSession,
        wasm_hooks: BTreeMap<String, Arc<WasmHookRuntime>>,
        limits: NormativeLimits,
    ) -> Result<Self, EvalOutcome> {
        if matches!(saved.end, Some(SessionStep::Stepped(_))) {
            return Err(outcome_at(
                Boundary::Test,
                EvalFlow::Refused("invalid-saved-session-end".to_owned()),
            ));
        }
        let (tapes, state) = (saved.tapes.clone(), saved.state.clone());
        let mut session =
            Self::from_state_with_hooks(program, machine, tapes, state, wasm_hooks, limits)?;
        session.step_count = saved.step_count;
        session.run_steps = saved.run_steps;
        session.end.clone_from(&saved.end);
        session.world.call_fuel.set(saved.call_fuel);
        for (slot, value) in session.world.const_slots.iter().zip(&saved.consts) {
            if let Some(value) = value {
                let _ = slot.set(value.clone());
            }
        }
        Ok(session)
    }

    /// Fires the input rule `rule`, like `trace.rule(args)` in a `test`.
    ///
    /// A failed call uses call fuel and ends the session; [`Self::try_fire`] keeps the session.
    ///
    /// # Errors
    ///
    /// Returns the outcome that the call gives the enclosing `test`.
    pub fn fire(&mut self, rule: &str, args: Vec<Val>) -> Result<FiredStep, EvalOutcome> {
        if let Some(SessionStep::Stopped(outcome)) = &self.end {
            return Err(outcome.clone());
        }
        let flow = kayo_par::with_worker_stack(|| {
            invoke_input_rule(self.machine, rule, args, &self.tapes, &self.state, &self.world)
        });
        let flow = match flow {
            StepFlow::Stepped(step) => {
                self.begin_run();
                self.world.last_node_id.set(None);
                let events = emitted_events(&step.event);
                let returned = step.returned.clone();
                let fired_rule_name = step.fired_rule_name.clone();
                return Ok(FiredStep {
                    state_after: self.advance(*step),
                    events,
                    returned,
                    fired_rule_name,
                });
            }
            StepFlow::Stuck => EvalFlow::Refused("input-rule-not-enabled".to_owned()),
            StepFlow::Refused(reason) => EvalFlow::Refused(reason),
            StepFlow::Incomplete(reason) => EvalFlow::Incomplete(reason),
            StepFlow::SoundnessFault(reason) => EvalFlow::SoundnessFault(reason),
        };
        let outcome = outcome_at(Boundary::Test, flow);
        self.end = Some(SessionStep::Stopped(outcome.clone()));
        Err(outcome)
    }

    /// Fires `rule` on a fork, which replaces the session only when the rule completes.
    ///
    /// The session therefore always equals a fresh replay of the completed calls alone: a failed
    /// call leaves no used fuel, evaluated constant, hit count or coverage behind.
    ///
    /// # Errors
    ///
    /// Like [`Self::fire`].
    pub fn try_fire(&mut self, rule: &str, args: Vec<Val>) -> Result<FiredStep, EvalOutcome> {
        let mut probe = self.fork();
        let fired = probe.fire(rule, args)?;
        *self = probe;
        Ok(fired)
    }

    /// Runs to quiescence, like `trace.resume()` in a `test`; returns the steps taken and the end.
    pub fn resume(&mut self) -> (Vec<Val>, SessionStep) {
        self.begin_run();
        let mut steps = Vec::new();
        loop {
            match self.step() {
                SessionStep::Stepped(step) => steps.push(step),
                end => {
                    self.world.last_node_id.set(None);
                    return (steps, end);
                }
            }
        }
    }

    /// Resets what a run to quiescence counts for itself.
    fn begin_run(&mut self) {
        self.run_steps = 0;
        self.prev_rule = None;
        if self.end == Some(SessionStep::Quiescent) {
            self.end = None;
        }
    }

    /// Transitions taken since the initial state.
    #[must_use]
    pub const fn step_count(&self) -> u64 {
        self.step_count
    }

    /// Call fuel left: function calls and `List::fold` elements before `call-fuel-exhausted`.
    #[must_use]
    pub fn remaining_call_fuel(&self) -> u64 {
        self.world.call_fuel.get()
    }

    /// Current machine state.
    #[must_use]
    pub const fn state(&self) -> &Val {
        &self.state
    }

    /// Current tape values.
    #[must_use]
    pub const fn tapes(&self) -> &BTreeMap<String, Val> {
        &self.tapes
    }

    /// Name of the most recently fired rule, if any transition has been taken.
    #[must_use]
    pub fn last_fired_rule_name(&self) -> Option<&str> {
        self.last_fired_rule_name.as_deref()
    }

    /// Takes one transition; after the run has ended, returns its end again.
    pub fn step(&mut self) -> SessionStep {
        if let Some(end) = &self.end {
            return end.clone();
        }
        let rule_world = with_mode(&self.world, 1);
        let next = kayo_par::with_worker_stack(|| {
            next_machine_step(
                self.machine,
                &self.tapes,
                &self.state,
                self.handle_arms,
                &self.caller,
                &rule_world,
                &self.world,
            )
        });
        let limits = self.world.limits;
        let end = match next {
            Ok(Some(_)) if self.run_steps >= limits.machine_steps => {
                SessionStep::Stopped(EvalOutcome::Incomplete {
                    reason: limits.fuel_exhausted_reason(),
                })
            }
            Ok(Some(step)) => {
                self.run_steps += 1;
                if let Some(rule) = step.fired_rule_id {
                    if let (Some(prev), Some(cov)) = (self.prev_rule, &self.world.rich_cov) {
                        cov.borrow_mut().record_rule_window(prev, rule);
                    }
                    self.prev_rule = Some(rule);
                }
                return SessionStep::Stepped(self.advance(*step));
            }
            Ok(None) => SessionStep::Quiescent,
            Err(flow) => SessionStep::Stopped(outcome_at(Boundary::Test, flow)),
        };
        self.end = Some(end.clone());
        end
    }

    /// Moves to the state after `step` and returns its [`Val::Step`].
    fn advance(&mut self, step: StepResult) -> Val {
        self.step_count += 1;
        self.tapes = step.tapes;
        self.state = step.state;
        self.last_fired_rule_name = step.fired_rule_name;
        step_val(self.machine, self.tapes.clone(), self.state.clone(), step.event)
    }

    /// Steps until the run ends.
    #[must_use]
    pub fn run_to_end(mut self) -> RunSuffix {
        let mut steps = Vec::new();
        loop {
            match self.step() {
                SessionStep::Stepped(step) => steps.push(step),
                end => {
                    return RunSuffix {
                        steps,
                        end,
                        step_count: self.step_count,
                        remaining_call_fuel: self.remaining_call_fuel(),
                    };
                }
            }
        }
    }

    /// Independent copy with its own counters, evaluated constants and coverage.
    #[must_use]
    pub fn fork(&self) -> Self {
        Self {
            machine: self.machine,
            handle_arms: self.handle_arms,
            caller: self.caller.clone(),
            world: fork_world(&self.world),
            tapes: self.tapes.clone(),
            state: self.state.clone(),
            step_count: self.step_count,
            run_steps: self.run_steps,
            prev_rule: self.prev_rule,
            last_fired_rule_name: self.last_fired_rule_name.clone(),
            end: self.end.clone(),
        }
    }
}

/// Copies every counter, memo table and collector that evaluation writes.
///
/// Evaluated constants are copied because evaluating one again would use call fuel.
/// The hook scope is immutable; `lr_tables` and the prepared program depend only on the program.
fn fork_world<'p>(w: &World<'p>) -> World<'p> {
    World {
        const_slots: w.const_slots.iter().cloned().collect(),
        const_active: Rc::new(RefCell::clone(&w.const_active)),
        rule_hits: Rc::new(RefCell::clone(&w.rule_hits)),
        fn_hits: Rc::new(RefCell::clone(&w.fn_hits)),
        grammar_hits: Rc::new(RefCell::clone(&w.grammar_hits)),
        cst_nodes: Rc::new(RefCell::clone(&w.cst_nodes)),
        next_cst_id: Rc::new(Cell::clone(&w.next_cst_id)),
        last_node_id: Rc::new(Cell::clone(&w.last_node_id)),
        call_depth: Rc::new(Cell::clone(&w.call_depth)),
        call_fuel: Rc::new(Cell::clone(&w.call_fuel)),
        grammar_fault: Rc::default(),
        origin_stack: Rc::new(RefCell::clone(&w.origin_stack)),
        cancel_ticks: Rc::new(Cell::clone(&w.cancel_ticks)),
        rich_cov: w.rich_cov.as_ref().map(|cov| Rc::new(RefCell::clone(cov))),
        ..w.clone()
    }
}

/// `state` is the initial typestate when it is `None`.
fn session_at<'p>(
    program: &'p PreparedProgram<'p>,
    machine: &str,
    mut tapes: BTreeMap<String, Val>,
    state: Option<Val>,
    wasm_hooks: BTreeMap<String, Arc<WasmHookRuntime>>,
    limits: NormativeLimits,
) -> Result<MachineSession<'p>, EvalFlow> {
    let mut world = program.world(limits);
    world.mode = 2;
    if !wasm_hooks.is_empty() {
        world.wasm_hooks = Rc::new(wasm_hooks);
    }
    let Some(machine) = program.machine_instance(machine) else {
        return Err(EvalFlow::Refused("unknown-machine".to_owned()));
    };
    coerce_tapes(machine, &mut tapes, &world)?;
    let machines = &program.program.machines;
    let known = |state: &Val| match state.variant_path() {
        Some((name, variant)) => {
            name == machine.state_enum(machines)
                && machine.states.iter().any(|s| s.name == variant)
        }
        None => machine.states.is_empty() && *state == Val::Unit,
    };
    let state = state.unwrap_or_else(|| init_machine_state(machine, machines));
    if !known(&state) {
        return Err(EvalFlow::Refused("machine-state-mismatch".to_owned()));
    }
    Ok(MachineSession {
        machine,
        handle_arms: &[],
        caller: Env::new(),
        world,
        tapes,
        state,
        step_count: 0,
        run_steps: 0,
        prev_rule: None,
        last_fired_rule_name: None,
        end: None,
    })
}

fn machine_run(mut expr: &Expr) -> Option<&Expr> {
    while let Expr::Field { base, .. } = expr {
        expr = base;
    }
    matches!(expr, Expr::MachineRun { .. }).then_some(expr)
}

fn start_session<'p>(
    program: &'p CoreProgram,
    test: &'p TestDecl,
    limits: NormativeLimits,
) -> Result<MachineSession<'p>, EvalFlow> {
    let mut world = function_world_with_limits(program, &BTreeMap::new(), limits);
    world.mode = 2;
    let mut env = Env::new();
    world.hooks = HookScope::root(eval_hook_binds(&test.hook_binds, &world, &mut env)?);

    let mut expr = &test.body;
    let run = loop {
        let Expr::Let {
            pat,
            ty,
            value,
            body,
            ..
        } = expr
        else {
            break machine_run(expr);
        };
        if let Some(run) = machine_run(value) {
            break Some(run);
        }
        world.last_node_id.set(None);
        let raw = match eval_expr(value, &world, &mut env) {
            EvalFlow::Ok(v) => v,
            other => return Err(other),
        };
        let node = world.last_node_id.get();
        let v = world.coerce_let(ty.as_deref(), raw).map_err(EvalFlow::from)?;
        let scope = Scope::fresh(&env);
        if !match_into(pat, &v, &mut env, scope, node, Some(&world)) {
            return Err(EvalFlow::Refused("let-pattern-mismatch".to_owned()));
        }
        expr = body;
    };
    let Some(Expr::MachineRun {
        machine,
        fields,
        handle_arms,
        hook_binds,
        ..
    }) = run
    else {
        return Err(EvalFlow::Refused(NO_MACHINE_RUN.to_owned()));
    };
    let Some(&machine) = world.machines.get(machine) else {
        return Err(EvalFlow::Refused("unknown-machine".to_owned()));
    };
    let binds = eval_hook_binds(hook_binds, &world, &mut env)?;
    let world = with_hooks(&world, binds);
    let tapes = eval_init_tapes(fields, machine, &world, &mut env)?;
    Ok(MachineSession {
        machine,
        handle_arms,
        state: init_machine_state(machine, &program.machines),
        caller: env,
        world,
        tapes,
        step_count: 0,
        run_steps: 0,
        prev_rule: None,
        last_fired_rule_name: None,
        end: None,
    })
}

#[cfg(test)]
mod tests {
    use super::super::{
        MachineTraceRecorder, TraceAction, TraceEnd, eval_test_with_limits,
    };
    use super::*;
    use crate::lang::core_ir::IntWidth;
    use crate::lang::coverage::{CoverageSchema, RichCaseCoverage, RichCoverageCollector};
    use std::sync::Arc;

    const SOURCE: &str = "
        effect Io { fn ping(n: U64) -> U64; }
        fn twice(n: U64) -> U64 { n + n }
        const STEP: U64 = twice(twice(1));
        machine M [Io] emits U64 {
            tapes { x: U64, }
            states { Run, Wait { seen: U64 }, terminal Done, }
            rule ask: Run -> Wait { seen: v } { x: v => twice(Io::ping(v)), }
                where { requires v < 25; emit v; }
            rule feed(k: U64): Wait { seen } -> Run { x: v => v + k + STEP, }
            rule finish: Run -> Done { x: v => v, } where { requires v >= 25; }
        }
        test nested with { Io::ping(1) => 2, Io::ping(13) => 99 } {
            let k: U64 = twice(2);
            let t = M::run({ x: 1 }) handle {
                Wait { seen } => feed(k + seen),
            } with { Io::ping(13) => 5 };
            t
        }";

    fn core(source: &str) -> CoreProgram {
        crate::lang::elaborate_spec(source).expect("valid spec")
    }

    fn start(program: &CoreProgram, limits: NormativeLimits) -> MachineSession<'_> {
        MachineSession::start(program, &program.tests[0], limits).expect("session starts")
    }

    /// Runs the test with the evaluator itself; returns its outcome and remaining call fuel.
    fn evaluate(program: &CoreProgram, limits: NormativeLimits) -> (EvalOutcome, u64) {
        let mut world = function_world_with_limits(program, &BTreeMap::new(), limits);
        let outcome = super::super::eval_test_in_world(&program.tests[0], &mut world);
        (outcome, world.call_fuel.get())
    }

    /// Forks a session at every step and compares the rest of the run; returns the full run.
    fn check_every_step(program: &CoreProgram, limits: NormativeLimits) -> RunSuffix {
        let full = start(program, limits).run_to_end();
        let mut session = start(program, limits);
        let mut forks = vec![session.fork()];
        while let SessionStep::Stepped(_) = session.step() {
            forks.push(session.fork());
        }
        assert_eq!(forks.len(), full.steps.len() + 1);
        for (k, forked) in forks.iter().enumerate() {
            assert_eq!(forked.step_count(), k as u64);
            for _ in 0..2 {
                let suffix = forked.fork().run_to_end();
                assert_eq!(suffix.steps, full.steps[k..], "fork {k}");
                assert_eq!(suffix.end, full.end, "fork {k}");
                assert_eq!(suffix.step_count, full.step_count, "fork {k}");
                assert_eq!(
                    suffix.remaining_call_fuel, full.remaining_call_fuel,
                    "fork {k}"
                );
            }
            let mut next = forked.fork();
            let step = next.step();
            if let Some(expected) = forks.get(k + 1) {
                assert_eq!(step, SessionStep::Stepped(full.steps[k].clone()));
                assert_eq!(next.step_count(), expected.step_count());
                assert_eq!(next.remaining_call_fuel(), expected.remaining_call_fuel());
                assert_eq!(next.state(), expected.state());
                assert_eq!(next.tapes(), expected.tapes());
                assert_eq!(next.last_fired_rule_name(), expected.last_fired_rule_name());
            } else {
                assert_eq!(step, full.end);
            }
        }
        full
    }

    #[test]
    fn every_checkpoint_continues_like_the_full_run() {
        let program = core(SOURCE);
        let limits = NormativeLimits::DEFAULT;
        let full = check_every_step(&program, limits);
        assert_eq!(full.end, SessionStep::Quiescent);
        assert_eq!(full.step_count, 5);

        let (outcome, call_fuel_left) = evaluate(&program, limits);
        let EvalOutcome::Finished(Val::List(trace)) = outcome else {
            panic!("expected a trace: {outcome:?}");
        };
        assert_eq!(trace[1..], full.steps);
        assert_eq!(call_fuel_left, full.remaining_call_fuel);
        assert!(call_fuel_left < limits.call_fuel);
    }

    /// Checks every call-fuel limit up to the fuel of the full run; returns that fuel.
    fn check_every_call_fuel_limit(program: &CoreProgram) -> u64 {
        let used = NormativeLimits::DEFAULT_CALL_FUEL
            - start(program, NormativeLimits::DEFAULT)
                .run_to_end()
                .remaining_call_fuel;
        for call_fuel in 1..=used {
            let limits = NormativeLimits {
                call_fuel,
                ..NormativeLimits::DEFAULT
            };
            let full = check_every_step(program, limits);
            let (outcome, call_fuel_left) = evaluate(program, limits);
            assert_eq!(call_fuel_left, full.remaining_call_fuel);
            if call_fuel == used {
                assert_eq!(full.end, SessionStep::Quiescent);
            } else {
                assert_eq!(full.end, SessionStep::Stopped(outcome));
            }
        }
        used
    }

    #[test]
    fn every_call_fuel_limit_stops_at_the_same_step_after_restore() {
        assert!(check_every_call_fuel_limit(&core(SOURCE)) > 0);
    }

    #[test]
    fn every_call_fuel_limit_stops_a_folding_machine_at_the_same_step() {
        let program = core(
            "machine M {
                 tapes { x: U64, }
                 rule tick { x: v => List::fold([1, 2, 3], v, |a, e| a + e), } where { requires v < 18; }
             }
             test t { M::run({ x: 0 }) }",
        );
        assert_eq!(check_every_call_fuel_limit(&program), 9);
    }

    #[test]
    fn machine_step_limit_counts_steps_before_the_checkpoint() {
        let program = core(SOURCE);
        for machine_steps in 0..=5 {
            let limits = NormativeLimits {
                machine_steps,
                ..NormativeLimits::DEFAULT
            };
            let full = check_every_step(&program, limits);
            assert_eq!(full.step_count, machine_steps);
            if machine_steps == 5 {
                assert_eq!(full.end, SessionStep::Quiescent);
            } else {
                assert_eq!(full.end, SessionStep::Stopped(evaluate(&program, limits).0));
            }
        }
    }

    #[test]
    fn restored_sessions_do_not_share_counters() {
        let program = core(SOURCE);
        let mut session = start(&program, NormativeLimits::DEFAULT);
        session.step();
        let forked = session.fork();
        let fuel = forked.remaining_call_fuel();
        let ended = session.run_to_end();
        assert!(ended.remaining_call_fuel < fuel);
        assert_eq!(forked.remaining_call_fuel(), fuel);
        assert_eq!(forked.fork().remaining_call_fuel(), fuel);
        assert_eq!(forked.step_count(), 1);
    }

    #[test]
    fn dropping_saved_state_changes_the_suffix() {
        let program = core(SOURCE);
        let mut session = start(&program, NormativeLimits::DEFAULT);
        session.step();
        session.step();
        let forked = session.fork();
        let expected = forked.fork().run_to_end();

        let mut no_hooks = forked.fork();
        no_hooks.world.hooks = Rc::default();
        assert_eq!(
            no_hooks.run_to_end().end,
            SessionStep::Stopped(EvalOutcome::Refused("hook-unbound".to_owned()))
        );

        let mut no_arms = forked.fork();
        no_arms.handle_arms = &[];
        assert!(no_arms.run_to_end().step_count < expected.step_count);

        let mut no_captures = forked.fork();
        no_captures.caller = Env::new();
        assert!(matches!(no_captures.run_to_end().end, SessionStep::Stopped(_)));

        let mut no_constants = forked.fork();
        no_constants.world.const_slots = (0..program.consts.len())
            .map(|_| std::cell::OnceCell::new())
            .collect();
        assert!(no_constants.run_to_end().remaining_call_fuel < expected.remaining_call_fuel);
    }

    #[test]
    fn refused_run_is_refused_from_every_checkpoint() {
        let program = core(
            "machine M { tapes { x: U8, } rule tick { x: v => v + 1, } }
             test t { M::run({ x: 252 }).last.tapes.x }",
        );
        let full = check_every_step(&program, NormativeLimits::DEFAULT);
        assert_eq!(full.step_count, 3);
        assert_eq!(
            full.end,
            SessionStep::Stopped(evaluate(&program, NormativeLimits::DEFAULT).0)
        );
    }

    #[test]
    fn resume_continues_from_the_last_step_with_and_without_checkpoints() {
        let program = core(
            "machine M { tapes { x: U8, } rule tick { x: v => v + 1, } where { requires v < 4; } }
             test run { M::run({ x: 0 }) }
             test resume { M::init({ x: 0 }).resume() }
             test again { M::init({ x: 0 }).resume().resume() }",
        );
        let resume = |i: usize| {
            eval_test_with_limits(
                &program,
                &program.tests[i],
                &BTreeMap::new(),
                NormativeLimits::DEFAULT,
            )
        };
        let before = [resume(0), resume(1), resume(2)];
        let full = check_every_step(&program, NormativeLimits::DEFAULT);
        assert_eq!([resume(0), resume(1), resume(2)], before);
        assert_eq!(before[0], before[1]);
        assert_eq!(before[1], before[2]);
        let EvalOutcome::Finished(Val::List(trace)) = &before[1] else {
            panic!("expected a trace: {:?}", before[1]);
        };
        assert_eq!(trace[1..], full.steps);
        let Some(Val::Step(step)) = trace.last() else {
            panic!("expected a step");
        };
        let tapes = &step.tapes;
        assert_eq!(tapes["x"], Val::Int(IntWidth::U8, 4));
    }

    #[test]
    fn test_without_a_machine_run_is_refused() {
        let program = core("test t { let x = 1; x + 1 }");
        let refused = MachineSession::start(&program, &program.tests[0], NormativeLimits::DEFAULT);
        assert_eq!(
            refused.err(),
            Some(EvalOutcome::Refused(NO_MACHINE_RUN.to_owned()))
        );
    }

    /// `add` reads a constant and calls functions before its guard, so a refused call uses fuel and
    /// evaluates `STEP`.
    const PROBED: &str = "
        fn twice(n: U64) -> U64 { n + n }
        const STEP: U64 = twice(twice(1));
        machine M emits U64 {
            tapes { x: U64, }
            states { Idle, Busy { n: U64 }, }
            rule add(k: U64) -> U64: Idle -> Busy { n: k } { x: v => v + k, }
                where { requires twice(k) < STEP + 6; emit twice(v); twice(v + k) }
            rule tick: Busy { n } -> Idle { x: v => v, } where { requires twice(n) > 2; }
            rule settle: Busy { n } -> Idle { x: v => v + STEP, } where { requires twice(n) <= 2; }
        }
        test t { M::init({ x: 1 }) }";

    #[derive(Debug, PartialEq)]
    struct Snapshot {
        tapes: BTreeMap<String, Val>,
        state: Val,
        call_fuel: u64,
        consts: Vec<Option<Val>>,
        rule_hits: BTreeMap<String, usize>,
        fn_hits: BTreeMap<String, usize>,
        coverage: Option<RichCaseCoverage>,
    }

    fn snapshot(s: &MachineSession<'_>) -> Snapshot {
        Snapshot {
            tapes: s.tapes.clone(),
            state: s.state.clone(),
            call_fuel: s.remaining_call_fuel(),
            consts: s.world.const_slots.iter().map(|c| c.get().cloned()).collect(),
            rule_hits: s.world.rule_hits.borrow().clone(),
            fn_hits: s.world.fn_hits.borrow().clone(),
            coverage: s.world.rich_cov.as_ref().map(|c| c.borrow().into_summary()),
        }
    }

    fn covered<'p>(prepared: &'p PreparedProgram<'p>, limits: NormativeLimits) -> MachineSession<'p> {
        let tapes = BTreeMap::from([("x".to_owned(), Val::Int(IntWidth::U64, 1))]);
        let mut session = MachineSession::init(prepared, "M", tapes, limits).expect("session");
        session.world.rich_cov = Some(Rc::new(RefCell::new(RichCoverageCollector::new(
            CoverageSchema::from_program(prepared.program()),
        ))));
        session
    }

    fn arg(k: i128) -> Vec<Val> {
        vec![Val::Int(IntWidth::U64, k)]
    }

    /// Replays `calls`, each followed by `resume`, in one fresh evaluation.
    fn replay(
        program: &CoreProgram,
        calls: &[i128],
        limits: NormativeLimits,
    ) -> (MachineTraceRecorder, Snapshot) {
        let mut source = "M::init({ x: 1 })".to_owned();
        let mut actions = Vec::new();
        for k in calls {
            use std::fmt::Write as _;
            let _ = write!(source, ".add({k}).resume()");
            actions.push(TraceAction::Invoke { rule: "add", args: arg(*k) });
            actions.push(TraceAction::Resume { handle_arms: &[] });
        }
        let tapes = BTreeMap::from([("x".to_owned(), Val::Int(IntWidth::U64, 1))]);
        let hooks = BTreeMap::new();
        let recorded = MachineTraceRecorder::record(program, "M", tapes, &actions, &hooks, limits);

        let evaluated = core(&PROBED.replace("M::init({ x: 1 })", &source));
        let schema = CoverageSchema::from_program(&evaluated);
        let mut world = function_world_with_limits(&evaluated, &hooks, limits);
        world.rich_cov = Some(Rc::new(RefCell::new(RichCoverageCollector::new(schema))));
        let outcome = super::super::eval_test_in_world(&evaluated.tests[0], &mut world);
        let EvalOutcome::Finished(Val::List(trace)) = outcome else {
            panic!("the replay completes: {outcome:?}");
        };
        let states: Vec<Val> = recorded.steps().iter().map(|s| s.state_after.clone()).collect();
        assert_eq!(trace[..], states[..]);
        let Some(Val::Step(last)) = trace.last() else {
            panic!("a trace has steps");
        };
        let snapshot = Snapshot {
            tapes: last.tapes.clone(),
            state: last.state.clone(),
            call_fuel: world.call_fuel.get(),
            consts: world.const_slots.iter().map(|c| c.get().cloned()).collect(),
            rule_hits: world.rule_hits.borrow().clone(),
            fn_hits: world.fn_hits.borrow().clone(),
            coverage: world.rich_cov.as_ref().map(|c| c.borrow().into_summary()),
        };
        (recorded, snapshot)
    }

    #[test]
    fn session_with_discarded_probes_equals_a_fresh_replay_of_the_completed_calls() {
        let program = core(PROBED);
        let prepared = PreparedProgram::new(&program);
        let limits = NormativeLimits::DEFAULT;
        let mut session = covered(&prepared, limits);
        let mut calls = Vec::new();
        let mut steps = Vec::new();
        let mut x = 1;
        let mut refused = 0;
        for k in [9, 5, 1, 7, 2, 0, 100, 4, 5, 3] {
            let before = snapshot(&session);
            match session.try_fire("add", arg(k)) {
                Ok(fired) => {
                    assert_eq!(fired.events, arg(2 * x));
                    assert_eq!(fired.returned, arg(2 * (x + k)).pop());
                    steps.push((fired.state_after, fired.events));
                    let (automatic, end) = session.resume();
                    assert_eq!(end, SessionStep::Quiescent);
                    assert_eq!(automatic.len(), 1);
                    steps.extend(automatic.into_iter().map(|s| (s, Vec::new())));
                    calls.push(k);
                    x += k + if k <= 1 { 4 } else { 0 };
                }
                Err(outcome) => {
                    refused += 1;
                    assert_eq!(
                        outcome,
                        EvalOutcome::Refused("input-rule-not-enabled".to_owned())
                    );
                    assert_eq!(snapshot(&session), before, "add({k})");
                    let mut spent = session.fork();
                    assert!(spent.fire("add", arg(k)).is_err());
                    assert!(spent.remaining_call_fuel() < before.call_fuel);
                    assert_ne!(snapshot(&spent).coverage, before.coverage);
                    assert_eq!(spent.fire("add", arg(1)), Err(outcome));
                }
            }
            let (recorded, fresh) = replay(&program, &calls, limits);
            assert_eq!(recorded.end(), &TraceEnd::Ok);
            let recorded: Vec<(Val, Vec<Val>)> = recorded.steps()[1..]
                .iter()
                .map(|s| (s.state_after.clone(), s.emitted_events.clone()))
                .collect();
            assert_eq!(steps, recorded, "add({k})");
            assert_eq!(snapshot(&session), fresh, "add({k})");
        }
        assert_eq!((calls.len(), refused), (5, 5));
    }

    #[test]
    fn every_call_fuel_limit_stops_a_session_where_it_stops_a_replay() {
        let program = core(PROBED);
        let prepared = PreparedProgram::new(&program);
        let used = NormativeLimits::DEFAULT_CALL_FUEL
            - replay(&program, &[1, 2], NormativeLimits::DEFAULT).1.call_fuel;
        for call_fuel in 1..=used {
            let limits = NormativeLimits { call_fuel, ..NormativeLimits::DEFAULT };
            let mut session = covered(&prepared, limits);
            let mut steps = Vec::new();
            let mut end = TraceEnd::Ok;
            for k in [9, 1, 9, 2] {
                match session.try_fire("add", arg(k)) {
                    Ok(fired) => steps.push(fired.state_after),
                    Err(_) if k == 9 => continue,
                    Err(outcome) => {
                        end = outcome.into();
                        break;
                    }
                }
                let (automatic, stop) = session.resume();
                steps.extend(automatic);
                if let SessionStep::Stopped(outcome) = stop {
                    end = outcome.into();
                    break;
                }
            }
            let resume = || TraceAction::Resume { handle_arms: &[] };
            let add = |k| TraceAction::Invoke { rule: "add", args: arg(k) };
            let recorded = MachineTraceRecorder::record(
                &program,
                "M",
                BTreeMap::from([("x".to_owned(), Val::Int(IntWidth::U64, 1))]),
                &[add(1), resume(), add(2), resume()],
                &BTreeMap::new(),
                limits,
            );
            let states: Vec<Val> =
                recorded.steps()[1..].iter().map(|s| s.state_after.clone()).collect();
            assert_eq!(steps, states, "fuel {call_fuel}");
            assert_eq!(&end, recorded.end(), "fuel {call_fuel}");
            assert_eq!(end == TraceEnd::Ok, call_fuel == used);
        }
    }

    #[test]
    fn a_restored_session_continues_like_the_saved_one() {
        let program = core(PROBED);
        let prepared = PreparedProgram::new(&program);
        let limits = NormativeLimits::DEFAULT;
        let mut session = covered(&prepared, limits);
        for k in [1, 9, 2] {
            let saved = session.save();
            let mut restored =
                MachineSession::restore(&prepared, "M", &saved, limits).expect("restored");
            assert_eq!(restored.save(), saved);
            assert_eq!(restored.try_fire("add", arg(k)), session.try_fire("add", arg(k)));
            assert_eq!(restored.resume(), session.resume());
            assert_eq!(restored.save(), session.save(), "add({k})");
        }
    }

    #[test]
    fn forks_do_not_share_coverage() {
        let program = core(PROBED);
        let prepared = PreparedProgram::new(&program);
        let mut session = covered(&prepared, NormativeLimits::DEFAULT);
        let before = snapshot(&session);
        let mut left = session.fork();
        let mut right = session.fork();
        left.fire("add", arg(1)).expect("enabled");
        assert!(right.fire("add", arg(9)).is_err());
        assert_eq!(snapshot(&session), before);
        let left_after = snapshot(&left);
        session.fire("add", arg(2)).expect("enabled");
        assert_eq!(snapshot(&left), left_after);
        assert_ne!(snapshot(&right).coverage, left_after.coverage);
    }

    #[test]
    fn rule_windows_are_recorded_like_in_one_evaluated_run() {
        let program = core(
            "machine M { tapes { x: U8, }
                 rule low { x: v => v + 1, } where { requires v < 2; }
                 rule high { x: v => v + 1, } where { requires v >= 2; requires v < 4; } }
             test t { M::init({ x: 0 }).resume() }",
        );
        let prepared = PreparedProgram::new(&program);
        let schema = Arc::new(CoverageSchema::from_program(&program));
        let tapes = BTreeMap::from([("x".to_owned(), Val::Int(IntWidth::U8, 0))]);
        let mut session =
            MachineSession::init(&prepared, "M", tapes, NormativeLimits::DEFAULT).expect("session");
        session.world.rich_cov = Some(Rc::new(RefCell::new(RichCoverageCollector::from_shared(
            Arc::clone(&schema),
        ))));
        let (steps, _) = session.resume();
        assert_eq!(steps.len(), 4);
        let (_, expected) = super::super::eval_test_with_shared_schema(
            &program,
            &program.tests[0],
            &schema,
            &BTreeMap::new(),
        );
        assert_eq!(snapshot(&session).coverage, Some(expected));
    }

    #[test]
    fn session_from_a_state_continues_there_and_refuses_a_foreign_one() {
        let program = core(PROBED);
        let prepared = PreparedProgram::new(&program);
        let limits = NormativeLimits::DEFAULT;
        let mut session = covered(&prepared, limits);
        session.fire("add", arg(3)).expect("enabled");
        let start = |tapes: BTreeMap<String, Val>, state: Val| {
            MachineSession::from_state(&prepared, "M", tapes, state, limits)
        };
        let mut resumed = start(session.tapes.clone(), session.state.clone()).expect("state");
        assert_eq!(resumed.resume(), session.resume());
        for state in [Val::Unit, Val::ctor("M", "Absent", Vec::new())] {
            assert_eq!(
                start(session.tapes.clone(), state).err(),
                Some(EvalOutcome::Refused("machine-state-mismatch".to_owned()))
            );
        }
        assert_eq!(
            start(BTreeMap::new(), session.state.clone()).err(),
            Some(EvalOutcome::Refused("tape-initializer-mismatch".to_owned()))
        );
    }

    #[test]
    fn one_prepared_program_gives_the_outcomes_of_fresh_ones() {
        let program = core(
            "partial fn half(n: U64) -> U64 { if n < 2 { 0 } else { 1 + half(n - 2) } }
             const TEN: U64 = half(20);
             query q(n: U64) -> U64 { half(n) + TEN }
             test t { half(TEN) }",
        );
        let prepared = PreparedProgram::new(&program);
        let limits = NormativeLimits::DEFAULT;
        let hooks = BTreeMap::new();
        let mut used = None;
        for _ in 0..3 {
            let (outcome, fuel) = prepared.eval_query("q", arg(8), limits);
            assert_eq!(outcome, super::super::eval_query_by_name(&program, "q", arg(8), &hooks));
            assert_eq!(*used.get_or_insert(fuel), fuel);
            assert_eq!(
                prepared.eval_fn("half", arg(8), limits),
                super::super::eval_fn_with_coverage(&program, "half", arg(8), &hooks).0
            );
            assert_eq!(
                prepared.eval_test_body(&program.tests[0].body, limits),
                evaluate(&program, limits).0
            );
        }
        assert_eq!(used, Some(16));
    }

    #[test]
    fn fired_rule_name_is_recorded_unconditionally_on_fire_and_step() {
        let program = core(PROBED);
        let prepared = PreparedProgram::new(&program);
        let tapes = BTreeMap::from([("x".to_owned(), Val::Int(IntWidth::U64, 1))]);
        let mut session =
            MachineSession::init(&prepared, "M", tapes, NormativeLimits::DEFAULT).expect("session");
        assert_eq!(session.last_fired_rule_name(), None);

        let fired = session.fire("add", arg(2)).expect("add fires");
        assert_eq!(fired.fired_rule_name.as_deref(), Some("add"));
        assert_eq!(session.last_fired_rule_name(), Some("add"));

        let forked = session.fork();
        assert_eq!(forked.last_fired_rule_name(), Some("add"));

        assert!(matches!(session.step(), SessionStep::Stepped(_)));
        assert_eq!(session.last_fired_rule_name(), Some("tick"));
        assert_eq!(session.step(), SessionStep::Quiescent);
        assert_eq!(session.last_fired_rule_name(), Some("tick"));

        let fired2 = session.fire("add", arg(1)).expect("add fires again");
        assert_eq!(fired2.fired_rule_name.as_deref(), Some("add"));
        assert!(matches!(session.step(), SessionStep::Stepped(_)));
        assert_eq!(session.last_fired_rule_name(), Some("settle"));
    }

    #[test]
    fn saved_session_preserves_run_steps_end_and_hook_cursors() {
        let program = core("machine M { tapes { x: U64, } rule tick { x: v => v + 1, } }");
        let prepared = PreparedProgram::new(&program);
        let tapes = BTreeMap::from([("x".to_owned(), Val::Int(IntWidth::U64, 0))]);
        let limits = NormativeLimits {
            machine_steps: 5,
            ..NormativeLimits::DEFAULT
        };
        let mut session = MachineSession::init(&prepared, "M", tapes, limits).expect("init");
        assert!(matches!(session.step(), SessionStep::Stepped(_)));
        assert!(matches!(session.step(), SessionStep::Stepped(_)));
        assert_eq!(session.last_fired_rule_name(), Some("tick"));

        let mid = session.save();
        assert_eq!(mid.step_count(), 2);
        assert_eq!(mid.run_steps(), 2);
        assert_eq!(mid.end(), None);
        assert!(mid.hook_cursors().is_empty());

        let with_cursors = mid
            .clone()
            .with_hook_cursors(BTreeMap::from([("Io".to_owned(), 7)]));
        assert_eq!(with_cursors.hook_cursors().get("Io"), Some(&7));

        let rebuilt = SavedSession::from_parts(
            mid.tapes().clone(),
            mid.state().clone(),
            mid.step_count(),
            mid.run_steps(),
            mid.call_fuel(),
            mid.consts().to_vec(),
            mid.end().cloned(),
            with_cursors.hook_cursors().clone(),
        );
        assert_eq!(rebuilt, with_cursors);

        let restored =
            MachineSession::restore_with_hooks(&prepared, "M", &mid, BTreeMap::new(), limits)
                .expect("restore mid-run");
        let suffix = restored.run_to_end();
        assert_eq!(suffix.steps.len(), 3);
        assert_eq!(suffix.step_count, 5);
        assert_eq!(
            suffix.end,
            SessionStep::Stopped(EvalOutcome::Incomplete {
                reason: limits.fuel_exhausted_reason(),
            })
        );

        let mut finished = MachineSession::restore(&prepared, "M", &mid, limits).expect("restore");
        for _ in 0..3 {
            assert!(matches!(finished.step(), SessionStep::Stepped(_)));
        }
        let stopped = finished.step();
        assert_eq!(stopped, suffix.end);
        let saved_end = finished.save();
        assert_eq!(saved_end.run_steps(), 5);
        assert_eq!(saved_end.end(), Some(&stopped));

        let mut restored_end =
            MachineSession::restore(&prepared, "M", &saved_end, limits).expect("restore ended");
        assert_eq!(restored_end.step(), stopped);
        assert_eq!(restored_end.save(), saved_end);
    }

    #[test]
    fn saved_session_preserves_quiescent_end() {
        let program = core(
            "machine M { tapes { x: U64, } rule tick { x: v => v + 1, } where { requires v < 2; } }",
        );
        let prepared = PreparedProgram::new(&program);
        let tapes = BTreeMap::from([("x".to_owned(), Val::Int(IntWidth::U64, 0))]);
        let limits = NormativeLimits::DEFAULT;
        let mut session =
            MachineSession::init_with_hooks(&prepared, "M", tapes, BTreeMap::new(), limits)
                .expect("init_with_hooks");
        let (steps, end) = session.resume();
        assert_eq!(steps.len(), 2);
        assert_eq!(end, SessionStep::Quiescent);
        let saved = session.save();
        assert_eq!(saved.end(), Some(&SessionStep::Quiescent));
        assert_eq!(saved.run_steps(), 2);

        let mut restored =
            MachineSession::restore(&prepared, "M", &saved, limits).expect("restore quiescent");
        assert_eq!(restored.step(), SessionStep::Quiescent);
        assert_eq!(restored.save(), saved);
    }

    #[test]
    fn restore_rejects_stepped_saved_end() {
        let program = core("machine M { tapes { x: U64, } rule tick { x: v => v + 1, } }");
        let prepared = PreparedProgram::new(&program);
        let tapes = BTreeMap::from([("x".to_owned(), Val::Int(IntWidth::U64, 0))]);
        let limits = NormativeLimits::DEFAULT;
        let mut session = MachineSession::init(&prepared, "M", tapes, limits).expect("init");
        let SessionStep::Stepped(step_val) = session.step() else {
            panic!("expected Stepped");
        };
        let saved = session.save();
        let bogus = SavedSession::from_parts(
            saved.tapes().clone(),
            saved.state().clone(),
            saved.step_count(),
            saved.run_steps(),
            saved.call_fuel(),
            saved.consts().to_vec(),
            Some(SessionStep::Stepped(step_val)),
            BTreeMap::new(),
        );
        assert_eq!(
            MachineSession::restore(&prepared, "M", &bogus, limits).err(),
            Some(EvalOutcome::Refused("invalid-saved-session-end".to_owned()))
        );
    }

    #[test]
    fn restore_with_run_steps_above_limit_stops_immediately() {
        let program = core("machine M { tapes { x: U64, } rule tick { x: v => v + 1, } }");
        let prepared = PreparedProgram::new(&program);
        let tapes = BTreeMap::from([("x".to_owned(), Val::Int(IntWidth::U64, 0))]);
        let init_limits = NormativeLimits {
            machine_steps: 10,
            ..NormativeLimits::DEFAULT
        };
        let mut session = MachineSession::init(&prepared, "M", tapes, init_limits).expect("init");
        for _ in 0..4 {
            assert!(matches!(session.step(), SessionStep::Stepped(_)));
        }
        let saved = session.save();
        assert_eq!(saved.run_steps(), 4);

        let tighter = NormativeLimits {
            machine_steps: 2,
            ..NormativeLimits::DEFAULT
        };
        let mut restored =
            MachineSession::restore(&prepared, "M", &saved, tighter).expect("restore");
        assert_eq!(
            restored.step(),
            SessionStep::Stopped(EvalOutcome::Incomplete {
                reason: tighter.fuel_exhausted_reason(),
            })
        );
    }

    #[test]
    fn small_budget_stops_infinite_machine_with_incomplete() {
        use super::super::HostBudgetLimits;

        let program = core("machine M { tapes { x: U64, } rule spin { x: v => v + 1, } }");
        let prepared = PreparedProgram::new(&program);
        let tapes = BTreeMap::from([("x".to_owned(), Val::Int(IntWidth::U64, 0))]);
        let budget = Arc::new(Budget::static_only(HostBudgetLimits {
            work_steps: 25,
            ..HostBudgetLimits::DEFAULT
        }));
        let session = MachineSession::init(&prepared, "M", tapes, NormativeLimits::DEFAULT)
            .expect("init")
            .with_budget(Arc::clone(&budget));
        let suffix = session.run_to_end();
        assert_eq!(
            suffix.end,
            SessionStep::Stopped(EvalOutcome::Incomplete {
                reason: "budget:work-steps".to_owned(),
            })
        );
        assert!(suffix.step_count < 25);
        assert!(budget.work_used() <= 25);
    }

    #[test]
    fn small_byte_budget_stops_large_allocation_with_incomplete() {
        use super::super::HostBudgetLimits;

        let program = core(
            "machine M {
                 tapes { b: Bytes, }
                 rule grow { b: v => Bytes::concat(v, v), }
             }",
        );
        let prepared = PreparedProgram::new(&program);
        let tapes = BTreeMap::from([("b".to_owned(), Val::Bytes(Arc::new(vec![1u8; 64])))]);
        let budget = Arc::new(Budget::static_only(HostBudgetLimits {
            max_bytes: 512,
            ..HostBudgetLimits::DEFAULT
        }));
        let session = MachineSession::init(&prepared, "M", tapes, NormativeLimits::DEFAULT)
            .expect("init")
            .with_budget(budget);
        let suffix = session.run_to_end();
        assert_eq!(
            suffix.end,
            SessionStep::Stopped(EvalOutcome::Incomplete {
                reason: "budget:bytes".to_owned(),
            })
        );
    }

    #[test]
    fn small_limb_budget_stops_bigint_blowup_with_incomplete() {
        use super::super::HostBudgetLimits;

        let program = core(
            "machine M {
                 tapes { n: Int, }
                 rule sq { n: v => v * v, }
             }",
        );
        let prepared = PreparedProgram::new(&program);
        let tapes = BTreeMap::from([("n".to_owned(), Val::Z(1_000_000_000_000_i128.into()))]);
        let budget = Arc::new(Budget::static_only(HostBudgetLimits {
            max_limbs: 4,
            ..HostBudgetLimits::DEFAULT
        }));
        let session = MachineSession::init(&prepared, "M", tapes, NormativeLimits::DEFAULT)
            .expect("init")
            .with_budget(budget);
        let suffix = session.run_to_end();
        assert_eq!(
            suffix.end,
            SessionStep::Stopped(EvalOutcome::Incomplete {
                reason: "budget:limbs".to_owned(),
            })
        );
    }
}
