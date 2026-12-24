#![forbid(unsafe_code)]
//! Checkpoint and restore of a machine run, for fault-injection tests of `CoreEval` only.
//!
//! No `.kayo` program can observe a checkpoint: `run` and `resume` do not use this module, so
//! their semantics stay the same in every implementation.

use super::expr::eval_expr;
use super::machine::{eval_init_tapes, init_machine_state, next_machine_step};
use super::pattern::{Scope, match_into};
use super::stdlib::coerce_type;
use super::{
    Boundary, Env, EvalFlow, EvalOutcome, HookScope, NormativeLimits, StepResult, Val, World,
    closed_program, eval_hook_binds, function_world_with_limits, outcome_at, with_hooks, with_mode,
};
use crate::lang::core_ir::{CoreMachine, CoreProgram, Expr, HandleArm, TestDecl};
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;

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

/// Remaining steps of a run and its counters at the end.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RunSuffix {
    /// Steps taken, in order.
    pub steps: Vec<Val>,
    /// [`SessionStep::Quiescent`] or [`SessionStep::Stopped`].
    pub end: SessionStep,
    /// Transitions taken since the initial state.
    pub step_count: u64,
    /// Function calls left before `call-fuel-exhausted`.
    pub remaining_call_fuel: u64,
}

/// A machine run that is advanced one transition at a time.
///
/// Hooks come only from `with` bindings: a Wasm hook tape is outside the evaluator's state, so a
/// checkpoint could not restore it.
pub struct MachineSession<'p> {
    machine: &'p CoreMachine,
    handle_arms: &'p [HandleArm],
    caller: Env,
    world: World<'p>,
    tapes: BTreeMap<String, Val>,
    state: Val,
    step_count: u64,
    end: Option<SessionStep>,
}

/// Saved copy of a [`MachineSession`] that later steps do not change.
pub struct MachineCheckpoint<'p>(MachineSession<'p>);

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

    /// Transitions taken since the initial state.
    #[must_use]
    pub const fn step_count(&self) -> u64 {
        self.step_count
    }

    /// Function calls left before `call-fuel-exhausted`.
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
            Ok(Some(_)) if self.step_count == limits.machine_steps => {
                SessionStep::Stopped(EvalOutcome::Incomplete {
                    reason: limits.fuel_exhausted_reason(),
                })
            }
            Ok(Some(step)) => return self.advance(*step),
            Ok(None) => SessionStep::Quiescent,
            Err(flow) => SessionStep::Stopped(outcome_at(Boundary::Test, flow)),
        };
        self.end = Some(end.clone());
        end
    }

    fn advance(&mut self, step: StepResult) -> SessionStep {
        self.step_count += 1;
        self.tapes = step.tapes;
        self.state = step.state;
        SessionStep::Stepped(Val::Step {
            machine: self.machine.name.clone(),
            tapes: self.tapes.clone(),
            state: Box::new(self.state.clone()),
            event: Box::new(step.event),
        })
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

    fn fork(&self) -> Self {
        Self {
            machine: self.machine,
            handle_arms: self.handle_arms,
            caller: self.caller.clone(),
            world: fork_world(&self.world),
            tapes: self.tapes.clone(),
            state: self.state.clone(),
            step_count: self.step_count,
            end: self.end.clone(),
        }
    }
}

impl MachineCheckpoint<'_> {
    /// Transitions taken before the checkpoint.
    #[must_use]
    pub const fn step_count(&self) -> u64 {
        self.0.step_count()
    }

    /// Function calls left at the checkpoint.
    #[must_use]
    pub fn remaining_call_fuel(&self) -> u64 {
        self.0.remaining_call_fuel()
    }

    /// Machine state at the checkpoint.
    #[must_use]
    pub const fn state(&self) -> &Val {
        self.0.state()
    }

    /// Tape values at the checkpoint.
    #[must_use]
    pub const fn tapes(&self) -> &BTreeMap<String, Val> {
        self.0.tapes()
    }
}

/// Saves the current step of `session`.
#[must_use]
pub fn capture_checkpoint<'p>(session: &MachineSession<'p>) -> MachineCheckpoint<'p> {
    MachineCheckpoint(session.fork())
}

/// Starts a session at `checkpoint`; the checkpoint can be restored again.
#[must_use]
pub fn restore_checkpoint<'p>(checkpoint: &MachineCheckpoint<'p>) -> MachineSession<'p> {
    checkpoint.0.fork()
}

/// Takes one transition from `checkpoint` and saves the step after it.
#[must_use]
pub fn step_from_checkpoint<'p>(
    checkpoint: &MachineCheckpoint<'p>,
) -> (SessionStep, MachineCheckpoint<'p>) {
    let mut session = restore_checkpoint(checkpoint);
    let step = session.step();
    (step, MachineCheckpoint(session))
}

/// Copies every counter and memo table that evaluation writes.
///
/// Evaluated constants are copied because evaluating one again would use call fuel.
/// The hook scope is immutable; `lr_tables` and `frame_lens` depend only on the program.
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
        ..with_mode(w, w.mode)
    }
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
        let v = match ty {
            Some(t) => coerce_type(t, raw),
            None => raw,
        };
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
        end: None,
    })
}

#[cfg(test)]
mod tests {
    use super::super::eval_test_with_limits;
    use super::*;
    use crate::lang::core_ir::IntWidth;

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

    /// Restores a checkpoint at every step and compares the rest of the run; returns the full run.
    fn check_every_step(program: &CoreProgram, limits: NormativeLimits) -> RunSuffix {
        let full = start(program, limits).run_to_end();
        let mut session = start(program, limits);
        let mut checkpoints = vec![capture_checkpoint(&session)];
        while let SessionStep::Stepped(_) = session.step() {
            checkpoints.push(capture_checkpoint(&session));
        }
        assert_eq!(checkpoints.len(), full.steps.len() + 1);
        for (k, checkpoint) in checkpoints.iter().enumerate() {
            assert_eq!(checkpoint.step_count(), k as u64);
            for _ in 0..2 {
                let suffix = restore_checkpoint(checkpoint).run_to_end();
                assert_eq!(suffix.steps, full.steps[k..], "checkpoint {k}");
                assert_eq!(suffix.end, full.end, "checkpoint {k}");
                assert_eq!(suffix.step_count, full.step_count, "checkpoint {k}");
                assert_eq!(
                    suffix.remaining_call_fuel, full.remaining_call_fuel,
                    "checkpoint {k}"
                );
            }
            let (step, next) = step_from_checkpoint(checkpoint);
            if let Some(expected) = checkpoints.get(k + 1) {
                assert_eq!(step, SessionStep::Stepped(full.steps[k].clone()));
                assert_eq!(next.step_count(), expected.step_count());
                assert_eq!(next.remaining_call_fuel(), expected.remaining_call_fuel());
                assert_eq!(next.state(), expected.state());
                assert_eq!(next.tapes(), expected.tapes());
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

    #[test]
    fn every_call_fuel_limit_stops_at_the_same_step_after_restore() {
        let program = core(SOURCE);
        let used = NormativeLimits::DEFAULT_CALL_FUEL
            - start(&program, NormativeLimits::DEFAULT)
                .run_to_end()
                .remaining_call_fuel;
        for call_fuel in 1..=used {
            let limits = NormativeLimits {
                call_fuel,
                ..NormativeLimits::DEFAULT
            };
            let full = check_every_step(&program, limits);
            let (outcome, call_fuel_left) = evaluate(&program, limits);
            assert_eq!(call_fuel_left, full.remaining_call_fuel);
            if call_fuel == used {
                assert_eq!(full.end, SessionStep::Quiescent);
            } else {
                assert_eq!(full.end, SessionStep::Stopped(outcome));
            }
        }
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
        let checkpoint = capture_checkpoint(&session);
        let fuel = checkpoint.remaining_call_fuel();
        let ended = session.run_to_end();
        assert!(ended.remaining_call_fuel < fuel);
        assert_eq!(checkpoint.remaining_call_fuel(), fuel);
        assert_eq!(restore_checkpoint(&checkpoint).remaining_call_fuel(), fuel);
        assert_eq!(checkpoint.step_count(), 1);
    }

    #[test]
    fn dropping_saved_state_changes_the_suffix() {
        let program = core(SOURCE);
        let mut session = start(&program, NormativeLimits::DEFAULT);
        session.step();
        session.step();
        let checkpoint = capture_checkpoint(&session);
        let expected = restore_checkpoint(&checkpoint).run_to_end();

        let mut no_hooks = restore_checkpoint(&checkpoint);
        no_hooks.world.hooks = Rc::default();
        assert_eq!(
            no_hooks.run_to_end().end,
            SessionStep::Stopped(EvalOutcome::Refused("hook-unbound".to_owned()))
        );

        let mut no_arms = restore_checkpoint(&checkpoint);
        no_arms.handle_arms = &[];
        assert!(no_arms.run_to_end().step_count < expected.step_count);

        let mut no_captures = restore_checkpoint(&checkpoint);
        no_captures.caller = Env::new();
        assert!(matches!(no_captures.run_to_end().end, SessionStep::Stopped(_)));

        let mut no_constants = restore_checkpoint(&checkpoint);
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
        let Some(Val::Step { tapes, .. }) = trace.last() else {
            panic!("expected a step");
        };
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
}
