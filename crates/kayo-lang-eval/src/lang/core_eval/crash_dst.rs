#![forbid(unsafe_code)]
//! Crash refinement of a `refinement` with a `crash` clause, by bounded exploration in `CoreEval`.
//!
//! A run of the implementation loses power at every step.
//! Each tape in `persist` keeps what its crash rule keeps, every other tape returns to its value at
//! the start of the run, and the implementation restarts in the `reboot` typestate.
//! After the automatic rules recover the state, the implementation must agree with the
//! specification before or after the call that the crash interrupted, or with the specification
//! after the last call when no call was running.

use super::expr::{eval_call_fn, eval_expr};
use super::machine::{
    INIT_RULE_NAME, StepTraceEntry, TraceEnd, coerced_tape, init_machine_state, invoke_input_rule,
    try_one_rule,
};
use super::stdlib::{coerce_type, val_eq};
use super::type_gen::TypeGen;
use super::{
    NormativeLimits, StepFlow, Val, World, closed_program, function_world_with_limits, with_mode,
};
use crate::lang::canonical::canonicalize_val;
use crate::lang::core_ir::{
    CoreCrashClause, CoreMachine, CoreProgram, CoreRefinement, CoreTape, CoreTy, Expr, FnDecl, Pat,
    RuleDecl, StatePat, TypeExpr, WhereClause, for_each_child,
};
use crate::lang::val::{Env, EvalFlow, StepVal};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::{self, Write as _};
use std::rc::Rc;

/// Nesting depth of generated values.
const SAMPLE_DEPTH: usize = 3;
/// Calls of one observed rule in the generated schedules.
const MAX_CALLS_PER_RULE: usize = 6;
/// Calls of one observed rule that come from tests; generated arguments fill the rest.
const MAX_TESTED_CALLS_PER_RULE: usize = 4;
/// Schedules of two calls per initial state, unless there are more pairs of rules.
const MAX_CALL_PAIRS: usize = 16;
/// Schedules of two calls per initial state when there are many pairs of rules.
const MAX_RULE_PAIRS: usize = 64;
/// Argument rows that combine used values, for one observed read rule with several inputs.
const MAX_PROBE_ROWS: usize = 64;
/// Generated faults that check whether a `faults` rule leaves faults out.
const FAULT_SAMPLES: usize = 64;
/// Specification states tried for one initial implementation state.
const MAX_SPEC_CANDIDATES: usize = 512;
/// Generated values of one specification tape.
const SPEC_TAPE_SAMPLES: usize = 16;
/// Failures listed for the first schedule that fails.
const MAX_FAILURES: usize = 16;
/// Repairs that extend a set of barriers by the next failure.
const MAX_REPAIR_ROUNDS: usize = 16;

/// Bounds of [`check_crash_refinement`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CrashRefinementConfig {
    /// Maximum number of crashes in one run.
    pub max_depth: usize,
    /// Maximum number of automatic steps until a run is quiescent after a boot or a call.
    pub max_boot_steps: usize,
    /// Maximum number of fault combinations at one crash point; more are sampled.
    pub max_images_per_point: usize,
    /// Maximum number of images over all crash points and depths.
    pub max_total_images: usize,
    /// Whether a recovered implementation takes another observed call before the next crash.
    ///
    /// The call itself is checked in both cases.
    pub check_multi_epoch: bool,
    /// Limits of each single evaluation.
    pub limits: NormativeLimits,
}

impl Default for CrashRefinementConfig {
    fn default() -> Self {
        Self {
            max_depth: 2,
            max_boot_steps: 32,
            max_images_per_point: 2048,
            max_total_images: 8192,
            check_multi_epoch: true,
            limits: NormativeLimits::DEFAULT,
        }
    }
}

/// Whether every fault at every reached crash point was applied.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CrashCoverageMode {
    /// Every listed fault was applied at every crash point of every checked schedule, and every
    /// check has a verdict.
    ///
    /// Generated faults check the list of a `faults` rule, which does not prove that the list is
    /// complete.
    Exhaustive,
    /// A bound of [`CrashRefinementConfig`], an infinite fault type or a `faults` rule left faults
    /// out, or some check has no verdict.
    Sampled,
}

/// Verdict of a crash check.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CrashStatus {
    /// Recovery was correct for every checked image.
    Passed,
    /// Recovery was not correct for some image, or an evaluation had a soundness fault.
    Failed,
    /// No image was checked, some evaluation ended without a verdict, or
    /// [`CrashRefinementConfig::max_total_images`] left images out.
    Inconclusive,
}

/// A place where the implementation needs a barrier.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BarrierSite {
    /// Implementation machine.
    pub machine: String,
    /// Rule after which the barrier is missing.
    pub before_rule: String,
    /// Automatic rule that must wait for the barrier; `None` when the barrier must precede the
    /// completion of the call or of the recovery.
    pub after_rule: Option<String>,
    /// Tape that the barrier flushes.
    pub barrier_tape: String,
    /// Rule of the tape's machine that flushes it.
    pub barrier_rule: String,
}

/// Cause of a [`CrashRefinementFailure`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CrashDiagnosis {
    /// The schedule passes every crash image, at every depth, once every barrier is inserted.
    MissingBarrier {
        /// Every required barrier, in the order of the failing runs; the repair fails or has no
        /// verdict without any one of them.
        sites: Vec<BarrierSite>,
        /// Images that the repaired schedule passed.
        verified_images: usize,
    },
    /// No barrier repairs the schedule, no barrier is declared, or the repair has no verdict.
    AtomicityOrRecovery {
        /// Why no missing barrier is reported.
        detail: String,
    },
    /// Recovery refused, did not become quiescent, or enabled no observed rule.
    RecoveryFailed {
        /// How recovery ended.
        detail: String,
    },
}

/// Steps between two crashes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CrashEpochTrace {
    /// Number of crashes before this epoch.
    pub incarnation: usize,
    /// Fault applied to each persistent tape at the start; empty for incarnation `0`.
    pub crash_faults: Vec<(String, Val)>,
    /// Steps of the epoch; the first is the initial state after the crash, named
    /// [`INIT_RULE_NAME`].
    ///
    /// All epochs but the last end at the crash. The last ends with the failing observed call.
    pub steps: Vec<StepTraceEntry>,
    /// Why the epoch ended.
    pub end: TraceEnd,
}

/// A single implementation-side tape mutation implicated in a crash refinement failure.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BlamedMutation {
    /// Incarnation in which the step executed.
    pub incarnation: usize,
    /// Step index within that incarnation's epoch trace.
    pub step_index: usize,
    /// Rule name that performed the mutation.
    pub rule_name: String,
    /// Tape name whose value changed at this step.
    pub tape: String,
    /// Whether this step occurred before the final crash (`true`) or during post-crash
    /// recovery (`false`).
    pub before_crash: bool,
}

/// Persistent tape state altered across a power-loss boundary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CrashTapeDelta {
    /// Persistent tape name.
    pub tape: String,
    /// Crash fault value applied to this tape.
    pub fault: Val,
    /// Tape value immediately before power loss.
    pub before_crash: Val,
    /// Tape value immediately after power loss (at reboot `__init__`).
    pub after_crash: Val,
}

/// Dual-slice blame linking pre-crash/recovery implementation mutations and crash-boundary state
/// deltas to the post-recovery specification divergence.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DualSliceBlame {
    /// Persistent tapes altered across the final crash boundary.
    pub lost_on_crash: Vec<CrashTapeDelta>,
    /// Implementation-side tape mutations along the counterexample that wrote to implicated tapes.
    pub impl_mutations: Vec<BlamedMutation>,
    /// Allowed specification tape snapshots against which post-recovery state diverged.
    pub allowed_spec_states: Vec<BTreeMap<String, Val>>,
    /// Human-readable summary connecting implementation mutations, crash loss, and spec divergence.
    pub explanation: String,
}

impl fmt::Display for DualSliceBlame {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.explanation)
    }
}

/// A crash image from which recovery does not refine the specification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CrashRefinementFailure {
    /// Refinement name.
    pub refinement: String,
    /// Number of crashes in the run.
    pub depth: usize,
    /// Index of the last step before the last crash, in its epoch.
    pub crash_step_index: usize,
    /// Rule of that step, or [`INIT_RULE_NAME`].
    pub crash_rule_name: String,
    /// Fault of the last crash for each persistent tape.
    pub faults: Vec<(String, Val)>,
    /// What the recovered implementation shows and what the specification allows.
    pub observed_mismatch: String,
    /// Cause of the failure.
    pub diagnosis: CrashDiagnosis,
    /// Dual-slice blame linking implementation-side mutations and crash deltas to the post-recovery
    /// specification divergence.
    pub dual_slice_blame: Option<DualSliceBlame>,
    /// The whole run, one entry per incarnation.
    pub epochs: Vec<CrashEpochTrace>,
}

/// Operational lifecycle phase of an interactive [`CrashSession`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CrashPhase {
    /// Implementation is online and accepts observed calls, automatic steps, barriers, or power
    /// loss.
    Up,
    /// Power has been cut; the next valid transition is [`CrashSession::reboot`].
    Down,
    /// Rebooted into the recovery typestate; automatic recovery rules step until quiescence.
    Recovering,
}

/// A declared crash barrier available in a [`CrashSession`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CrashBarrierSpec {
    /// Zero-based index to pass to [`CrashSession::insert_barrier`].
    pub index: usize,
    /// Persistent tape flushed by this barrier.
    pub tape: String,
    /// Rule of the tape's machine that performs the flush.
    pub rule: String,
}

/// One legal post-crash fault combination available from the current state of a [`CrashSession`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CrashFaultOption {
    /// Zero-based index to pass to [`CrashSession::power_loss`].
    pub index: usize,
    /// Per-persistent-tape fault values applied in this crash image.
    pub faults: Vec<(String, Val)>,
    /// Post-crash tapes that will take effect after power loss.
    pub resulting_tapes: BTreeMap<String, Val>,
    /// Post-crash typestate that will take effect after power loss.
    pub resulting_state: Val,
}

/// Result of comparing the implementation's current state against the allowed specification states.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CrashRefinementCheck {
    /// Implementation agrees with at least one allowed specification state.
    Agrees {
        /// Number of allowed specification runs that agree with the implementation.
        matching_spec_states: usize,
    },
    /// Implementation disagrees with every allowed specification state.
    Mismatch {
        /// Human-readable mismatch description.
        detail: String,
        /// Whether recovery settled in a state where no observed rule is enabled while the
        /// specification still enables at least one observed rule.
        recovery_stuck: bool,
    },
    /// Refinement check hit a resource limit or soundness fault.
    Undecided(String),
}

/// Specification tape bounds for an in-flight observed call in a [`CrashSession`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PendingCallSpecBounds {
    /// Allowed specification states immediately before the call started.
    pub pre_allowed: Vec<BTreeMap<String, Val>>,
    /// Allowed specification states once the call settles to quiescence.
    pub post_after: Vec<BTreeMap<String, Val>>,
    /// Allowed specification states if a crash interrupts the call in-flight (`pre_allowed ∪ post_after`).
    pub in_flight: Vec<BTreeMap<String, Val>>,
}

/// Outcome of [`CrashSession::invoke`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CrashInvokeOutcome {
    /// Trace entry recorded for the invoked input rule.
    pub step: StepTraceEntry,
    /// Value returned by the rule, if any.
    pub returned: Option<Val>,
    /// Whether the call is still in-flight (automatic rules remain enabled before quiescence).
    pub in_flight: bool,
}

/// Outcome of one [`CrashSession::step_auto`] call.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CrashAutoStep {
    /// One automatic rule fired.
    Stepped {
        /// Trace entry recorded for the automatic rule.
        step: Box<StepTraceEntry>,
        /// Whether the machine is now quiescent (and any pending call has settled).
        settled: bool,
    },
    /// No automatic rule is enabled.
    Quiescent,
}

/// Outcome of [`CrashSession::settle_recovery`] (or the final [`CrashSession::step_recovery`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CrashRecoveryOutcome {
    /// Number of automatic recovery steps taken in this incarnation.
    pub steps_taken: usize,
    /// Refinement verdict comparing the recovered state with the allowed specification states.
    pub refinement: CrashRefinementCheck,
}

/// Outcome of one [`CrashSession::step_recovery`] call.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CrashRecoveryStep {
    /// One automatic recovery rule fired; session remains in [`CrashPhase::Recovering`].
    Stepped(Box<StepTraceEntry>),
    /// Recovery reached quiescence and transitioned [`CrashPhase::Recovering`] ->
    /// [`CrashPhase::Up`].
    Settled(CrashRecoveryOutcome),
}

/// Error returned by [`CrashSession`] operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CrashSessionError {
    /// Setup error (unknown refinement, missing `crash` clause, unresolved initial state, etc.).
    Setup(String),
    /// Method is not valid in the session's current [`CrashPhase`].
    InvalidPhase {
        /// Current session phase.
        current: CrashPhase,
        /// Description of expected phase(s).
        expected: &'static str,
    },
    /// Cannot invoke a new observed operation while a previous call is still in-flight.
    CallInFlight {
        /// Name of the call currently in-flight.
        rule: String,
    },
    /// Both implementation and specification refused the invoked call.
    BothRefused {
        /// Formatted call that both machines refused.
        call: String,
    },
    /// Implementation diverged from specification on an uncrashed call or auto-settle.
    RefinementMismatch {
        /// Human-readable mismatch description.
        detail: String,
    },
    /// Recovery refused or exceeded [`CrashRefinementConfig::max_boot_steps`].
    RecoveryFailed {
        /// Failure detail.
        detail: String,
    },
    /// Invalid barrier index or name.
    InvalidBarrier(String),
    /// Invalid crash fault index.
    InvalidFaultIndex {
        /// Requested fault index.
        index: usize,
        /// Number of legal fault options available.
        available: usize,
    },
    /// Operation hit a resource limit or undecided condition.
    Undecided(String),
    /// Evaluation hit a soundness fault.
    SoundnessFault(String),
}

impl fmt::Display for CrashSessionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Setup(msg) => write!(f, "crash session setup failed: {msg}"),
            Self::InvalidPhase { current, expected } => {
                write!(f, "invalid crash phase {current:?}: expected {expected}")
            }
            Self::CallInFlight { rule } => {
                write!(f, "call `{rule}` is still in-flight; settle automatic steps first")
            }
            Self::BothRefused { call } => write!(f, "both machines refused {call}"),
            Self::RefinementMismatch { detail } => write!(f, "refinement mismatch: {detail}"),
            Self::RecoveryFailed { detail } => write!(f, "recovery failed: {detail}"),
            Self::InvalidBarrier(msg) => write!(f, "invalid barrier: {msg}"),
            Self::InvalidFaultIndex { index, available } => {
                write!(f, "fault index {index} out of bounds ({available} available)")
            }
            Self::Undecided(msg) => write!(f, "undecided: {msg}"),
            Self::SoundnessFault(msg) => write!(f, "soundness fault: {msg}"),
        }
    }
}

impl std::error::Error for CrashSessionError {}

/// Result of [`check_crash_refinement`].
///
/// The check stops after the first schedule and depth that fail.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CrashRefinementReport {
    /// Refinement name.
    pub refinement: String,
    /// Implementation machine.
    pub impl_machine: String,
    /// Specification machine.
    pub spec_machine: String,
    /// Verdict.
    pub status: CrashStatus,
    /// Whether faults were left out.
    pub coverage: CrashCoverageMode,
    /// Schedules of observed calls that were crashed.
    pub traces_checked: usize,
    /// Distinct post-crash states from which recovery ran.
    pub images_checked: usize,
    /// Post-crash states skipped because an equal one was checked.
    pub images_pruned_duplicates: usize,
    /// Images after one crash.
    pub depth1_images: usize,
    /// Images after two or more crashes.
    pub depth2_images: usize,
    /// Faults, crash points and images that have no verdict.
    pub images_undecided: usize,
    /// Failures of the first schedule that fails, at the smallest depth that fails.
    pub failures: Vec<CrashRefinementFailure>,
    /// The first evaluation that stopped at [`EvalOutcome::SoundnessFault`].
    ///
    /// The verdict is then [`CrashStatus::Failed`], whatever the other evidence is.
    ///
    /// [`EvalOutcome::SoundnessFault`]: super::EvalOutcome::SoundnessFault
    pub soundness_fault: Option<String>,
    /// What was not checked, and why.
    pub skipped_reasons: Vec<String>,
}

type Tapes = BTreeMap<String, Val>;
/// Rule name and arguments.
type Call = (String, Vec<Val>);
/// Harvested initial tapes and input call script from a test.
type HarvestedRun = (Tapes, Vec<Call>);

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct Config {
    tapes: Tapes,
    state: Val,
}

/// Why a step was not taken.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Halt {
    /// No rule matches.
    Disabled,
    Refused(String),
    /// More automatic steps than [`CrashRefinementConfig::max_boot_steps`].
    Divergent(usize),
    /// A resource limit.
    Undecided(String),
    /// Also kept in [`Evaluator::fault`], which decides the verdict.
    SoundnessFault(String),
}

impl fmt::Display for Halt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Disabled => f.write_str("not enabled"),
            Self::Refused(code) => write!(f, "refused ({code})"),
            Self::Divergent(max) => {
                write!(f, "StuckOrDivergentRecovery: not quiescent after {max} automatic steps")
            }
            Self::Undecided(reason) => write!(f, "undecided ({reason})"),
            Self::SoundnessFault(reason) => write!(f, "soundness fault ({reason})"),
        }
    }
}

impl From<&Halt> for TraceEnd {
    fn from(halt: &Halt) -> Self {
        match halt {
            Halt::Disabled => Self::Refused("input-rule-not-enabled".to_owned()),
            Halt::Refused(code) => Self::Refused(code.clone()),
            Halt::Divergent(_) => Self::Incomplete(halt.to_string()),
            Halt::Undecided(reason) => Self::Incomplete(reason.clone()),
            Halt::SoundnessFault(reason) => Self::SoundnessFault(reason.clone()),
        }
    }
}

struct Fired {
    config: Config,
    event: Val,
    returned: Option<Val>,
}

/// Evaluation worlds of one check; every evaluation starts with full fuel.
struct Evaluator<'a> {
    program: &'a CoreProgram,
    functions: World<'a>,
    rules: World<'a>,
    queries: World<'a>,
    /// The first soundness fault of any evaluation, including those whose result is not used.
    fault: RefCell<Option<String>>,
}

impl<'a> Evaluator<'a> {
    fn new(program: &'a CoreProgram, limits: NormativeLimits) -> Self {
        let functions = function_world_with_limits(program, &BTreeMap::new(), limits);
        Self {
            program,
            rules: with_mode(&functions, 1),
            queries: with_mode(&functions, 2),
            functions,
            fault: RefCell::new(None),
        }
    }

    fn refuel(&self) {
        self.functions.call_fuel.set(self.functions.limits.call_fuel);
        self.functions.cst_nodes.borrow_mut().clear();
        self.functions.last_node_id.set(None);
    }

    fn function(&self, f: &FnDecl, args: Vec<Val>) -> Result<Val, Halt> {
        self.refuel();
        self.value(eval_call_fn(f, args, &Env::new(), &self.functions))
    }

    fn closed(&self, e: &Expr) -> Option<Val> {
        self.refuel();
        self.value(eval_expr(e, &self.queries, &mut Env::new())).ok()
    }

    fn fault(&self, reason: String) -> Halt {
        self.fault.borrow_mut().get_or_insert_with(|| reason.clone());
        Halt::SoundnessFault(reason)
    }

    fn value(&self, flow: EvalFlow) -> Result<Val, Halt> {
        match flow {
            EvalFlow::Ok(v) => Ok(v),
            EvalFlow::Refused(code) => Err(Halt::Refused(code)),
            EvalFlow::Incomplete(reason) => Err(Halt::Undecided(reason)),
            EvalFlow::SoundnessFault(reason) => Err(self.fault(reason)),
            EvalFlow::PropNone => Ok(Val::None),
            EvalFlow::PropErr(e) => Ok(Val::Err(Box::new(e))),
        }
    }

    fn stepped(&self, flow: StepFlow) -> Result<Fired, Halt> {
        match flow {
            StepFlow::Stepped(step) => Ok(Fired {
                config: Config {
                    tapes: step.tapes,
                    state: step.state,
                },
                event: step.event,
                returned: step.returned,
            }),
            StepFlow::Stuck => Err(Halt::Disabled),
            StepFlow::Refused(code) if code == "input-rule-not-enabled" => Err(Halt::Disabled),
            StepFlow::Refused(code) => Err(Halt::Refused(code)),
            StepFlow::Incomplete(reason) => Err(Halt::Undecided(reason)),
            StepFlow::SoundnessFault(reason) => Err(self.fault(reason)),
        }
    }

    /// Coerces `v` to the type of the tape `t` of `m`; `None` after a soundness fault.
    fn tape(&self, m: &CoreMachine, t: &CoreTape, v: Val) -> Option<Val> {
        let coerced = coerced_tape(m, t, v, &self.functions).map_err(EvalFlow::from);
        self.value(coerced.map_or_else(|stop| stop, EvalFlow::Ok)).ok()
    }
}

fn is_trace_of(e: &Expr, machine: &CoreMachine) -> bool {
    matches!(e.ty(), CoreTy::Trace(m) if m.name == machine.name)
}

/// One machine of the refinement.
struct Subject<'a> {
    machine: &'a CoreMachine,
}

impl<'a> Subject<'a> {
    const fn new(machine: &'a CoreMachine) -> Self {
        Self { machine }
    }

    fn input_rule(&self, name: &str) -> Option<&'a RuleDecl> {
        self.machine
            .rules
            .iter()
            .find(|r| r.name == name && !r.is_autonomous())
    }

    fn call(&self, eval: &Evaluator<'_>, from: &Config, (rule, args): &Call) -> Result<Fired, Halt> {
        eval.refuel();
        eval.stepped(invoke_input_rule(
            self.machine,
            rule,
            args.clone(),
            &from.tapes,
            &from.state,
            &eval.queries,
        ))
    }

    /// The first enabled automatic rule, in declaration order.
    fn automatic(
        &self,
        eval: &Evaluator<'_>,
        from: &Config,
    ) -> Result<Option<(&'a str, Fired)>, Halt> {
        for r in self.machine.rules.iter().filter(|r| r.is_autonomous()) {
            eval.refuel();
            let flow = try_one_rule(
                self.machine,
                r,
                &from.tapes,
                &from.state,
                &Env::new(),
                &eval.rules,
            );
            match eval.stepped(flow) {
                Err(Halt::Disabled) => {}
                other => return other.map(|fired| Some((r.name.as_str(), fired))),
            }
        }
        Ok(None)
    }

    fn step(&self, config: &Config, event: Val) -> Val {
        Val::step(StepVal {
            machine: self.machine.name.clone(),
            tapes: config.tapes.clone(),
            state: config.state.clone(),
            event,
        })
    }

    /// The argument of a `map` parameter of type `ty`: the trace, or its last state.
    fn map_argument(&self, trace: &[Val], config: &Config, ty: &TypeExpr) -> Val {
        if matches!(ty, TypeExpr::Trace(_)) {
            return Val::List(trace.to_vec().into());
        }
        let mut fields = config.tapes.clone();
        if !self.machine.states.is_empty() {
            fields.insert("__state".to_owned(), config.state.clone());
        }
        Val::structure(format!("{}__Inst", self.machine.name), fields)
    }

    fn initial(&self, eval: &Evaluator<'_>, tapes: Tapes) -> Config {
        Config {
            tapes: self.coerced(eval, tapes),
            state: init_machine_state(self.machine, &eval.program.machines),
        }
    }

    fn coerced(&self, eval: &Evaluator<'_>, tapes: Tapes) -> Tapes {
        tapes
            .into_iter()
            .filter_map(|(name, v)| {
                let v = match self.machine.tapes.iter().find(|t| t.name == name) {
                    Some(t) => eval.tape(self.machine, t, v)?,
                    None => v,
                };
                Some((name, v))
            })
            .collect()
    }
}

fn params(r: &RuleDecl) -> Vec<&TypeExpr> {
    r.input
        .iter()
        .chain(&r.extra_inputs)
        .map(|(_, ty)| ty)
        .collect()
}

/// Machine of a tape with a machine type.
fn instance_machine<'a>(program: &'a CoreProgram, ty: &'a TypeExpr) -> Option<&'a str> {
    match ty.unrestricted() {
        TypeExpr::Named(n, _) => {
            Some(program.origins.machine_inst(n).map_or(n, |inst| &inst.machine))
        }
        _ => None,
    }
}

/// A rule of the machine on an implementation tape, run through its pure helper function.
struct TapeRule<'a> {
    tape: &'a str,
    rule: &'a str,
    helper: &'a FnDecl,
}

impl<'a> TapeRule<'a> {
    fn resolve(
        program: &'a CoreProgram,
        imp: &'a CoreMachine,
        tape: &'a str,
        rule: &'a str,
    ) -> Result<Self, String> {
        let ty = imp.tapes.iter().find(|t| t.name == tape).map(|t| &t.ty);
        let machine = ty
            .and_then(|ty| instance_machine(program, ty))
            .ok_or_else(|| format!("`{}` has no machine tape `{tape}`", imp.name))?;
        let fires = |f: &&FnDecl| program.origins.rule_helper(&f.name) == Some((machine, rule));
        let helper = program.fns.iter().find(fires);
        helper
            .map(|helper| Self { tape, rule, helper })
            .ok_or_else(|| format!("`{machine}` has no executable rule `{rule}`"))
    }

    /// The tape value after the rule and the value the rule returns.
    fn apply(&self, eval: &Evaluator<'_>, tape: &Val, args: Vec<Val>) -> Result<(Val, Val), Halt> {
        let args = std::iter::once(tape.clone()).chain(args).collect();
        let out = eval.function(self.helper, args)?;
        let (out, ty) = match (&self.helper.ret_ty, out) {
            (TypeExpr::Option(_), Val::None) => return Err(Halt::Disabled),
            (TypeExpr::Option(ty), Val::Some(v)) => (*v, &**ty),
            (ty, v) => (v, ty),
        };
        Ok(match (ty, out) {
            (TypeExpr::Tuple(..), Val::Tuple(tape, returned)) => (*tape, *returned),
            (_, tape) => (tape, Val::Unit),
        })
    }
}

/// Where a value in a rule comes from.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Origin {
    /// No branch yet; the neutral element of [`Origin::join`].
    Bottom,
    Other,
    /// Tape number `tape` after `mutations` mutating calls (`lost` when joined with an unknown origin).
    Tape {
        tape: usize,
        mutations: usize,
        lost: bool,
    },
    Pair(Box<Origin>, Box<Origin>),
}

impl Origin {
    fn pair(a: Self, b: Self) -> Self {
        Self::Pair(Box::new(a), Box::new(b))
    }

    /// The first tape in the value.
    fn tape(&self) -> Option<(usize, usize, bool)> {
        match self {
            Self::Bottom | Self::Other => None,
            Self::Tape {
                tape,
                mutations,
                lost,
            } => Some((*tape, *mutations, *lost)),
            Self::Pair(a, b) => a.tape().or_else(|| b.tape()),
        }
    }

    /// Ensures any occurrence of `target_tape` carries at least `min_mutations` (preserving `lost`).
    fn raise_tape(self, target_tape: usize, min_mutations: usize, extra_lost: bool) -> Self {
        match self {
            Self::Tape {
                tape,
                mutations,
                lost,
            } if tape == target_tape => Self::Tape {
                tape,
                mutations: mutations.max(min_mutations),
                lost: lost || extra_lost,
            },
            Self::Pair(a, b) => Self::pair(
                a.raise_tape(target_tape, min_mutations, extra_lost),
                b.raise_tape(target_tape, min_mutations, extra_lost),
            ),
            other => other,
        }
    }

    /// The value of a branch: the origin with more mutations.
    ///
    /// A choice between a tape and any other value is at least one mutation and marks `lost = true`.
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Bottom, known) | (known, Self::Bottom) => known,
            (Self::Other, Self::Other) => Self::Other,
            (Self::Pair(a, b), Self::Pair(c, d)) => Self::pair(a.join(*c), b.join(*d)),
            (Self::Pair(a, b), Self::Other) | (Self::Other, Self::Pair(a, b)) => {
                Self::pair(a.join(Self::Other), b.join(Self::Other))
            }
            (
                Self::Tape {
                    tape,
                    mutations,
                    lost,
                },
                other,
            )
            | (
                other,
                Self::Tape {
                    tape,
                    mutations,
                    lost,
                },
            ) => {
                let (same, others, other_lost) = match other {
                    Self::Tape {
                        tape: of,
                        mutations,
                        lost,
                    } => (of == tape, mutations, lost),
                    other => match other.tape() {
                        Some((_, n, l)) => (false, n, l),
                        None => (false, 0, true),
                    },
                };
                Self::Tape {
                    tape,
                    mutations: mutations.max(others).max(usize::from(!same)),
                    lost: lost || other_lost || !same,
                }
            }
        }
    }

    /// The value after an unknown number of repetitions of the step from `before` to `self`.
    fn repeated(self, before: &Self) -> Self {
        match (self, before) {
            (Self::Pair(a, b), Self::Pair(c, d)) => Self::pair(a.repeated(c), b.repeated(d)),
            (
                Self::Tape {
                    tape,
                    mutations,
                    lost,
                },
                before,
            ) if before.tape().is_none_or(|(_, n, _)| n < mutations) => Self::Tape {
                tape,
                mutations: mutations + 1,
                lost,
            },
            (same, _) => same,
        }
    }
}

type Origins = HashMap<u32, Origin>;

/// Static count of the calls in one rule that change a tape.
///
/// The count is the maximum over the branches of the rule.
struct Mutations<'a> {
    program: &'a CoreProgram,
    /// Result of [`Self::changes`]; `2` during the analysis, because a cycle may repeat a change.
    known: RefCell<HashMap<(String, String), usize>>,
    /// Functions whose bodies are being followed.
    active: RefCell<Vec<String>>,
}

impl<'a> Mutations<'a> {
    fn new(program: &'a CoreProgram) -> Self {
        Self {
            program,
            known: RefCell::default(),
            active: RefCell::default(),
        }
    }

    /// Whether `rule` changes a tape or the state of `machine`.
    fn mutates(&self, machine: &str, rule: &str) -> bool {
        self.changes(machine, rule) > 0
    }

    /// Mutations that one call of `rule` performs on a tape of type `machine`.
    ///
    /// The changes of machine tapes add up.
    /// All other changes of `machine` together are one mutation, and count only when `rule`
    /// changes no machine tape.
    fn changes(&self, machine: &str, rule: &str) -> usize {
        let key = (machine.to_owned(), rule.to_owned());
        if let Some(known) = self.known.borrow().get(&key) {
            return *known;
        }
        self.known.borrow_mut().insert(key.clone(), 2);
        let found = self.program.machines.iter().find(|m| m.name == machine);
        let found = found.and_then(|m| Some((m, m.rules.iter().find(|r| r.name == rule)?)));
        let changes = found.map_or(1, |(m, r)| {
            let tapes = self.tape_changes(m, r);
            let nested = tapes.iter().filter(|(name, _)| self.is_machine_tape(m, name));
            let nested: usize = nested.map(|(_, n)| n).sum();
            let any = changes_state(r) || tapes.iter().any(|(_, n)| *n > 0);
            nested.max(usize::from(any))
        });
        self.known.borrow_mut().insert(key, changes);
        changes
    }

    fn is_machine_tape(&self, machine: &CoreMachine, tape: &str) -> bool {
        let tape = machine.tapes.iter().find(|t| t.name == tape);
        tape.and_then(|t| instance_machine(self.program, &t.ty))
            .is_some_and(|of| self.program.machines.iter().any(|m| m.name == of))
    }

    /// Changes of each tape that `rule` writes.
    ///
    /// For a value of unknown origin, the mutations of all calls of the tape's machine in `rule` add up.
    fn tape_changes(&self, machine: &CoreMachine, rule: &RuleDecl) -> Vec<(String, usize)> {
        let index = |name: &str| machine.tapes.iter().position(|t| t.name == name);
        let fresh = |tape: usize| Origin::Tape {
            tape,
            mutations: 0,
            lost: false,
        };
        let mut env = Origins::new();
        for (i, tape) in machine.tapes.iter().enumerate() {
            if let Some(id) = rule.inputs.get(&tape.name) {
                env.insert(*id, fresh(i));
            }
        }
        for diff in &rule.diffs {
            if let Some(i) = index(&diff.tape) {
                bind(&diff.pat, &fresh(i), &mut env);
            }
        }
        for clause in &rule.where_clauses {
            if let WhereClause::Let(pat, e) = clause {
                let origin = self.origin(e, &mut env);
                bind(pat, &origin, &mut env);
            }
        }
        let mut out = Vec::new();
        for diff in &rule.diffs {
            let Some(after) = &diff.after else {
                continue;
            };
            let fallback = || {
                let tape = machine.tapes.iter().find(|t| t.name == diff.tape);
                tape.map_or(0, |t| self.calls_on(&t.ty, rule))
            };
            let changes = match self.origin(after, &mut env) {
                Origin::Tape {
                    tape,
                    mutations,
                    lost,
                } if Some(tape) == index(&diff.tape) => {
                    if lost && self.is_machine_tape(machine, &diff.tape) {
                        mutations.max(fallback())
                    } else {
                        mutations
                    }
                }
                _ => fallback().max(1),
            };
            out.push((diff.tape.clone(), changes));
        }
        out
    }

    /// Mutations of all calls of the tape machine `ty` reachable from `rule` (including callee fns).
    /// Calls inside a `ListFold` body or recursive cycle count as at least two mutations.
    fn calls_on(&self, ty: &TypeExpr, rule: &RuleDecl) -> usize {
        fn visit_expr(
            this: &Mutations<'_>,
            of: &str,
            e: &Expr,
            in_loop: bool,
            visiting_fns: &mut Vec<String>,
            memo: &mut HashMap<(String, bool), usize>,
        ) -> (usize, usize) {
            match e {
                Expr::ListFold {
                    list, init, body, ..
                } => {
                    let (a, la) = visit_expr(this, of, list, in_loop, visiting_fns, memo);
                    let (b, lb) = visit_expr(this, of, init, in_loop, visiting_fns, memo);
                    let (c, lc) = visit_expr(this, of, body, true, visiting_fns, memo);
                    return (a + b + c, la.min(lb).min(lc));
                }
                Expr::Call { callee, args, .. } => {
                    let mut total = 0;
                    let mut low = usize::MAX;
                    for arg in args {
                        let (n, l) = visit_expr(this, of, arg, in_loop, visiting_fns, memo);
                        total += n;
                        low = low.min(l);
                    }
                    if let Some((machine, name)) = this.program.origins.rule_helper(callee) {
                        if machine == of {
                            let n = this.changes(machine, name);
                            total += if in_loop && n > 0 { n.max(2) } else { n };
                        }
                        return (total, low);
                    }
                    if let Some((machine, name)) = this.program.origins.fired_rule(callee)
                        && machine == of
                    {
                        let n = this.changes(machine, name);
                        total += if in_loop && n > 0 { n.max(2) } else { n };
                        return (total, low);
                    }
                    if let Some(f) = this.program.fns.iter().find(|f| f.name == *callee) {
                        if let Some(pos) = visiting_fns.iter().position(|name| name == callee) {
                            if f.params.iter().any(|p| instance_machine(this.program, &p.ty) == Some(of)) {
                                total += 2;
                            }
                            low = low.min(pos);
                        } else if let Some(&cached) = memo.get(&(callee.clone(), in_loop)) {
                            total += cached;
                        } else {
                            let my_pos = visiting_fns.len();
                            visiting_fns.push(callee.clone());
                            let (n, l) =
                                visit_expr(this, of, &f.body, in_loop, visiting_fns, memo);
                            visiting_fns.pop();
                            if l >= my_pos {
                                memo.insert((callee.clone(), in_loop), n);
                            } else {
                                low = low.min(l);
                            }
                            total += n;
                        }
                    }
                    return (total, low);
                }
                _ => {}
            }
            let mut total = 0;
            let mut low = usize::MAX;
            for_each_child(e, &mut |child| {
                let (n, l) = visit_expr(this, of, child, in_loop, visiting_fns, memo);
                total += n;
                low = low.min(l);
            });
            (total, low)
        }
        let Some(of) = instance_machine(self.program, ty) else {
            return 0;
        };
        if !self.program.machines.iter().any(|m| m.name == of) {
            return 0;
        }
        let mut calls = 0;
        let mut visiting_fns = Vec::new();
        let mut memo = HashMap::new();
        rule.for_each_expr(|e| {
            calls += visit_expr(self, of, e, false, &mut visiting_fns, &mut memo).0;
        });
        calls
    }

    fn origin(&self, e: &Expr, env: &mut Origins) -> Origin {
        match e {
            Expr::Var(v, _) => env.get(&v.id).cloned().unwrap_or(Origin::Other),
            Expr::Some(e, _) | Expr::Ok(e, _) | Expr::Try(e, ..) => self.origin(e, env),
            Expr::Tuple(a, b, _) => Origin::pair(self.origin(a, env), self.origin(b, env)),
            Expr::Let {
                pat, value, body, ..
            } => {
                let value = self.origin(value, env);
                bind(pat, &value, env);
                self.origin(body, env)
            }
            Expr::If {
                then_br, else_br, ..
            } => self.origin(then_br, env).join(self.origin(else_br, env)),
            Expr::Match {
                scrutinee, arms, ..
            } => {
                let scrutinee = self.origin(scrutinee, env);
                arms.iter().fold(Origin::Bottom, |out, (pat, body)| {
                    bind(pat, &scrutinee, env);
                    out.join(self.origin(body, env))
                })
            }
            Expr::Assert {
                rest: Some(rest), ..
            } => self.origin(rest, env),
            Expr::Field { base, field, .. } => match (self.origin(base, env), field.as_str()) {
                (Origin::Pair(a, _), "0") => *a,
                (Origin::Pair(_, b), "1") => *b,
                _ => Origin::Other,
            },
            Expr::StructLit {
                base: Some(base), ..
            } => match self.origin(base, env) {
                Origin::Tape {
                    tape,
                    mutations,
                    lost,
                } => Origin::Tape {
                    tape,
                    mutations: mutations + 1,
                    lost,
                },
                other => other,
            },
            Expr::ListFold {
                init,
                acc_var,
                body,
                ..
            } => {
                let before = self.origin(init, env);
                env.insert(acc_var.id, before.clone());
                let after = self.origin(body, env).repeated(&before);
                before.join(after)
            }
            Expr::Call { callee, args, .. } => {
                let args = args.iter().map(|a| self.origin(a, env)).collect();
                self.call(callee, args)
            }
            _ => Origin::Other,
        }
    }

    fn call(&self, callee: &str, args: Vec<Origin>) -> Origin {
        let Some((tape, mutations, lost)) = args.iter().find_map(Origin::tape) else {
            return Origin::Other;
        };
        let rule = self.program.origins.rule_helper(callee).and_then(|(machine, rule)| {
            let machine = self.program.machines.iter().find(|m| m.name == machine)?;
            Some((machine, machine.rules.iter().find(|r| r.name == rule)?))
        });
        if let Some((machine, rule)) = rule {
            let after = Origin::Tape {
                tape,
                mutations: mutations + self.changes(&machine.name, &rule.name),
                lost,
            };
            return match &rule.ret_ty {
                None | Some(TypeExpr::Unit) => after,
                Some(_) => Origin::pair(after, Origin::Other),
            };
        }
        if self.active.borrow().iter().any(|f| f == callee) {
            return Origin::Tape {
                tape,
                mutations: mutations + 1,
                lost,
            };
        }
        let Some(f) = self.program.fns.iter().find(|f| f.name == callee) else {
            return Origin::Other;
        };
        let handle_added = (self.program.origins.fired_rule(callee))
            .and_then(|(cpu, method)| {
                let (inst_tape, inst_mut, inst_lost) = args.first()?.tape()?;
                Some((inst_tape, inst_mut + self.changes(cpu, method), inst_lost))
            });
        self.active.borrow_mut().push(callee.to_owned());
        let mut env = f.params.iter().map(|p| p.id).zip(args).collect();
        let out = self.origin(&f.body, &mut env);
        self.active.borrow_mut().pop();
        match handle_added {
            Some((inst_tape, min_mut, inst_lost)) => out.raise_tape(inst_tape, min_mut, inst_lost),
            None => out,
        }
    }
}

/// Records the origin of every variable that `pat` binds to a tape.
fn bind(pat: &Pat, origin: &Origin, env: &mut Origins) {
    match (pat, origin) {
        (Pat::Bind(v), _) => {
            env.insert(v.id, origin.clone());
        }
        (Pat::At(v, inner), _) => {
            env.insert(v.id, origin.clone());
            bind(inner, origin, env);
        }
        (Pat::Some(inner) | Pat::Ok(inner), _) => bind(inner, origin, env),
        (Pat::Or(a, b), _) => {
            bind(a, origin, env);
            bind(b, origin, env);
        }
        (Pat::Tuple(a, b), Origin::Pair(x, y)) => {
            bind(a, x, env);
            bind(b, y, env);
        }
        _ => {}
    }
}

/// Whether the typestate transition of `rule` is not `S -> S`.
fn changes_state(rule: &RuleDecl) -> bool {
    rule.state_trans.as_ref().is_some_and(|t| {
        !matches!(
            (&t.from, &t.to),
            (StatePat::Unit(from), Expr::QualCall { op, args: None, .. }) if from == op
        )
    })
}

struct Medium<'a> {
    persist: TapeRule<'a>,
    faults: Option<TapeRule<'a>>,
    /// Generated faults that check the list of [`Self::faults`].
    samples: Vec<Val>,
    /// Candidate faults that do not depend on the tape value.
    fixed: Vec<Val>,
    /// Whether [`Self::fixed`] leaves values of the fault type out.
    sampled: bool,
}

/// A state of the specification and the trace that reaches it.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct SpecRun {
    trace: Vec<Val>,
    config: Config,
}

/// Places where a repaired run executes barrier `barrier`: between the rule `after` and the
/// automatic rule `before`, or between `after` and quiescence.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Site {
    after: String,
    before: Option<String>,
    barrier: usize,
}

trait SiteKey {
    fn site_key(&self) -> (&str, Option<&str>, usize);
}

impl SiteKey for Site {
    fn site_key(&self) -> (&str, Option<&str>, usize) {
        (self.after.as_str(), self.before.as_deref(), self.barrier)
    }
}

impl SiteKey for (&str, Option<&str>, usize) {
    fn site_key(&self) -> (&str, Option<&str>, usize) {
        *self
    }
}

impl PartialEq for dyn SiteKey + '_ {
    fn eq(&self, other: &Self) -> bool {
        self.site_key() == other.site_key()
    }
}

impl Eq for dyn SiteKey + '_ {}

impl PartialOrd for dyn SiteKey + '_ {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for dyn SiteKey + '_ {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.site_key().cmp(&other.site_key())
    }
}

impl<'a> std::borrow::Borrow<dyn SiteKey + 'a> for Site {
    fn borrow(&self) -> &(dyn SiteKey + 'a) {
        self
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Repair {
    At(BTreeSet<Site>),
    /// Every barrier after every step.
    Everywhere,
}

impl Repair {
    const fn none() -> Self {
        Self::At(BTreeSet::new())
    }

    fn is_empty(&self) -> bool {
        matches!(self, Self::At(sites) if sites.is_empty())
    }

    fn contains(&self, after: &str, before: Option<&str>, barrier: usize) -> bool {
        match self {
            Self::Everywhere => true,
            Self::At(sites) if sites.is_empty() => false,
            Self::At(sites) => sites.contains(&(after, before, barrier) as &dyn SiteKey),
        }
    }
}

/// Steps of the implementation since its last boot.
#[derive(Clone)]
struct Epoch {
    steps: Vec<StepTraceEntry>,
    config: Config,
}

impl Epoch {
    fn boot(imp: &Subject<'_>, config: Config) -> Self {
        let mut epoch = Self {
            steps: Vec::new(),
            config: config.clone(),
        };
        epoch.push(imp, INIT_RULE_NAME, Vec::new(), config, Val::None);
        epoch
    }

    fn push(&mut self, imp: &Subject<'_>, rule: &str, inputs: Vec<Val>, config: Config, event: Val) {
        let emitted_events = match &event {
            Val::Some(v) => vec![(**v).clone()],
            _ => Vec::new(),
        };
        self.steps.push(StepTraceEntry {
            step_index: self.steps.len(),
            rule_name: rule.to_owned(),
            inputs,
            state_after: imp.step(&config, event),
            emitted_events,
        });
        self.config = config;
    }

    fn trace(&self) -> Vec<Val> {
        self.steps.iter().map(|s| s.state_after.clone()).collect()
    }

    fn tape(&self, step: usize, name: &str) -> Option<&Val> {
        match &self.steps[step].state_after {
            Val::Step(s) => s.tapes.get(name),
            _ => None,
        }
    }
}

/// A step after which the power is cut.
struct CrashPoint {
    step: usize,
    /// States of the specification that recovery may show.
    allowed: Rc<Vec<SpecRun>>,
    /// Position in the schedule of the next call after recovery.
    next_call: usize,
}

/// An epoch with the crash points to explore.
struct Segment {
    /// Epochs that ended in a crash.
    earlier: Rc<Vec<CrashEpochTrace>>,
    /// Faults of the crash before this epoch.
    faults: Vec<(String, Val)>,
    epoch: Epoch,
    points: Vec<CrashPoint>,
}

/// A run of the implementation before any crash.
struct Schedule {
    init: Rc<Config>,
    spec: Rc<SpecRun>,
    calls: Vec<Call>,
}

/// Initial states of both machines and the calls of the tests that start there.
type Start = (Rc<Config>, Rc<SpecRun>, UniqueVec<Vec<Call>>);

struct Image {
    faults: Vec<(String, Val)>,
    config: Config,
}

fn step_tape<'a>(step: &'a StepTraceEntry, name: &str) -> Option<&'a Val> {
    match &step.state_after {
        Val::Step(s) => s.tapes.get(name),
        _ => None,
    }
}

/// A failing image before its diagnosis.
struct Found {
    depth: usize,
    crash_step_index: usize,
    crash_rule_name: String,
    faults: Vec<(String, Val)>,
    mismatch: String,
    recovery_failed: bool,
    allowed: Rc<Vec<SpecRun>>,
    epochs: Vec<CrashEpochTrace>,
}

/// In-flight observed call tracking allowed specification runs before, during, and after the call.
#[derive(Clone)]
struct PendingCall {
    call: Call,
    pre_allowed: Rc<Vec<SpecRun>>,
    post_after: Rc<Vec<SpecRun>>,
    in_flight: Rc<Vec<SpecRun>>,
    spec_undecided: Option<String>,
    auto_steps_taken: usize,
}

/// Reboot configuration and allowed specification runs of an image.
type ImageKey = (Config, Rc<Vec<SpecRun>>);

/// Why a call has no agreeing result on both sides.
enum Rejected {
    /// Both machines refuse the call.
    BothRefused,
    Mismatch(Box<Mismatch>),
    /// A resource limit.
    Undecided(String),
}

/// A call on which the machines disagree.
struct Mismatch {
    detail: String,
    /// The implementation up to the disagreement.
    epoch: Epoch,
    end: TraceEnd,
}

#[derive(Default)]
struct Tally {
    images: usize,
    pruned: usize,
    depth1: usize,
    deeper: usize,
    images_undecided: usize,
    sampled: bool,
    exhausted: bool,
    /// Whether a `faults` rule leaves out a fault that its `persist` rule accepts.
    unlisted: bool,
    /// Media and tape values whose fault lists were checked.
    listed: HashSet<(usize, Val)>,
    /// Next calls and depths with which an image was checked.
    seen: HashMap<ImageKey, Vec<(Vec<Call>, usize)>>,
    /// How the last schedule differs from the specification without a crash.
    diverged: Option<String>,
    undecided: BTreeSet<String>,
    skipped: BTreeSet<String>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Admit {
    Admitted,
    Duplicate,
    Exhausted,
}

impl Tally {
    /// Counts an image unless recovery from it was explored with at least as many crashes left.
    ///
    /// `next` holds up to `lookahead` calls that follow recovery.
    fn admit(
        &mut self,
        key: ImageKey,
        next: Vec<Call>,
        lookahead: usize,
        depth: usize,
        max_total_images: usize,
    ) -> Admit {
        let known = self.seen.entry(key).or_default();
        let same = |calls: &[Call]| calls[..calls.len().min(lookahead)] == next[..];
        if known.iter().any(|(calls, at)| *at <= depth && same(calls)) {
            self.pruned += 1;
            return Admit::Duplicate;
        }
        if self.images >= max_total_images {
            self.exhausted = true;
            return Admit::Exhausted;
        }
        known.push((next, depth));
        self.images += 1;
        if depth == 1 {
            self.depth1 += 1;
        } else {
            self.deeper += 1;
        }
        Admit::Admitted
    }

    /// Records that an image, or the faults of a crash point, have no verdict.
    fn undecided_image(&mut self, reason: String) {
        self.images_undecided += 1;
        self.undecided.insert(reason);
    }

    fn coverage(&self) -> CrashCoverageMode {
        let complete = self.images > 0 && self.undecided.is_empty();
        if complete && !self.sampled && !self.exhausted && !self.unlisted {
            CrashCoverageMode::Exhaustive
        } else {
            CrashCoverageMode::Sampled
        }
    }

    /// The verdict when no image fails.
    fn status(&self) -> CrashStatus {
        if self.images == 0 || self.exhausted || !self.undecided.is_empty() {
            CrashStatus::Inconclusive
        } else {
            CrashStatus::Passed
        }
    }
}

/// Why the implementation disagrees with one specification state.
enum Reason {
    /// Probe index and what the specification shows.
    Probe(usize, String),
    Map(String),
}

enum Observation {
    /// Allowed specification runs that the implementation agrees with.
    Agrees(Vec<SpecRun>),
    Differs {
        text: String,
        /// Failing probe, unless only the `map` fails.
        probe: Option<usize>,
    },
    Undecided(String),
}

/// Result of a [`Engine::retest`].
#[derive(Debug, Clone, PartialEq, Eq)]
enum Retest {
    Passed(usize),
    Failed(Vec<Site>),
    Undecided(String),
}

/// Shared memoization cache across thin-slice pruning, fallback repair rounds, and Zeller `ddmin`.
#[derive(Default)]
struct RetestCache {
    everywhere: Option<Retest>,
    subsets: HashMap<BTreeSet<Site>, Retest>,
}

impl RetestCache {
    fn get_or_eval_everywhere(&mut self, eval: impl FnOnce() -> Retest) -> Retest {
        self.everywhere.get_or_insert_with(eval).clone()
    }
}

/// Shared single-step crash execution runtime used by both the bounded BFS [`Engine`] and the
/// interactive steppable [`CrashSession`].
struct CrashRuntime<'a> {
    refinement: &'a CoreRefinement,
    crash: &'a CoreCrashClause,
    max_boot_steps: usize,
    max_images_per_point: usize,
    eval: Evaluator<'a>,
    imp: Subject<'a>,
    spec: Subject<'a>,
    map: Option<&'a FnDecl>,
    media: Vec<Medium<'a>>,
    barriers: Vec<TapeRule<'a>>,
    /// Calls of the observed rules.
    calls: Vec<Call>,
    /// The members of [`Self::calls`] that return a value on both sides.
    probes: Vec<Call>,
    mutations: Mutations<'a>,
}

impl<'a> CrashRuntime<'a> {
    fn new(
        program: &'a CoreProgram,
        refinement: &'a CoreRefinement,
        max_boot_steps: usize,
        max_images_per_point: usize,
        limits: NormativeLimits,
        types: &TypeGen<'_>,
        tally: &mut Tally,
    ) -> Result<(Self, Vec<HarvestedRun>), String> {
        let Some(crash) = &refinement.crash else {
            return Err("the refinement has no `crash` clause".to_owned());
        };
        let (Some(imp), Some(spec)) = (
            machine_of(program, &refinement.impl_ty),
            machine_of(program, &refinement.spec_ty),
        ) else {
            return Err("the refinement relates generic instances, which do not run".to_owned());
        };
        let map = match &refinement.map_expr {
            Some(Expr::Const(name, _)) => program
                .fns
                .iter()
                .find(|f| f.name == *name && f.params.len() == 2),
            _ => None,
        };
        if map.is_none()
            && let Some(e) = &refinement.map_expr
        {
            let name = match e {
                Expr::Const(name, _) => name,
                _ => "<expression>",
            };
            tally.undecided.insert(format!(
                "refinement map `{name}` is not executable; behavioral probes alone cannot establish full state relation"
            ));
        }
        let mut media = Vec::new();
        for p in &crash.persist {
            let persist = TapeRule::resolve(program, imp, &p.tape, &p.rule)?;
            let faults = crash.faults.iter().find(|f| f.tape == p.tape);
            let faults = faults
                .map(|f| TapeRule::resolve(program, imp, &f.tape, &f.rule))
                .transpose()?;
            let (fixed, sampled) = match persist.helper.params.get(1) {
                _ if faults.is_some() => (Vec::new(), false),
                None => (vec![Val::Unit], false),
                Some(p) => match types.exhaustive(&p.ty) {
                    Some(all) if all.len() <= max_images_per_point => (all, false),
                    _ => (types.samples(&p.ty, SAMPLE_DEPTH, max_images_per_point), true),
                },
            };
            let generated = match persist.helper.params.get(1) {
                Some(p) if faults.is_some() => types.samples(&p.ty, SAMPLE_DEPTH, FAULT_SAMPLES),
                _ => Vec::new(),
            };
            media.push(Medium {
                persist,
                faults,
                samples: generated,
                fixed,
                sampled,
            });
        }
        let barriers = crash
            .barrier
            .iter()
            .map(|b| TapeRule::resolve(program, imp, &b.tape, &b.rule))
            .collect::<Result<_, _>>()?;
        let mut rt = Self {
            refinement,
            crash,
            max_boot_steps,
            max_images_per_point,
            eval: Evaluator::new(program, limits),
            imp: Subject::new(imp),
            spec: Subject::new(spec),
            map,
            media,
            barriers,
            calls: Vec::new(),
            probes: Vec::new(),
            mutations: Mutations::new(program),
        };
        let runs = rt.observed_calls(types, tally);
        if rt.calls.is_empty() {
            return Err("no observed rule can be called on both machines".to_owned());
        }
        if rt.map.is_none() && rt.probes.is_empty() {
            return Err("without an executable `map` or an observed return value, no state can be compared".to_owned());
        }
        Ok((rt, runs))
    }

    fn step_auto(&self, config: &Config) -> Result<Option<(&'a str, Fired)>, Halt> {
        self.imp.automatic(&self.eval, config)
    }

    fn has_enabled_auto(&self, config: &Config) -> Result<bool, Halt> {
        self.step_auto(config).map(|next| next.is_some())
    }

    /// Runs automatic rules until none is enabled.
    fn settle(&self, epoch: &mut Epoch, repair: &Repair) -> Result<(), Halt> {
        let mut taken = 0;
        let mut flushed = epoch.steps.len() == 1;
        loop {
            let next = self.step_auto(&epoch.config)?;
            if !flushed {
                flushed = true;
                if !repair.is_empty() && !self.barriers.is_empty() {
                    let after = epoch.steps.last().map_or("", |s| s.rule_name.as_str());
                    let before = next.as_ref().map(|(name, _)| *name);
                    let mut to_flush = Vec::new();
                    for i in 0..self.barriers.len() {
                        if repair.contains(after, before, i) {
                            to_flush.push(i);
                        }
                    }
                    if !to_flush.is_empty() {
                        for i in to_flush {
                            self.flush_index(epoch, i)?;
                        }
                        continue;
                    }
                }
            }
            let Some((rule, fired)) = next else {
                return Ok(());
            };
            if taken == self.max_boot_steps {
                return Err(Halt::Divergent(taken));
            }
            taken += 1;
            flushed = false;
            epoch.push(&self.imp, rule, Vec::new(), fired.config, fired.event);
        }
    }

    fn flush_index(&self, epoch: &mut Epoch, barrier_idx: usize) -> Result<(), Halt> {
        let Some(barrier) = self.barriers.get(barrier_idx) else {
            return Err(Halt::Disabled);
        };
        let mut config = epoch.config.clone();
        let Some(tape) = config.tapes.get_mut(barrier.tape) else {
            return Err(Halt::Disabled);
        };
        *tape = barrier.apply(&self.eval, tape, Vec::new())?.0;
        let name = format!("{}.{}", barrier.tape, barrier.rule);
        epoch.push(&self.imp, &name, Vec::new(), config, Val::None);
        Ok(())
    }

    fn settle_spec(&self, run: &mut SpecRun) -> Result<(), Halt> {
        for taken in 0.. {
            let Some((_, fired)) = self.spec.automatic(&self.eval, &run.config)? else {
                break;
            };
            if taken == self.max_boot_steps {
                return Err(Halt::Divergent(taken));
            }
            run.trace.push(self.spec.step(&fired.config, fired.event));
            run.config = fired.config;
        }
        Ok(())
    }

    fn spec_run(&self, tapes: Tapes) -> Result<SpecRun, Halt> {
        let config = self.spec.initial(&self.eval, tapes);
        let mut run = SpecRun {
            trace: vec![self.spec.step(&config, Val::None)],
            config,
        };
        self.settle_spec(&mut run)?;
        Ok(run)
    }

    fn call_spec(&self, from: &SpecRun, call: &Call) -> Result<(SpecRun, Option<Val>), Halt> {
        let fired = self.spec.call(&self.eval, &from.config, call)?;
        let mut run = from.clone();
        run.trace.push(self.spec.step(&fired.config, fired.event));
        run.config = fired.config;
        self.settle_spec(&mut run)?;
        Ok((run, fired.returned))
    }

    /// Compares a quiescent implementation with each run in `allowed`.
    fn observe(&self, epoch: &Epoch, allowed: &[SpecRun]) -> Observation {
        let shown: Vec<_> = self
            .probes
            .iter()
            .map(|p| self.imp.call(&self.eval, &epoch.config, p).map(|f| f.returned))
            .collect();
        let mut imp_map_arg: Option<Val> = None;
        let mut agreeing = Vec::new();
        let mut reasons = Vec::new();
        for run in allowed {
            match self.disagreement(&shown, epoch, &mut imp_map_arg, run) {
                Ok(None) => agreeing.push(run.clone()),
                Ok(Some(reason)) => reasons.push(reason),
                Err(reason) => return Observation::Undecided(reason),
            }
        }
        if !agreeing.is_empty() {
            return Observation::Agrees(agreeing);
        }
        let probe = reasons.iter().find_map(|r| match r {
            Reason::Probe(i, _) => Some(*i),
            Reason::Map(_) => None,
        });
        let mut wants: Vec<&str> = Vec::new();
        let mut parts = Vec::new();
        for reason in &reasons {
            match reason {
                Reason::Probe(i, want) if Some(*i) == probe && !wants.contains(&want.as_str()) => {
                    wants.push(want);
                }
                Reason::Map(text) if !parts.contains(text) => parts.push(text.clone()),
                _ => {}
            }
        }
        if let Some(i) = probe {
            parts.insert(
                0,
                format!(
                    "observed {} -> {}, {} -> {}",
                    show_call(&self.probes[i]),
                    show_result(&shown[i]),
                    self.spec.machine.name,
                    wants.join(" or ")
                ),
            );
        }
        Observation::Differs {
            text: parts.join("; "),
            probe,
        }
    }

    fn disagreement(
        &self,
        shown: &[Result<Option<Val>, Halt>],
        epoch: &Epoch,
        imp_map_arg: &mut Option<Val>,
        run: &SpecRun,
    ) -> Result<Option<Reason>, String> {
        for (i, (probe, have)) in self.probes.iter().zip(shown).enumerate() {
            let want = self
                .spec
                .call(&self.eval, &run.config, probe)
                .map(|f| f.returned);
            for side in [have, &want] {
                if let Err(Halt::Undecided(reason) | Halt::SoundnessFault(reason)) = side {
                    return Err(format!("{}: {reason}", show_call(probe)));
                }
            }
            let same = match (have, &want) {
                (Ok(Some(a)), Ok(Some(b))) => val_eq(a, b),
                (Ok(a), Ok(b)) => a == b,
                (Err(_), Err(_)) => true,
                _ => false,
            };
            if !same {
                return Ok(Some(Reason::Probe(i, show_result(&want))));
            }
        }
        let Some(map) = self.map else {
            return Ok(None);
        };
        let imp_arg = imp_map_arg
            .get_or_insert_with(|| {
                let trace =
                    matches!(map.params[0].ty, TypeExpr::Trace(_)).then(|| epoch.trace());
                self.imp.map_argument(
                    trace.as_deref().unwrap_or(&[]),
                    &epoch.config,
                    &map.params[0].ty,
                )
            })
            .clone();
        let args = vec![
            imp_arg,
            self.spec
                .map_argument(&run.trace, &run.config, &map.params[1].ty),
        ];
        match self.eval.function(map, args) {
            Ok(Val::Bool(true)) => Ok(None),
            Ok(_) => Ok(Some(Reason::Map(format!("map {} returned false", map.name)))),
            Err(Halt::Undecided(reason) | Halt::SoundnessFault(reason)) => {
                Err(format!("map {}: {reason}", map.name))
            }
            Err(halt) => Ok(Some(Reason::Map(format!("map {} {halt}", map.name)))),
        }
    }

    /// Adds the observed call `probe` to a run that it shows to be wrong.
    fn show_probe(&self, epoch: &mut Epoch, probe: Option<usize>) -> TraceEnd {
        let Some(call) = probe.map(|i| &self.probes[i]) else {
            return TraceEnd::Ok;
        };
        match self.imp.call(&self.eval, &epoch.config, call) {
            Ok(f) => {
                epoch.push(&self.imp, &call.0, call.1.clone(), f.config, f.event);
                TraceEnd::Ok
            }
            Err(halt) => TraceEnd::from(&halt),
        }
    }

    /// Invokes `call` on both specification and implementation without settling automatic rules yet.
    ///
    /// Returns the updated epoch, the [`PendingCall`] carrying `{ pre_allowed, post_after, in_flight }`,
    /// and the value returned by the implementation rule.
    fn begin_call(
        &self,
        epoch: &Epoch,
        allowed: &Rc<Vec<SpecRun>>,
        call: &Call,
    ) -> Result<(Epoch, PendingCall, Option<Val>), Rejected> {
        let shown = show_call(call);
        let imp = &self.imp.machine.name;
        let spec = &self.spec.machine.name;
        let mut accepted = Vec::new();
        let mut refused = Vec::new();
        let mut undecided = None;
        for run in allowed.iter() {
            match self.call_spec(run, call) {
                Ok(next) => accepted.push(next),
                Err(Halt::Disabled | Halt::Refused(_)) => refused.push(run.clone()),
                Err(halt) => undecided = Some(format!("{shown} on `{spec}`: {halt}")),
            }
        }
        let mismatch = |detail: String, epoch: Epoch, end: TraceEnd| {
            undecided.clone().map_or_else(
                || Rejected::Mismatch(Box::new(Mismatch { detail, epoch, end })),
                Rejected::Undecided,
            )
        };
        let differs = |text: &str, mut epoch: Epoch, probe: Option<usize>| {
            let end = self.show_probe(&mut epoch, probe);
            mismatch(format!("after {shown}: {text}"), epoch, end)
        };
        let fired = match self.imp.call(&self.eval, &epoch.config, call) {
            Ok(fired) => fired,
            Err(Halt::Undecided(reason) | Halt::SoundnessFault(reason)) => {
                return Err(Rejected::Undecided(format!("{shown} on `{imp}`: {reason}")));
            }
            Err(halt) if refused.is_empty() => {
                let detail = format!("`{imp}` rejects {shown} ({halt}), which `{spec}` accepts");
                return Err(mismatch(detail, epoch.clone(), TraceEnd::from(&halt)));
            }
            Err(_) => {
                return Err(match self.observe(epoch, &refused) {
                    Observation::Agrees(_) => Rejected::BothRefused,
                    Observation::Differs { text, probe } => differs(&text, epoch.clone(), probe),
                    Observation::Undecided(reason) => Rejected::Undecided(reason),
                });
            }
        };
        let mut after = UniqueVec::new();
        let mut wants = UniqueVec::new();
        for (run, returned) in accepted {
            match (&returned, &fired.returned) {
                (Some(want), Some(have)) if !val_eq(want, have) => {
                    wants.push(show_val(want));
                }
                _ => {
                    after.push(run);
                }
            }
        }
        let mut next = epoch.clone();
        next.push(&self.imp, &call.0, call.1.clone(), fired.config, fired.event);
        if after.is_empty() {
            let detail = match &fired.returned {
                Some(have) if !wants.is_empty() => {
                    format!(
                        "{shown} -> {}, {spec} -> {}",
                        show_val(have),
                        wants.as_slice().join(" or ")
                    )
                }
                _ => format!("`{imp}` accepts {shown}, which `{spec}` rejects"),
            };
            return Err(mismatch(detail, next, TraceEnd::Ok));
        }
        let post_after = Rc::new(after.into_vec());
        let mut in_flight = Vec::clone(allowed);
        let allowed_set: HashSet<&SpecRun> = allowed.iter().collect();
        in_flight.extend(
            post_after
                .iter()
                .filter(|r| !allowed_set.contains(r))
                .cloned(),
        );
        let pending = PendingCall {
            call: call.clone(),
            pre_allowed: Rc::clone(allowed),
            post_after,
            in_flight: Rc::new(in_flight),
            spec_undecided: undecided,
            auto_steps_taken: 0,
        };
        Ok((next, pending, fired.returned))
    }

    /// Checks post-quiescence refinement for a settled `pending` call.
    fn finish_call(&self, epoch: &Epoch, pending: &PendingCall) -> Result<(), Rejected> {
        let shown = show_call(&pending.call);
        match self.observe(epoch, &pending.post_after) {
            Observation::Agrees(_) => Ok(()),
            Observation::Differs { text, probe } => {
                if let Some(reason) = &pending.spec_undecided {
                    return Err(Rejected::Undecided(reason.clone()));
                }
                let mut probe_epoch = epoch.clone();
                let end = self.show_probe(&mut probe_epoch, probe);
                Err(Rejected::Mismatch(Box::new(Mismatch {
                    detail: format!("after {shown}: {text}"),
                    epoch: probe_epoch,
                    end,
                })))
            }
            Observation::Undecided(reason) => Err(Rejected::Undecided(format!("{shown}: {reason}"))),
        }
    }

    /// Whether a generated fault leaves a value of the tape that no fault in `kept` leaves.
    fn omits_a_fault(&self, medium: &Medium<'_>, tape: &Val, kept: &[(Val, Val)]) -> bool {
        medium.samples.iter().any(|fault| {
            let after = medium.persist.apply(&self.eval, tape, vec![fault.clone()]);
            after.is_ok_and(|(after, _)| !kept.iter().any(|(_, known)| *known == after))
        })
    }

    /// Post-crash states of a crash after `step`.
    fn images(&self, epoch: &Epoch, step: usize, init: &Config, tally: &mut Tally) -> Vec<Image> {
        let mut columns: Vec<Vec<(Val, Val)>> = Vec::new();
        for (index, medium) in self.media.iter().enumerate() {
            let tape_name = medium.persist.tape;
            let rule = medium.persist.rule;
            let Some(tape) = epoch.tape(step, tape_name) else {
                tally.undecided_image(format!("{tape_name}: no value at crash point"));
                return Vec::new();
            };
            let declared = medium
                .faults
                .as_ref()
                .map(|rule| (rule.rule, rule.apply(&self.eval, tape, Vec::new())));
            let faults = match declared {
                None => {
                    tally.sampled |= medium.sampled;
                    medium.fixed.clone()
                }
                Some((_, Ok((_, Val::List(faults))))) => faults.to_vec(),
                Some((rule, other)) => {
                    let why = other.err().map_or("no list".to_owned(), |h| h.to_string());
                    tally.undecided_image(format!("{tape_name}.{rule}: {why}"));
                    return Vec::new();
                }
            };
            let takes_fault = medium.persist.helper.params.len() > 1;
            let mut kept = Vec::new();
            let mut disabled = 0_usize;
            for fault in faults {
                let args = if takes_fault {
                    vec![fault.clone()]
                } else {
                    Vec::new()
                };
                match medium.persist.apply(&self.eval, tape, args) {
                    Ok((after, _)) => kept.push((fault, after)),
                    Err(Halt::Disabled) => disabled += 1,
                    Err(halt) => {
                        let shown = canonicalize_val(&fault);
                        tally.undecided_image(format!("{tape_name}.{rule}({shown}): {halt}"));
                    }
                }
            }
            if kept.is_empty() {
                tally.undecided_image(format!(
                    "{tape_name}.{rule}: no fault applies at crash point"
                ));
                return Vec::new();
            }
            if let Some(faults) = &medium.faults {
                let listing = format!("{tape_name}.{}", faults.rule);
                if disabled > 0 {
                    tally.undecided_image(format!("{tape_name}.{rule} rejects a fault of {listing}"));
                }
                if tally.listed.insert((index, tape.clone()))
                    && self.omits_a_fault(medium, tape, &kept)
                {
                    tally.unlisted = true;
                    tally.skipped.insert(format!(
                        "{listing} leaves out faults that {tape_name}.{rule} accepts"
                    ));
                }
            }
            columns.push(kept);
        }
        let state = self.crash.reboot.as_ref().map_or_else(
            || init.state.clone(),
            |s| {
                let machines = &self.eval.program.machines;
                let owner = self.imp.machine.state_enum(machines);
                Val::ctor(owner.to_owned(), s.clone(), Vec::new())
            },
        );
        let lens: Vec<usize> = columns.iter().map(Vec::len).collect();
        let cap = self.max_images_per_point;
        tally.sampled |= product(&lens) > cap;
        sample_rows(&lens, cap)
            .into_iter()
            .map(|row| {
                let mut faults = Vec::new();
                let mut tapes = init.tapes.clone();
                for ((medium, column), at) in self.media.iter().zip(&columns).zip(row) {
                    let (fault, after) = &column[at];
                    faults.push((medium.persist.tape.to_owned(), fault.clone()));
                    tapes.insert(medium.persist.tape.to_owned(), after.clone());
                }
                Image {
                    faults,
                    config: Config {
                        tapes,
                        state: state.clone(),
                    },
                }
            })
            .collect()
    }

    fn is_stuck(&self, config: &Config, allowed: &[SpecRun]) -> bool {
        let enabled = |s: &Subject<'_>, c: &Config, call: &Call| {
            !matches!(s.call(&self.eval, c, call), Err(Halt::Disabled))
        };
        !self.calls.iter().any(|c| enabled(&self.imp, config, c))
            && allowed
                .iter()
                .any(|run| self.calls.iter().any(|c| enabled(&self.spec, &run.config, c)))
    }

    /// `config` with every barrier applied: no rule wrote the initial tapes, so a crash cannot lose
    /// them.
    fn flushed(&self, mut config: Config) -> Config {
        for barrier in &self.barriers {
            if let Some(tape) = config.tapes.get_mut(barrier.tape)
                && let Ok((after, _)) = barrier.apply(&self.eval, tape, Vec::new())
            {
                *tape = after;
            }
        }
        config
    }

    /// Specification runs that may correspond to the quiescent implementation `epoch`.
    fn spec_candidates(&self, tested: &[SpecRun], types: &TypeGen<'_>, epoch: &Epoch) -> Vec<SpecRun> {
        let mut out = UniqueVec::from_vec(tested.to_vec());
        for run in tested {
            for call in &self.calls {
                if let Ok((next, _)) = self.call_spec(run, call) {
                    out.push(next);
                }
            }
        }
        let shown: Vec<(&TypeExpr, Val)> = self
            .probes
            .iter()
            .filter_map(|p| {
                let ty = self.spec.input_rule(&p.0)?.ret_ty.as_ref()?;
                let fired = self.imp.call(&self.eval, &epoch.config, p).ok()?;
                Some((ty, fired.returned?))
            })
            .collect();
        let machine = self.spec.machine;
        let columns: Vec<Vec<Val>> = machine
            .tapes
            .iter()
            .map(|t| {
                let mut column = UniqueVec::new();
                for (_, v) in shown.iter().filter(|(ty, _)| **ty == t.ty) {
                    column.push(v.clone());
                }
                for v in types.samples(&t.ty, SAMPLE_DEPTH, SPEC_TAPE_SAMPLES) {
                    column.push(v);
                }
                column.into_vec()
            })
            .collect();
        for row in rows(&columns, MAX_SPEC_CANDIDATES) {
            let names = machine.tapes.iter().map(|t| t.name.clone());
            if let Ok(run) = self.spec_run(names.zip(row).collect()) {
                out.push(run);
            }
        }
        out.into_vec()
    }

    /// Collects the calls of the observed rules, the runs of the tests, and the probes.
    ///
    /// The probes of a read rule cover every value that a scheduled call uses.
    fn observed_calls(&mut self, types: &TypeGen<'_>, tally: &mut Tally) -> Vec<HarvestedRun> {
        let harvest = Harvest {
            program: self.eval.program,
            eval: &self.eval,
        };
        let mut tested = harvest.calls(&self.imp);
        tested.extend(harvest.calls(&self.spec));
        let mut runs = harvest.runs(&self.imp, self.max_boot_steps);
        let mut observed: Vec<(&str, Vec<&TypeExpr>)> = Vec::new();
        for name in &self.refinement.observes {
            let (Some(i), Some(s)) = (self.imp.input_rule(name), self.spec.input_rule(name)) else {
                tally.undecided.insert(format!("`{name}` is not an input rule of both machines"));
                continue;
            };
            if params(i) != params(s) {
                tally.undecided.insert(format!("`{name}` takes different inputs on the two machines"));
                continue;
            }
            observed.push((name, params(s)));
        }
        let mut used: UniqueVec<(&TypeExpr, Val)> = UniqueVec::new();
        for (_, script) in &mut runs {
            let types_of = |rule: &str| observed.iter().find(|(name, _)| *name == rule);
            let known = script.iter().take_while(|(rule, _)| types_of(rule).is_some()).count();
            if known < script.len() {
                tally.skipped.insert(format!(
                    "the calls of a test from `{}`, which is not observed",
                    script[known].0
                ));
                script.truncate(known);
            }
            for (rule, args) in script {
                let tys = types_of(rule).into_iter().flat_map(|(_, tys)| tys);
                for (ty, v) in tys.zip(args) {
                    used.push((*ty, v.clone()));
                }
            }
        }
        let spec = &self.spec.machine.name;
        let is_read = |name: &str| !self.mutations.mutates(spec, name);
        let mut calls: BTreeMap<&str, Vec<Vec<Val>>> = BTreeMap::new();
        let mut probes: BTreeMap<&str, Vec<Vec<Val>>> = BTreeMap::new();
        for reads in [false, true] {
            let mut found = Vec::new();
            for (name, tys) in observed.iter().filter(|(name, _)| is_read(name) == reads) {
                let mut rows: UniqueVec<Vec<Val>> = UniqueVec::new();
                for (_, args) in tested.iter().filter(|(rule, _)| rule == name) {
                    if rows.len() >= MAX_TESTED_CALLS_PER_RULE {
                        break;
                    }
                    rows.push(args.clone());
                }
                let generated = argument_rows(types, tys, MAX_CALLS_PER_RULE);
                let extra = if reads {
                    used_rows(types, tys, used.as_slice(), name, tally)
                } else {
                    let base = rows.as_slice().first().or_else(|| generated.first());
                    base.map_or_else(Vec::new, |row| variations(types, tys, row))
                };
                for row in extra.iter().cloned().chain(generated) {
                    if rows.len() >= MAX_CALLS_PER_RULE {
                        break;
                    }
                    rows.push(row);
                }
                if rows.is_empty() {
                    tally.undecided.insert(format!("`{name}` has an input type without generated values"));
                }
                for row in rows.as_slice() {
                    found.extend(tys.iter().copied().zip(row.iter().cloned()));
                }
                calls.insert(name, rows.as_slice().to_vec());
                if reads {
                    for row in extra {
                        rows.push(row);
                    }
                }
                probes.insert(name, rows.into_vec());
            }
            for item in found {
                used.push(item);
            }
        }
        let returns = |name: &str| {
            let returns = |s: &Subject<'_>| s.input_rule(name).is_some_and(|r| r.ret_expr.is_some());
            returns(&self.imp) && returns(&self.spec)
        };
        let listed = |rows: &BTreeMap<&str, Vec<Vec<Val>>>, keep: &dyn Fn(&str) -> bool| {
            observed
                .iter()
                .filter(|(name, _)| keep(name))
                .flat_map(|(name, _)| rows[name].iter().map(|row| ((*name).to_owned(), row.clone())))
                .collect::<Vec<Call>>()
        };
        self.calls = listed(&calls, &|_| true);
        self.probes = listed(&probes, &returns);
        runs
    }
}

struct Engine<'a> {
    rt: CrashRuntime<'a>,
    config: &'a CrashRefinementConfig,
    /// Initial tapes and observed calls of the tests of the implementation.
    runs: Vec<(Tapes, Vec<Call>)>,
    /// Why crashes inside a rule are not tested, for each rule with several mutations.
    compound: BTreeMap<String, String>,
}

impl Engine<'_> {
    /// Runs `call` on both sides and adds its crash points.
    ///
    /// Only the result of the call narrows `allowed`: a client cannot see the probes.
    /// An error leaves `epoch`, `allowed` and `points` unchanged.
    fn advance(
        &self,
        epoch: &mut Epoch,
        allowed: &mut Rc<Vec<SpecRun>>,
        points: &mut Vec<CrashPoint>,
        call: &Call,
        next_call: usize,
        repair: &Repair,
    ) -> Result<(), Rejected> {
        let (mut next, pending, _) = self.rt.begin_call(epoch, allowed, call)?;
        let shown = show_call(call);
        match self.rt.settle(&mut next, repair) {
            Ok(()) => {}
            Err(Halt::Undecided(reason) | Halt::SoundnessFault(reason)) => {
                return Err(Rejected::Undecided(format!("{shown}: {reason}")));
            }
            Err(halt) => {
                if let Some(reason) = &pending.spec_undecided {
                    return Err(Rejected::Undecided(reason.clone()));
                }
                let end = TraceEnd::from(&halt);
                return Err(Rejected::Mismatch(Box::new(Mismatch {
                    detail: format!("{shown}: {halt}"),
                    epoch: next,
                    end,
                })));
            }
        }
        self.rt.finish_call(&next, &pending)?;
        let last = next.steps.len() - 1;
        points.extend((epoch.steps.len()..=last).map(|step| CrashPoint {
            step,
            allowed: Rc::clone(if step == last {
                &pending.post_after
            } else {
                &pending.in_flight
            }),
            next_call,
        }));
        *epoch = next;
        *allowed = pending.post_after;
        Ok(())
    }

    /// Records the rules of `epoch` that hide crash points.
    fn note_compound(&self, epoch: &Epoch, tally: &mut Tally) {
        let reasons = epoch.steps.iter().filter_map(|s| self.compound.get(&s.rule_name));
        for reason in reasons {
            if !tally.undecided.contains(reason) {
                tally.undecided.insert(reason.clone());
            }
        }
    }

    fn uncrashed(&self, schedule: &Schedule, repair: &Repair, tally: &mut Tally) -> Option<Segment> {
        tally.diverged = None;
        let mut epoch = Epoch::boot(&self.rt.imp, Config::clone(&schedule.init));
        let settled = self.rt.settle(&mut epoch, repair);
        self.note_compound(&epoch, tally);
        if let Err(halt) = settled {
            tally.undecided.insert(format!("first boot: {halt}"));
            return None;
        }
        let mut allowed = Rc::new(vec![SpecRun::clone(&schedule.spec)]);
        let mut points: Vec<CrashPoint> = (0..epoch.steps.len())
            .map(|step| CrashPoint {
                step,
                allowed: Rc::clone(&allowed),
                next_call: 0,
            })
            .collect();
        for (i, call) in schedule.calls.iter().enumerate() {
            match self.advance(&mut epoch, &mut allowed, &mut points, call, i + 1, repair) {
                Ok(()) => {}
                Err(Rejected::BothRefused) => {
                    let shown = show_call(call);
                    tally.skipped.insert(format!("both machines refuse {shown}"));
                }
                Err(Rejected::Mismatch(m)) => {
                    self.note_compound(&m.epoch, tally);
                    let text = format!("without a crash, {}", m.detail);
                    tally.undecided.insert(text.clone());
                    tally.diverged = Some(text);
                    break;
                }
                Err(Rejected::Undecided(reason)) => {
                    tally.undecided.insert(format!("without a crash, {reason}"));
                    break;
                }
            }
        }
        self.note_compound(&epoch, tally);
        Some(Segment {
            earlier: Rc::new(Vec::new()),
            faults: Vec::new(),
            epoch,
            points,
        })
    }

    /// Calls to take after a recovery that agrees with `shown`, a part of `allowed`, and the
    /// position in the schedule after each call.
    ///
    /// They are the next call of the schedule, else one call of each observed rule that changes the
    /// specification, and an observed call that tells the runs in `allowed` apart.
    fn follow_ups(
        &self,
        schedule: &Schedule,
        next_call: usize,
        shown: &[SpecRun],
        allowed: &[SpecRun],
    ) -> Vec<(Call, usize)> {
        let mut out: Vec<(Call, usize)> = Vec::new();
        if let Some(call) = schedule.calls.get(next_call) {
            out.push((call.clone(), next_call + 1));
        } else {
            for call in &self.rt.calls {
                if !out.iter().any(|((rule, _), _)| *rule == call.0)
                    && self
                        .rt
                        .call_spec(&shown[0], call)
                        .is_ok_and(|(next, _)| next.config != shown[0].config)
                {
                    out.push((call.clone(), next_call));
                }
            }
        }
        if shown.len() < allowed.len() {
            let result = |run: &SpecRun, call| {
                let fired = self.rt.spec.call(&self.rt.eval, &run.config, call);
                fired.map(|f| f.returned).ok()
            };
            let telling = self.rt.probes.iter().find(|probe| {
                let first = result(&allowed[0], probe);
                allowed[1..].iter().any(|run| result(run, probe) != first)
            });
            if let Some(call) = telling
                && !out.iter().any(|(known, _)| known == call)
            {
                out.push((call.clone(), next_call));
            }
        }
        out
    }

    /// Every failure at the smallest failing depth, up to [`MAX_FAILURES`].
    fn explore(&self, schedule: &Schedule, repair: &Repair, tally: &mut Tally) -> Vec<Found> {
        let mut found = Vec::new();
        let mut frontier: Vec<Segment> = self
            .uncrashed(schedule, repair, tally)
            .into_iter()
            .collect();
        for depth in 1..=self.config.max_depth {
            let mut deeper = Vec::new();
            for segment in &frontier {
                for point in &segment.points {
                    let images = self
                        .rt
                        .images(&segment.epoch, point.step, &schedule.init, tally);
                    for image in images {
                        let lookahead = self.config.max_depth - depth + 1;
                        let next = schedule.calls.iter().skip(point.next_call);
                        let next = next.take(lookahead).cloned().collect();
                        let key = (image.config.clone(), Rc::clone(&point.allowed));
                        match tally.admit(key, next, lookahead, depth, self.config.max_total_images)
                        {
                            Admit::Duplicate => continue,
                            Admit::Exhausted => return found,
                            Admit::Admitted => {}
                        }
                        match self.recover(schedule, repair, segment, point, image, depth, tally) {
                            Ok(segments) => deeper.extend(segments),
                            Err(failure) => found.push(*failure),
                        }
                        if found.len() == MAX_FAILURES {
                            return found;
                        }
                    }
                }
            }
            if !found.is_empty() {
                break;
            }
            frontier = deeper;
        }
        found
    }

    /// Boots from `image`, takes the next observed calls, and returns the epochs to crash next.
    #[expect(
        clippy::too_many_arguments,
        clippy::too_many_lines,
        reason = "one image of one crash point of one schedule"
    )]
    fn recover(
        &self,
        schedule: &Schedule,
        repair: &Repair,
        segment: &Segment,
        point: &CrashPoint,
        image: Image,
        depth: usize,
        tally: &mut Tally,
    ) -> Result<Vec<Segment>, Box<Found>> {
        let mut epoch = Epoch::boot(&self.rt.imp, image.config);
        let settled = self.rt.settle(&mut epoch, repair);
        self.note_compound(&epoch, tally);
        let earlier = || {
            let mut epochs = Vec::clone(&segment.earlier);
            epochs.push(CrashEpochTrace {
                incarnation: depth - 1,
                crash_faults: segment.faults.clone(),
                steps: segment.epoch.steps[..=point.step].to_vec(),
                end: TraceEnd::Ok,
            });
            epochs
        };
        let fail = |epoch: Epoch, end: TraceEnd, mismatch: String, recovery_failed: bool| {
            let mut epochs = earlier();
            epochs.push(CrashEpochTrace {
                incarnation: depth,
                crash_faults: image.faults.clone(),
                steps: epoch.steps,
                end,
            });
            Err(Box::new(Found {
                depth,
                crash_step_index: point.step,
                crash_rule_name: segment.epoch.steps[point.step].rule_name.clone(),
                faults: image.faults.clone(),
                mismatch,
                recovery_failed,
                allowed: Rc::clone(&point.allowed),
                epochs,
            }))
        };
        match settled {
            Ok(()) => {}
            Err(Halt::Undecided(reason) | Halt::SoundnessFault(reason)) => {
                tally.undecided_image(format!("recovery: {reason}"));
                return Ok(Vec::new());
            }
            Err(halt) => {
                let end = TraceEnd::from(&halt);
                return fail(epoch, end, format!("recovery {halt}"), true);
            }
        }
        let agreeing = match self.rt.observe(&epoch, &point.allowed) {
            Observation::Agrees(runs) => runs,
            Observation::Undecided(reason) => {
                tally.undecided_image(reason);
                return Ok(Vec::new());
            }
            Observation::Differs { text, probe } => {
                if self.rt.is_stuck(&epoch.config, &point.allowed) {
                    let state = canonicalize_val(&epoch.config.state);
                    let text = format!(
                        "recovery is stuck in {state}: no observed rule is enabled; {text}"
                    );
                    return fail(epoch, TraceEnd::Ok, text, true);
                }
                let end = self.rt.show_probe(&mut epoch, probe);
                return fail(epoch, end, text, false);
            }
        };
        let earlier_rc = (depth != self.config.max_depth).then(|| Rc::new(earlier()));
        let mut out = if let Some(earlier) = &earlier_rc {
            let points = (0..epoch.steps.len())
                .map(|step| CrashPoint {
                    step,
                    allowed: Rc::clone(&point.allowed),
                    next_call: point.next_call,
                })
                .collect();
            vec![Segment {
                earlier: Rc::clone(earlier),
                faults: image.faults.clone(),
                epoch: epoch.clone(),
                points,
            }]
        } else {
            Vec::new()
        };
        let mut undecided = BTreeSet::new();
        for (call, next) in self.follow_ups(schedule, point.next_call, &agreeing, &point.allowed) {
            let mut epoch = epoch.clone();
            let mut allowed = Rc::clone(&point.allowed);
            let mut points = Vec::new();
            match self.advance(&mut epoch, &mut allowed, &mut points, &call, next, repair) {
                Ok(()) => {
                    self.note_compound(&epoch, tally);
                    if self.config.check_multi_epoch
                        && let Some(earlier) = &earlier_rc
                    {
                        out.push(Segment {
                            earlier: Rc::clone(earlier),
                            faults: image.faults.clone(),
                            epoch,
                            points,
                        });
                    }
                }
                Err(Rejected::BothRefused) => {}
                Err(Rejected::Mismatch(m)) => {
                    self.note_compound(&m.epoch, tally);
                    return fail(m.epoch, m.end, format!("after recovery, {}", m.detail), false);
                }
                Err(Rejected::Undecided(reason)) => {
                    undecided.insert(format!("after recovery, {reason}"));
                }
            }
        }
        if !undecided.is_empty() {
            tally.images_undecided += 1;
            tally.undecided.extend(undecided);
        }
        Ok(out)
    }

    /// Explores `schedule` again with `repair`, with the same bounds.
    fn retest(&self, schedule: &Schedule, repair: &Repair) -> Retest {
        let mut tally = Tally::default();
        let found = self.explore(schedule, repair, &mut tally);
        if let Some(failure) = found.first() {
            return Retest::Failed(self.sites(&failure.epochs));
        }
        if let Some(reason) = tally.undecided.first() {
            return Retest::Undecided(reason.clone());
        }
        if tally.sampled || tally.exhausted || tally.status() != CrashStatus::Passed {
            return Retest::Undecided("the image bounds left faults out".to_owned());
        }
        Retest::Passed(tally.images)
    }

    /// Places for a barrier in the epochs that ended in a crash, the last step first.
    fn sites(&self, epochs: &[CrashEpochTrace]) -> Vec<Site> {
        let mut out: UniqueVec<Site> = UniqueVec::new();
        let crashed = epochs.len().saturating_sub(1);
        for epoch in epochs[..crashed].iter().rev() {
            let rules: Vec<&RuleDecl> = epoch
                .steps
                .iter()
                .filter_map(|s| self.rt.imp.machine.rules.iter().find(|r| r.name == s.rule_name))
                .collect();
            for (i, rule) in rules.iter().enumerate().rev() {
                let before = rules.get(i + 1).filter(|r| r.is_autonomous());
                for barrier in 0..self.rt.barriers.len() {
                    out.push(Site {
                        after: rule.name.clone(),
                        before: before.map(|r| r.name.clone()),
                        barrier,
                    });
                }
            }
        }
        out.into_vec()
    }

    /// Thin-slice candidate pruning using static [`Mutations`] analysis and dynamic counterexample
    /// tape deltas.
    ///
    /// Keeps only sites whose `after` rule statically mutates the barrier's tape AND dynamically
    /// altered that tape in at least one crashed epoch step.
    fn thin_slice_sites(&self, epochs: &[CrashEpochTrace], all_sites: &[Site]) -> Vec<Site> {
        let crashed = epochs.len().saturating_sub(1);
        let imp = self.rt.imp.machine;
        let mut dynamic_writes: HashSet<(String, Option<String>, &str)> = HashSet::new();
        for epoch in &epochs[..crashed] {
            let mut rule_steps: Vec<(usize, &RuleDecl)> = Vec::new();
            for (idx, step) in epoch.steps.iter().enumerate() {
                if let Some(rule) = imp.rules.iter().find(|r| r.name == step.rule_name) {
                    rule_steps.push((idx, rule));
                }
            }
            for (pos, &(idx, rule)) in rule_steps.iter().enumerate() {
                if idx == 0 {
                    continue;
                }
                let before = rule_steps
                    .get(pos + 1)
                    .filter(|(_, r)| r.is_autonomous())
                    .map(|(_, r)| r.name.clone());
                for barrier in &self.rt.barriers {
                    if step_tape(&epoch.steps[idx - 1], barrier.tape)
                        != step_tape(&epoch.steps[idx], barrier.tape)
                    {
                        dynamic_writes.insert((rule.name.clone(), before.clone(), barrier.tape));
                    }
                }
            }
        }
        all_sites
            .iter()
            .filter(|site| {
                let Some(barrier) = self.rt.barriers.get(site.barrier) else {
                    return false;
                };
                let Some(rule) = imp.rules.iter().find(|r| r.name == site.after) else {
                    return false;
                };
                let statically_mutates = self
                    .rt
                    .mutations
                    .tape_changes(imp, rule)
                    .iter()
                    .any(|(tape, n)| tape == barrier.tape && *n > 0);
                statically_mutates
                    && dynamic_writes.contains(&(
                        site.after.clone(),
                        site.before.clone(),
                        barrier.tape,
                    ))
            })
            .cloned()
            .collect()
    }

    fn build_missing_barrier(
        &self,
        places: &[Site],
        minimal: &[Site],
        verified_images: usize,
    ) -> CrashDiagnosis {
        let chosen: BTreeSet<&Site> = minimal.iter().collect();
        let site = |site: &Site| {
            let barrier = &self.rt.barriers[site.barrier];
            BarrierSite {
                machine: self.rt.imp.machine.name.clone(),
                before_rule: site.after.clone(),
                after_rule: site.before.clone(),
                barrier_tape: barrier.tape.to_owned(),
                barrier_rule: barrier.rule.to_owned(),
            }
        };
        let required = places.iter().rev().filter(|s| chosen.contains(s));
        CrashDiagnosis::MissingBarrier {
            sites: required.map(site).collect(),
            verified_images,
        }
    }

    /// Computes dual-slice blame connecting pre-crash/recovery implementation mutations and
    /// crash-boundary state loss to the post-recovery specification divergence.
    fn compute_dual_slice_blame(&self, found: &Found) -> Option<DualSliceBlame> {
        let crashed_idx = found.epochs.len().checked_sub(2)?;
        let pre_step = found.epochs[crashed_idx].steps.last()?;
        let recovery_epoch = found.epochs.last()?;
        let post_step = recovery_epoch.steps.first()?;

        let mut lost_on_crash = Vec::new();
        let mut implicated_tapes: BTreeSet<String> = BTreeSet::new();

        for (tape_name, fault_val) in &found.faults {
            if let (Some(before), Some(after)) =
                (step_tape(pre_step, tape_name), step_tape(post_step, tape_name))
                && before != after
            {
                implicated_tapes.insert(tape_name.clone());
                lost_on_crash.push(CrashTapeDelta {
                    tape: tape_name.clone(),
                    fault: fault_val.clone(),
                    before_crash: before.clone(),
                    after_crash: after.clone(),
                });
            }
        }
        if let (Val::Step(pre_s), Val::Step(post_s)) = (&pre_step.state_after, &post_step.state_after)
        {
            for (tape_name, pre_val) in &pre_s.tapes {
                if post_s.tapes.get(tape_name) != Some(pre_val) {
                    implicated_tapes.insert(tape_name.clone());
                }
            }
        }
        if implicated_tapes.is_empty() {
            for (tape_name, _) in &found.faults {
                implicated_tapes.insert(tape_name.clone());
            }
        }

        let mut impl_mutations = Vec::new();
        for epoch in &found.epochs {
            let before_crash = epoch.incarnation < found.depth;
            for idx in 1..epoch.steps.len() {
                let (prev, curr) = (&epoch.steps[idx - 1], &epoch.steps[idx]);
                for tape_name in &implicated_tapes {
                    if step_tape(prev, tape_name) != step_tape(curr, tape_name) {
                        impl_mutations.push(BlamedMutation {
                            incarnation: epoch.incarnation,
                            step_index: curr.step_index,
                            rule_name: curr.rule_name.clone(),
                            tape: tape_name.clone(),
                            before_crash,
                        });
                    }
                }
            }
        }

        let allowed_spec_states: Vec<BTreeMap<String, Val>> = found
            .allowed
            .iter()
            .map(|run| run.config.tapes.clone())
            .collect();
        let explanation = format_dual_slice_explanation(
            &found.crash_rule_name,
            &lost_on_crash,
            &impl_mutations,
            &self.rt.spec.machine.name,
            &allowed_spec_states,
            &found.mismatch,
        );

        Some(DualSliceBlame {
            lost_on_crash,
            impl_mutations,
            allowed_spec_states,
            explanation,
        })
    }

    fn diagnose(
        &self,
        schedule: &Schedule,
        found: &Found,
        diverged: Option<&str>,
        retests: &mut RetestCache,
    ) -> CrashDiagnosis {
        if found.recovery_failed {
            return CrashDiagnosis::RecoveryFailed {
                detail: found.mismatch.clone(),
            };
        }
        let unrepaired = |detail: String| CrashDiagnosis::AtomicityOrRecovery { detail };
        if let Some(text) = diverged {
            return unrepaired(format!("the schedule differs {text}"));
        }
        if self.rt.barriers.is_empty() {
            return unrepaired("the `crash` clause declares no `barrier`".to_owned());
        }
        match retests.get_or_eval_everywhere(|| self.retest(schedule, &Repair::Everywhere)) {
            Retest::Passed(_) => {}
            Retest::Failed(_) => {
                return unrepaired(
                    "the schedule still fails with every barrier after every step".to_owned(),
                );
            }
            Retest::Undecided(reason) => {
                return unrepaired(format!(
                    "the repair with every barrier has no verdict: {reason}"
                ));
            }
        }
        let full_places = self.sites(&found.epochs);
        retests
            .subsets
            .entry(BTreeSet::new())
            .or_insert_with(|| Retest::Failed(full_places.clone()));
        let thin_places = self.thin_slice_sites(&found.epochs, &full_places);

        if let Some((used_places, minimal, verified_images)) = minimize_repair_sites(
            full_places,
            thin_places,
            &mut retests.subsets,
            |subset| self.retest(schedule, &Repair::At(subset.clone())),
        ) {
            return self.build_missing_barrier(&used_places, &minimal, verified_images);
        }

        unrepaired(
            "a barrier after every step repairs the schedule, but no set of places was found"
                .to_owned(),
        )
    }
}

/// Formats a human-readable explanation for [`DualSliceBlame`].
fn format_dual_slice_explanation(
    crash_rule_name: &str,
    lost_on_crash: &[CrashTapeDelta],
    impl_mutations: &[BlamedMutation],
    spec_name: &str,
    allowed_spec_states: &[BTreeMap<String, Val>],
    mismatch: &str,
) -> String {
    let mut explanation = String::new();
    if lost_on_crash.is_empty() {
        let _ = write!(explanation, "state reset across crash at `{crash_rule_name}`");
    } else {
        let deltas: Vec<String> = lost_on_crash
            .iter()
            .map(|d| format!("`{}` (fault {})", d.tape, show_val(&d.fault)))
            .collect();
        let _ = write!(
            explanation,
            "persistent tape(s) {} changed across crash at `{crash_rule_name}`",
            deltas.join(", ")
        );
    }
    if !impl_mutations.is_empty() {
        let muts: Vec<String> = impl_mutations
            .iter()
            .map(|m| {
                format!(
                    "inc{}#{} {}({})",
                    m.incarnation, m.step_index, m.rule_name, m.tape
                )
            })
            .collect();
        let _ = write!(explanation, " after mutation(s) [{}]", muts.join(", "));
    }
    let spec_states: Vec<String> = allowed_spec_states
        .iter()
        .map(|tapes| {
            let fields: Vec<String> = tapes
                .iter()
                .map(|(k, v)| format!("{k}={}", show_val(v)))
                .collect();
            format!("{{{}}}", fields.join(", "))
        })
        .collect();
    let _ = write!(
        explanation,
        "; post-recovery diverged from `{spec_name}` ({}): {mismatch}",
        spec_states.join(" | ")
    );
    explanation
}

/// Splits `items` into `n.min(items.len()).max(1)` balanced contiguous chunks.
fn partition_chunks<T: Clone>(items: &[T], n: usize) -> Vec<Vec<T>> {
    let count = n.min(items.len()).max(1);
    let base = items.len() / count;
    let rem = items.len() % count;
    let mut out = Vec::with_capacity(count);
    let mut start = 0;
    for i in 0..count {
        let len = base + usize::from(i < rem);
        out.push(items[start..start + len].to_vec());
        start += len;
    }
    out
}

/// Inverted-polarity 3-valued Zeller `ddmin` over candidate repair sites.
///
/// Repair predicate: `is_repair(S) := matches!(eval(S), Retest::Passed(_))`.
/// Both `Retest::Failed(_)` and `Retest::Undecided(_)` map to `false`.
///
/// Reuses the caller-provided `memo` map across all subset evaluations and guarantees 1-minimality
/// of the returned item slice (preserving original item order).
fn ddmin_repair<T, F>(
    mut items: Vec<T>,
    mut verified_images: usize,
    memo: &mut HashMap<BTreeSet<T>, Retest>,
    mut eval: F,
) -> (Vec<T>, usize)
where
    T: Clone + Ord + std::hash::Hash,
    F: FnMut(&BTreeSet<T>) -> Retest,
{
    let mut is_repair = |candidate: &[T]| -> Option<usize> {
        let key: BTreeSet<T> = candidate.iter().cloned().collect();
        let outcome = if let Some(cached) = memo.get(&key) {
            cached.clone()
        } else {
            let res = eval(&key);
            memo.insert(key, res.clone());
            res
        };
        match outcome {
            Retest::Passed(images) => Some(images),
            Retest::Failed(_) | Retest::Undecided(_) => None,
        }
    };

    if items.is_empty() {
        return (items, verified_images);
    }
    if items.len() == 1 {
        if let Some(images) = is_repair(&[]) {
            return (Vec::new(), images);
        }
        return (items, verified_images);
    }

    let mut n: usize = 2;
    while items.len() >= 2 {
        let chunks = partition_chunks(&items, n);
        let count = chunks.len();
        let mut reduced = false;

        if count >= 2 {
            for chunk in &chunks {
                if let Some(images) = is_repair(chunk) {
                    items.clone_from(chunk);
                    verified_images = images;
                    n = 2;
                    reduced = true;
                    break;
                }
            }
        }
        if reduced {
            continue;
        }

        if count > 2 {
            for skip in 0..count {
                let mut complement = Vec::with_capacity(items.len() - chunks[skip].len());
                for (i, chunk) in chunks.iter().enumerate() {
                    if i != skip {
                        complement.extend_from_slice(chunk);
                    }
                }
                if let Some(images) = is_repair(&complement) {
                    items = complement;
                    verified_images = images;
                    n = (count - 1).max(2);
                    reduced = true;
                    break;
                }
            }
        }
        if reduced {
            continue;
        }

        if count < items.len() {
            n = (count * 2).min(items.len());
        } else {
            break;
        }
    }

    if items.len() == 1
        && let Some(images) = is_repair(&[])
    {
        return (Vec::new(), images);
    }

    (items, verified_images)
}

/// Runs thin-slice candidate pruning with automatic fallback to the full unpruned candidate set
/// (plus multi-round site expansion on `Retest::Failed(more)`), minimizing any passing candidate
/// set with [`ddmin_repair`] while sharing `memo` across every phase.
fn minimize_repair_sites<F>(
    full_places: Vec<Site>,
    thin_places: Vec<Site>,
    memo: &mut HashMap<BTreeSet<Site>, Retest>,
    mut eval: F,
) -> Option<(Vec<Site>, Vec<Site>, usize)>
where
    F: FnMut(&BTreeSet<Site>) -> Retest,
{
    let mut eval_memo = |memo: &mut HashMap<BTreeSet<Site>, Retest>, sites: &BTreeSet<Site>| {
        if let Some(cached) = memo.get(sites) {
            return cached.clone();
        }
        let outcome = eval(sites);
        memo.insert(sites.clone(), outcome.clone());
        outcome
    };

    // Phase 1: thin-slice fast path (strictly smaller non-empty pruned set).
    // Automatically falls back to `full_places` on `Failed` or `Undecided`.
    if !thin_places.is_empty() && thin_places.len() < full_places.len() {
        let thin_set: BTreeSet<Site> = thin_places.iter().cloned().collect();
        if let Retest::Passed(images) = eval_memo(memo, &thin_set) {
            let (minimal, verified) = ddmin_repair(thin_places.clone(), images, memo, eval);
            return Some((thin_places, minimal, verified));
        }
    }

    // Phase 2: full unpruned candidate set with multi-round expansion + ddmin.
    let mut places = full_places;
    for _ in 0..MAX_REPAIR_ROUNDS {
        let candidate_set: BTreeSet<Site> = places.iter().cloned().collect();
        match eval_memo(memo, &candidate_set) {
            Retest::Passed(images) => {
                let (minimal, verified) = ddmin_repair(places.clone(), images, memo, eval);
                return Some((places, minimal, verified));
            }
            Retest::Failed(more) => {
                let known = places.len();
                let mut combined = UniqueVec::from_vec(more);
                for site in places {
                    combined.push(site);
                }
                places = combined.into_vec();
                if places.len() == known {
                    break;
                }
            }
            Retest::Undecided(_) => break,
        }
    }
    None
}

/// Number of rows that take one item of each column; at most `usize::MAX / 2`.
fn product(lens: &[usize]) -> usize {
    let total = lens.iter().try_fold(1_usize, |n, c| n.checked_mul(*c));
    total.unwrap_or(usize::MAX).min(usize::MAX / 2)
}

/// A step near `total / count` that visits all of `0..total`, modulo `total`.
fn coprime_stride(total: usize, count: usize) -> usize {
    const fn gcd(mut a: usize, mut b: usize) -> usize {
        while b != 0 {
            (a, b) = (b, a % b);
        }
        a
    }
    let mut stride = (total / count).max(1);
    while gcd(stride, total) != 1 {
        stride += 1;
    }
    stride
}

/// Up to `cap` distinct rows of item positions, one position for each column of length `lens`.
///
/// All rows are in mixed-radix order when they fit.
/// Otherwise the sample first takes every item of every column, as far as `cap` allows, and then
/// spreads over the product.
fn sample_rows(lens: &[usize], cap: usize) -> Vec<Vec<usize>> {
    let total = product(lens);
    if total == 0 || cap == 0 {
        return Vec::new();
    }
    let digits = |mut row: usize| -> Vec<usize> {
        lens.iter()
            .map(|len| {
                let digit = row % len;
                row /= len;
                digit
            })
            .collect()
    };
    if total <= cap {
        return (0..total).map(digits).collect();
    }
    let strides: Vec<usize> = lens.iter().map(|len| coprime_stride(*len, cap)).collect();
    let widest = lens.iter().copied().max().unwrap_or(1);
    let covering = (0..widest.min(cap))
        .map(|k| lens.iter().zip(&strides).map(|(len, stride)| k * stride % len).collect());
    let stride = coprime_stride(total, cap);
    let scattered = (0..total)
        .scan(0, |at, _| {
            let now = *at;
            *at = (now + stride) % total;
            Some(now)
        })
        .map(digits);
    let mut seen = HashSet::new();
    covering
        .chain(scattered)
        .filter(|row: &Vec<usize>| seen.insert(row.clone()))
        .take(cap)
        .collect()
}

fn show_val(v: &Val) -> String {
    match v {
        Val::Int(_, n) => n.to_string(),
        other => canonicalize_val(other),
    }
}

fn show_call((rule, args): &Call) -> String {
    let args: Vec<String> = args.iter().map(show_val).collect();
    format!("{rule}({})", args.join(", "))
}

fn show_result(result: &Result<Option<Val>, Halt>) -> String {
    match result {
        Ok(v) => show_val(v.as_ref().unwrap_or(&Val::Unit)),
        Err(halt) => halt.to_string(),
    }
}

/// Whether `e` can be evaluated without an environment and without effects.
fn is_closed(e: &Expr) -> bool {
    match e {
        Expr::Var(..) => return false,
        Expr::MachineInit { hook_binds, .. } if !hook_binds.is_empty() => return false,
        Expr::MachineRun {
            hook_binds,
            handle_arms,
            ..
        } if !hook_binds.is_empty() || !handle_arms.is_empty() => return false,
        _ => {}
    }
    let mut closed = true;
    for_each_child(e, &mut |c| closed &= is_closed(c));
    closed
}

/// Runs and calls that the tests of a program contain.
struct Harvest<'a> {
    program: &'a CoreProgram,
    eval: &'a Evaluator<'a>,
}

impl Harvest<'_> {
    fn walk(&self, visit: &mut dyn FnMut(&Expr) -> bool) {
        fn go(e: &Expr, visit: &mut dyn FnMut(&Expr) -> bool) {
            if visit(e) {
                for_each_child(e, &mut |c| go(c, visit));
            }
        }
        for t in self.program.tests.iter().filter(|t| t.hook_binds.is_empty()) {
            go(&t.body, visit);
        }
    }

    /// Largest closed expressions of type `Trace<machine>`.
    fn traces(&self, machine: &CoreMachine) -> Vec<Expr> {
        let mut out = Vec::new();
        self.walk(&mut |e| {
            let found = is_trace_of(e, machine) && is_closed(e);
            if found {
                out.push(e.clone());
            }
            !found
        });
        out
    }

    fn arguments(&self, rule: &RuleDecl, args: &[Expr]) -> Option<Vec<Val>> {
        let tys = params(rule);
        if tys.len() != args.len() {
            return None;
        }
        tys.into_iter()
            .zip(args)
            .map(|(ty, e)| {
                let v = is_closed(e).then(|| self.eval.closed(e)).flatten()?;
                Some(coerce_type(ty, v))
            })
            .collect()
    }

    /// Calls of input rules of `subject` with closed arguments, in source order.
    fn calls(&self, subject: &Subject<'_>) -> Vec<Call> {
        let mut out = Vec::new();
        self.walk(&mut |e| {
            if let Expr::MethodCall {
                base, method, args, ..
            } = e
                && is_trace_of(base, subject.machine)
                && let Some(rule) = subject.input_rule(method)
                && let Some(args) = self.arguments(rule, args)
            {
                out.push((method.clone(), args));
            }
            true
        });
        out
    }

    /// Initial tapes and input calls of every closed run of `subject`.
    ///
    /// The calls are empty when the run takes input rules inside a function or query.
    fn runs(&self, subject: &Subject<'_>, max_steps: usize) -> Vec<(Tapes, Vec<Call>)> {
        let mut out = Vec::new();
        for run in self.traces(subject.machine) {
            let mut e = &run;
            let mut outer = Vec::new();
            while let Expr::MethodCall {
                base, method, args, ..
            } = e
            {
                outer.push((method, args));
                e = base;
            }
            let Some(Val::List(trace)) = self.eval.closed(e) else {
                continue;
            };
            let Some(Val::Step(first)) = trace.first() else {
                continue;
            };
            let init = subject.initial(self.eval, first.tapes.clone());
            if first.state != init.state {
                continue;
            }
            let script = if self.is_automatic_run(subject, &trace, &init, max_steps) {
                outer
                    .into_iter()
                    .rev()
                    .filter(|(method, args)| *method != "resume" || !args.is_empty())
                    .map_while(|(method, args)| {
                        let rule = subject.input_rule(method)?;
                        Some((method.clone(), self.arguments(rule, args)?))
                    })
                    .collect()
            } else {
                Vec::new()
            };
            out.push((init.tapes, script));
        }
        out
    }

    fn is_automatic_run(
        &self,
        subject: &Subject<'_>,
        trace: &[Val],
        init: &Config,
        max_steps: usize,
    ) -> bool {
        let mut config = init.clone();
        trace.len() <= max_steps + 1
            && trace.iter().skip(1).all(|step| {
                let Ok(Some((_, fired))) = subject.automatic(self.eval, &config) else {
                    return false;
                };
                config = fired.config;
                matches!(step, Val::Step(s) if s.tapes == config.tapes && s.state == config.state)
            })
    }
}

/// Up to `cap` rows that take one value of each column, in mixed-radix order.
fn rows(columns: &[Vec<Val>], cap: usize) -> Vec<Vec<Val>> {
    let total = columns
        .iter()
        .try_fold(1_usize, |n, c| n.checked_mul(c.len()))
        .unwrap_or(usize::MAX);
    (0..total.min(cap))
        .map(|mut row| {
            columns
                .iter()
                .map(|c| {
                    let v = c[row % c.len()].clone();
                    row /= c.len();
                    v
                })
                .collect()
        })
        .collect()
}

/// Up to `cap` generated argument rows; each value of each input occurs before other combinations.
fn argument_rows(types: &TypeGen<'_>, tys: &[&TypeExpr], cap: usize) -> Vec<Vec<Val>> {
    let Some((last, init)) = tys.split_last() else {
        return vec![Vec::new()];
    };
    let ty = init.iter().rev().fold(TypeExpr::clone(last), |rest, ty| {
        TypeExpr::pair(Box::new(TypeExpr::clone(ty)), Box::new(rest))
    });
    types
        .samples(&ty, SAMPLE_DEPTH + init.len(), cap)
        .into_iter()
        .map(|mut rest| {
            let mut row = Vec::new();
            for _ in init {
                if let Val::Tuple(a, b) = rest {
                    row.push(*a);
                    rest = *b;
                }
            }
            row.push(rest);
            row
        })
        .collect()
}

/// `row` with another value of one input, the last input first: calls that share all other inputs.
fn variations(types: &TypeGen<'_>, tys: &[&TypeExpr], row: &[Val]) -> Vec<Vec<Val>> {
    if tys.len() < 2 {
        return Vec::new();
    }
    (0..tys.len())
        .rev()
        .filter_map(|i| {
            let values = types.samples(tys[i], SAMPLE_DEPTH, MAX_CALLS_PER_RULE);
            let mut other = row.to_vec();
            other[i] = values.into_iter().find(|v| *v != row[i])?;
            Some(other)
        })
        .collect()
}

/// Argument rows of the read rule `name` that take the values in `used`.
fn used_rows(
    types: &TypeGen<'_>,
    tys: &[&TypeExpr],
    used: &[(&TypeExpr, Val)],
    name: &str,
    tally: &mut Tally,
) -> Vec<Vec<Val>> {
    let columns: Vec<Vec<Val>> = tys
        .iter()
        .map(|ty| {
            let values = used.iter().filter(|(of, _)| of == ty).map(|(_, v)| v.clone());
            let values: Vec<Val> = values.collect();
            if values.is_empty() {
                types.samples(ty, SAMPLE_DEPTH, MAX_CALLS_PER_RULE)
            } else {
                values
            }
        })
        .collect();
    let lens: Vec<usize> = columns.iter().map(Vec::len).collect();
    let cap = lens.iter().copied().max().unwrap_or(1).max(MAX_PROBE_ROWS);
    if product(&lens) > cap {
        tally.skipped.insert(format!(
            "`{name}` is probed with {cap} of {} combinations of used values",
            product(&lens)
        ));
    }
    sample_rows(&lens, cap)
        .into_iter()
        .map(|row| columns.iter().zip(row).map(|(c, i)| c[i].clone()).collect())
        .collect()
}

/// Insertion-ordered deduplicating vector backed by a `HashSet` for `O(1)` membership checks.
struct UniqueVec<T> {
    items: Vec<T>,
    seen: HashSet<T>,
}

impl<T: Eq + std::hash::Hash + Clone> UniqueVec<T> {
    fn new() -> Self {
        Self {
            items: Vec::new(),
            seen: HashSet::new(),
        }
    }

    fn from_vec(items: Vec<T>) -> Self {
        let seen = items.iter().cloned().collect();
        Self { items, seen }
    }

    fn push(&mut self, item: T) {
        if !self.seen.contains(&item) {
            self.seen.insert(item.clone());
            self.items.push(item);
        }
    }

    fn len(&self) -> usize {
        self.items.len()
    }

    fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    fn as_slice(&self) -> &[T] {
        &self.items
    }

    fn into_vec(self) -> Vec<T> {
        self.items
    }
}

fn machine_of<'a>(program: &'a CoreProgram, ty: &TypeExpr) -> Option<&'a CoreMachine> {
    match ty.unrestricted() {
        TypeExpr::Named(n, args) if args.is_empty() => program.machines.iter().find(|m| m.name == *n),
        _ => None,
    }
}

fn type_label(ty: &TypeExpr) -> String {
    match ty.unrestricted() {
        TypeExpr::Named(n, _) => n.clone(),
        other => format!("{other:?}"),
    }
}

impl<'a> Engine<'a> {
    fn new(
        program: &'a CoreProgram,
        refinement: &'a CoreRefinement,
        config: &'a CrashRefinementConfig,
        types: &TypeGen<'_>,
        tally: &mut Tally,
    ) -> Result<Self, String> {
        let (rt, runs) = CrashRuntime::new(
            program,
            refinement,
            config.max_boot_steps,
            config.max_images_per_point,
            config.limits,
            types,
            tally,
        )?;
        let mut engine = Self {
            rt,
            config,
            runs,
            compound: BTreeMap::new(),
        };
        engine.compound = engine.compound_rules();
        Ok(engine)
    }

    /// Rules of the implementation that change persistent tapes more than once.
    fn compound_rules(&self) -> BTreeMap<String, String> {
        let imp = self.rt.imp.machine;
        let mut out = BTreeMap::new();
        for rule in &imp.rules {
            let mut changes = self.rt.mutations.tape_changes(imp, rule);
            changes
                .retain(|(tape, n)| *n > 0 && self.rt.media.iter().any(|m| m.persist.tape == tape));
            if changes.iter().map(|(_, n)| n).sum::<usize>() < 2 {
                continue;
            }
            let tapes: Vec<String> = changes.iter().map(|(tape, _)| format!("`{tape}`")).collect();
            let tapes = match &tapes[..] {
                [tape] => format!("persistent tape {tape}"),
                _ => format!("persistent tapes {}", tapes.join(", ")),
            };
            out.insert(
                rule.name.clone(),
                format!(
                    "rule `{}::{}` performs multiple mutations on {tapes} in one atomic step; split into typestate rules so crashes between them are tested",
                    imp.name, rule.name
                ),
            );
        }
        out
    }

    /// Schedules of two calls, the pairs of rules that change state first.
    ///
    /// Every pair of rules gets the same share, and pairs of calls that share an argument come
    /// first in it.
    fn call_pairs(&self) -> Vec<Vec<Call>> {
        let mut rules: Vec<(u8, Vec<&Call>)> = Vec::new();
        for call in &self.rt.calls {
            if let Some((_, known)) = rules.iter_mut().find(|(_, known)| known[0].0 == call.0) {
                known.push(call);
                continue;
            }
            let changes = |s: &Subject<'_>| self.rt.mutations.mutates(&s.machine.name, &call.0);
            let rank = if changes(&self.rt.spec) {
                0
            } else if changes(&self.rt.imp) {
                1
            } else {
                2
            };
            rules.push((rank, vec![call]));
        }
        let mut groups: Vec<(u8, Vec<Vec<Call>>)> = Vec::new();
        for (rank_a, first) in &rules {
            for (rank_b, second) in &rules {
                let mut pairs = Vec::new();
                for (i, a) in first.iter().enumerate() {
                    for (j, b) in second.iter().enumerate() {
                        let priority = if a == b && !a.1.is_empty() {
                            2
                        } else {
                            u8::from(!a.1.is_empty() && !a.1.iter().any(|v| b.1.contains(v)))
                        };
                        let turn = (j + second.len() - i % second.len()) % second.len();
                        pairs.push(((priority, turn, i), vec![Call::clone(a), Call::clone(b)]));
                    }
                }
                pairs.sort_by_key(|(key, _)| *key);
                groups.push((rank_a + rank_b, pairs.into_iter().map(|(_, pair)| pair).collect()));
            }
        }
        groups.sort_by_key(|(rank, _)| *rank);
        let limit = groups.len().clamp(MAX_CALL_PAIRS, MAX_RULE_PAIRS);
        let longest = groups.iter().map(|(_, pairs)| pairs.len()).max().unwrap_or(0);
        (0..longest)
            .flat_map(|turn| groups.iter().filter_map(move |(_, pairs)| pairs.get(turn)))
            .take(limit)
            .cloned()
            .collect()
    }

    /// Schedules from the initial states of the tests, or from a generated state without tests:
    /// single calls, then the calls of each test, then pairs of calls.
    fn schedules(&self, types: &TypeGen<'_>, tally: &mut Tally) -> Vec<Schedule> {
        let harvest = Harvest {
            program: self.rt.eval.program,
            eval: &self.rt.eval,
        };
        let max_steps = self.config.max_boot_steps;
        let mut runs = self.runs.clone();
        if runs.is_empty() {
            let generated: Option<Tapes> = self
                .rt
                .imp
                .machine
                .tapes
                .iter()
                .map(|t| {
                    let first = types.samples(&t.ty, SAMPLE_DEPTH, 1).pop()?;
                    Some((t.name.clone(), first))
                })
                .collect();
            runs.extend(generated.map(|first| (first, Vec::new())));
        }
        let mut tested: UniqueVec<SpecRun> = UniqueVec::new();
        for (tapes, _) in harvest.runs(&self.rt.spec, max_steps) {
            if let Ok(run) = self.rt.spec_run(tapes) {
                tested.push(run);
            }
        }
        let mut inits: Vec<Start> = Vec::new();
        let mut unrelated = BTreeSet::new();
        for (tapes, script) in runs {
            let init = self.rt.flushed(self.rt.imp.initial(&self.rt.eval, tapes));
            if let Some((_, _, scripts)) = inits.iter_mut().find(|(known, ..)| **known == init) {
                scripts.push(script);
                continue;
            }
            let mut epoch = Epoch::boot(&self.rt.imp, init.clone());
            if let Err(halt) = self.rt.settle(&mut epoch, &Repair::none()) {
                tally.undecided.insert(format!("first boot: {halt}"));
                continue;
            }
            let spec = self
                .rt
                .spec_candidates(tested.as_slice(), types, &epoch)
                .into_iter()
                .find(|run| {
                    let run = std::slice::from_ref(run);
                    matches!(self.rt.observe(&epoch, run), Observation::Agrees(_))
                });
            match spec {
                Some(spec) => {
                    inits.push((Rc::new(init), Rc::new(spec), UniqueVec::from_vec(vec![script])));
                }
                None => {
                    unrelated.insert(canonicalize_val(&self.rt.imp.step(&init, Val::None)));
                }
            }
        }
        if !unrelated.is_empty() {
            tally.undecided.insert(format!(
                "no related state of `{spec}` found for {} tested initial state(s) (add a matching `{spec}::init` test if reachable)",
                unrelated.len(),
                spec = self.rt.spec.machine.name
            ));
        }
        let pairs = self.call_pairs();
        let singles: Vec<Vec<Call>> = self.rt.calls.iter().map(|c| vec![c.clone()]).collect();
        let mut out: Vec<Schedule> = Vec::new();
        for phase in 0..3 {
            for (init, spec, scripts) in &inits {
                let phase_calls = match phase {
                    0 => singles.as_slice(),
                    1 => scripts.as_slice(),
                    _ => pairs.as_slice(),
                };
                out.extend(phase_calls.iter().filter(|c| !c.is_empty()).map(|calls| Schedule {
                    init: Rc::clone(init),
                    spec: Rc::clone(spec),
                    calls: calls.clone(),
                }));
            }
        }
        out
    }

    fn run(&self, schedules: &[Schedule], tally: &mut Tally, report: &mut CrashRefinementReport) {
        for schedule in schedules {
            if self.rt.eval.fault.borrow().is_some() {
                return;
            }
            let found = self.explore(schedule, &Repair::none(), tally);
            report.traces_checked += 1;
            if !found.is_empty() {
                let mut retests = RetestCache::default();
                let diverged = tally.diverged.as_deref();
                report.failures = found
                    .into_iter()
                    .map(|f| CrashRefinementFailure {
                        diagnosis: self.diagnose(schedule, &f, diverged, &mut retests),
                        dual_slice_blame: self.compute_dual_slice_blame(&f),
                        refinement: self.rt.refinement.name.clone(),
                        depth: f.depth,
                        crash_step_index: f.crash_step_index,
                        crash_rule_name: f.crash_rule_name,
                        faults: f.faults,
                        observed_mismatch: f.mismatch,
                        epochs: f.epochs,
                    })
                    .collect();
                return;
            }
            if tally.exhausted {
                tally.skipped.insert(format!(
                    "the budget of {} images ended the check in schedule {} of {}",
                    self.config.max_total_images,
                    report.traces_checked,
                    schedules.len()
                ));
                return;
            }
        }
    }
}

/// Interactive, steppable crash-refinement session sharing the exact single-step execution,
/// barrier, fault-enumeration, reboot, recovery, and refinement semantics of
/// [`check_crash_refinement`].
#[derive(Clone)]
pub struct CrashSession<'a> {
    rt: Rc<CrashRuntime<'a>>,
    init: Config,
    phase: CrashPhase,
    incarnation: u64,
    epoch: Epoch,
    current_crash_faults: Vec<(String, Val)>,
    completed_epochs: Vec<CrashEpochTrace>,
    allowed: Rc<Vec<SpecRun>>,
    pending_call: Option<PendingCall>,
    pending_reboot: Option<(Vec<(String, Val)>, Config)>,
    idle_auto_steps: usize,
    recovery_steps_taken: usize,
    total_steps: usize,
}

impl<'a> CrashSession<'a> {
    /// Creates an interactive crash session for `refinement_name` starting from the first
    /// harvested test initial state (or a generated initial state when no test exists), with
    /// initial boot settled and [`CrashPhase::Up`].
    ///
    /// # Errors
    ///
    /// Returns [`CrashSessionError::Setup`] if the program does not close, the refinement or its
    /// `crash` clause is missing, initial boot fails, or no related initial specification state
    /// can be found.
    pub fn new(
        program: &'a CoreProgram,
        refinement_name: &str,
        config: CrashRefinementConfig,
    ) -> Result<Self, CrashSessionError> {
        kayo_par::with_worker_stack(|| Self::build(program, refinement_name, None, None, config))
    }

    /// Creates an interactive crash session for `refinement_name` starting from explicit
    /// implementation initial tapes and optional specification initial tapes.
    ///
    /// Initial implementation tapes are flushed through declared barriers (matching
    /// [`check_crash_refinement`]) and initial automatic boot rules are settled to quiescence.
    ///
    /// # Errors
    ///
    /// Returns [`CrashSessionError::Setup`] if the refinement cannot be initialized or if the
    /// initial state does not agree with the specification.
    pub fn from_initial_tapes(
        program: &'a CoreProgram,
        refinement_name: &str,
        impl_tapes: BTreeMap<String, Val>,
        spec_tapes: Option<BTreeMap<String, Val>>,
        config: CrashRefinementConfig,
    ) -> Result<Self, CrashSessionError> {
        kayo_par::with_worker_stack(|| {
            Self::build(
                program,
                refinement_name,
                Some(impl_tapes),
                spec_tapes,
                config,
            )
        })
    }

    fn build(
        program: &'a CoreProgram,
        refinement_name: &str,
        explicit_impl: Option<Tapes>,
        explicit_spec: Option<Tapes>,
        config: CrashRefinementConfig,
    ) -> Result<Self, CrashSessionError> {
        let closed = closed_program(program)
            .map_err(|e| CrashSessionError::Setup(format!("program does not close: {e:?}")))?;
        let refinement = closed
            .refinements
            .iter()
            .find(|r| r.name == refinement_name)
            .ok_or_else(|| {
                CrashSessionError::Setup(format!("refinement `{refinement_name}` is not declared"))
            })?;
        let type_gen = TypeGen::new(closed);
        let mut tally = Tally::default();
        let (rt, runs) = CrashRuntime::new(
            closed,
            refinement,
            config.max_boot_steps,
            config.max_images_per_point,
            config.limits,
            &type_gen,
            &mut tally,
        )
        .map_err(CrashSessionError::Setup)?;

        let init_tapes = Self::resolve_initial_impl(&rt, explicit_impl, &runs, &type_gen)?;
        let init = rt.flushed(rt.imp.initial(&rt.eval, init_tapes));
        let mut epoch = Epoch::boot(&rt.imp, init.clone());
        if let Err(halt) = rt.settle(&mut epoch, &Repair::none()) {
            return Err(CrashSessionError::Setup(format!("first boot: {halt}")));
        }
        let spec = Self::resolve_initial_spec(
            &rt,
            explicit_spec,
            &epoch,
            &type_gen,
            config.max_boot_steps,
        )?;

        let total_steps = epoch.steps.len().saturating_sub(1);
        Ok(Self {
            rt: Rc::new(rt),
            init,
            phase: CrashPhase::Up,
            incarnation: 0,
            epoch,
            current_crash_faults: Vec::new(),
            completed_epochs: Vec::new(),
            allowed: Rc::new(vec![spec]),
            pending_call: None,
            pending_reboot: None,
            idle_auto_steps: 0,
            recovery_steps_taken: 0,
            total_steps,
        })
    }

    fn resolve_initial_impl(
        rt: &CrashRuntime<'_>,
        explicit_impl: Option<Tapes>,
        runs: &[HarvestedRun],
        type_gen: &TypeGen<'_>,
    ) -> Result<Tapes, CrashSessionError> {
        if let Some(explicit) = explicit_impl {
            return Ok(explicit);
        }
        if let Some((harvested, _)) = runs.first() {
            return Ok(harvested.clone());
        }
        rt.imp
            .machine
            .tapes
            .iter()
            .map(|t| {
                let first = type_gen.samples(&t.ty, SAMPLE_DEPTH, 1).pop()?;
                Some((t.name.clone(), first))
            })
            .collect::<Option<Tapes>>()
            .ok_or_else(|| {
                CrashSessionError::Setup(format!(
                    "could not generate initial tapes for `{}`",
                    rt.imp.machine.name
                ))
            })
    }

    fn resolve_initial_spec(
        rt: &CrashRuntime<'_>,
        explicit_spec: Option<Tapes>,
        epoch: &Epoch,
        type_gen: &TypeGen<'_>,
        max_boot_steps: usize,
    ) -> Result<SpecRun, CrashSessionError> {
        if let Some(spec_tapes) = explicit_spec {
            let run = rt
                .spec_run(spec_tapes)
                .map_err(|h| CrashSessionError::Setup(format!("spec init: {h}")))?;
            return match rt.observe(epoch, std::slice::from_ref(&run)) {
                Observation::Agrees(_) => Ok(run),
                Observation::Differs { text, .. } => Err(CrashSessionError::Setup(format!(
                    "initial states do not agree: {text}"
                ))),
                Observation::Undecided(reason) => Err(CrashSessionError::Setup(format!(
                    "initial state comparison undecided: {reason}"
                ))),
            };
        }
        let harvest = Harvest {
            program: rt.eval.program,
            eval: &rt.eval,
        };
        let mut tested: UniqueVec<SpecRun> = UniqueVec::new();
        for (tapes, _) in harvest.runs(&rt.spec, max_boot_steps) {
            if let Ok(run) = rt.spec_run(tapes) {
                tested.push(run);
            }
        }
        rt.spec_candidates(tested.as_slice(), type_gen, epoch)
            .into_iter()
            .find(|run| {
                matches!(
                    rt.observe(epoch, std::slice::from_ref(run)),
                    Observation::Agrees(_)
                )
            })
            .ok_or_else(|| {
                CrashSessionError::Setup(format!(
                    "no related initial state of `{}` found for `{}`",
                    rt.spec.machine.name, rt.imp.machine.name
                ))
            })
    }

    /// Creates an independent clone of this session at the current point so callers can explore
    /// alternative crash faults or schedules without mutating the original session.
    #[must_use]
    pub fn fork(&self) -> Self {
        self.clone()
    }

    /// Current lifecycle phase ([`CrashPhase::Up`], [`CrashPhase::Down`], or
    /// [`CrashPhase::Recovering`]).
    #[must_use]
    pub const fn phase(&self) -> CrashPhase {
        self.phase
    }

    /// Current implementation typestate value (or pre-reboot target state while
    /// [`CrashPhase::Down`]).
    #[must_use]
    pub fn state(&self) -> &Val {
        if let Some((_, cfg)) = &self.pending_reboot {
            &cfg.state
        } else {
            &self.epoch.config.state
        }
    }

    /// Current implementation tape values (or post-crash tapes awaiting reboot while
    /// [`CrashPhase::Down`]).
    #[must_use]
    pub fn tapes(&self) -> &BTreeMap<String, Val> {
        if let Some((_, cfg)) = &self.pending_reboot {
            &cfg.tapes
        } else {
            &self.epoch.config.tapes
        }
    }

    /// Number of completed crash-reboot cycles (`0` before the first reboot).
    #[must_use]
    pub const fn incarnation(&self) -> u64 {
        self.incarnation
    }

    /// Total rule and barrier transitions taken across all incarnations (excluding `__init__`).
    #[must_use]
    pub const fn step_count(&self) -> usize {
        self.total_steps
    }

    /// Step trace entries recorded in the current incarnation.
    #[must_use]
    pub fn current_epoch_steps(&self) -> &[StepTraceEntry] {
        &self.epoch.steps
    }

    /// Full multi-incarnation trace history including all crashed epochs and the active epoch
    /// (when [`CrashPhase::Up`] or [`CrashPhase::Recovering`]).
    #[must_use]
    pub fn history(&self) -> Vec<CrashEpochTrace> {
        let mut out = self.completed_epochs.clone();
        if self.phase != CrashPhase::Down {
            out.push(CrashEpochTrace {
                incarnation: usize::try_from(self.incarnation).unwrap_or(usize::MAX),
                crash_faults: self.current_crash_faults.clone(),
                steps: self.epoch.steps.clone(),
                end: TraceEnd::Ok,
            });
        }
        out
    }

    /// Whether an invoked observed operation is still in-flight awaiting automatic steps to
    /// quiescence.
    #[must_use]
    pub const fn has_pending_call(&self) -> bool {
        self.pending_call.is_some()
    }

    /// Declared crash barriers available for [`Self::insert_barrier`].
    #[must_use]
    pub fn barriers(&self) -> Vec<CrashBarrierSpec> {
        self.rt
            .barriers
            .iter()
            .enumerate()
            .map(|(index, b)| CrashBarrierSpec {
                index,
                tape: b.tape.to_owned(),
                rule: b.rule.to_owned(),
            })
            .collect()
    }

    /// Specification tape snapshots currently allowed at this point (uses `in_flight` while a
    /// call is pending, matching `Engine::advance`).
    #[must_use]
    pub fn allowed_spec_tapes(&self) -> Vec<BTreeMap<String, Val>> {
        let active = self
            .pending_call
            .as_ref()
            .map_or(&self.allowed, |p| &p.in_flight);
        active.iter().map(|run| run.config.tapes.clone()).collect()
    }

    /// When an observed call is in-flight, returns its `{ pre_allowed, post_after, in_flight }`
    /// specification tape bounds; returns `None` when no call is pending.
    #[must_use]
    pub fn pending_call_spec_bounds(&self) -> Option<PendingCallSpecBounds> {
        let pending = self.pending_call.as_ref()?;
        let map_tapes =
            |runs: &[SpecRun]| runs.iter().map(|r| r.config.tapes.clone()).collect::<Vec<_>>();
        Some(PendingCallSpecBounds {
            pre_allowed: map_tapes(&pending.pre_allowed),
            post_after: map_tapes(&pending.post_after),
            in_flight: map_tapes(&pending.in_flight),
        })
    }

    /// First soundness fault observed during evaluation, if any.
    #[must_use]
    pub fn last_soundness_fault(&self) -> Option<String> {
        self.rt.eval.fault.borrow().clone()
    }

    /// Compares the current implementation state against the currently allowed specification
    /// states without mutating session state.
    #[must_use]
    pub fn check_refinement(&self) -> CrashRefinementCheck {
        kayo_par::with_worker_stack(|| {
            let active = self
                .pending_call
                .as_ref()
                .map_or(&self.allowed, |p| &p.in_flight);
            self.observe_current(active)
        })
    }

    fn observe_current(&self, allowed: &[SpecRun]) -> CrashRefinementCheck {
        match self.rt.observe(&self.epoch, allowed) {
            Observation::Agrees(runs) => CrashRefinementCheck::Agrees {
                matching_spec_states: runs.len(),
            },
            Observation::Differs { text, .. } => {
                let stuck = self.rt.is_stuck(&self.epoch.config, allowed);
                let detail = if stuck {
                    let state = canonicalize_val(&self.epoch.config.state);
                    format!("recovery is stuck in {state}: no observed rule is enabled; {text}")
                } else {
                    text
                };
                CrashRefinementCheck::Mismatch {
                    detail,
                    recovery_stuck: stuck,
                }
            }
            Observation::Undecided(reason) => CrashRefinementCheck::Undecided(reason),
        }
    }

    fn map_rejected(call: &Call, rej: Rejected) -> CrashSessionError {
        match rej {
            Rejected::BothRefused => CrashSessionError::BothRefused {
                call: show_call(call),
            },
            Rejected::Mismatch(m) => CrashSessionError::RefinementMismatch { detail: m.detail },
            Rejected::Undecided(reason) => CrashSessionError::Undecided(reason),
        }
    }

    fn map_halt(halt: Halt) -> CrashSessionError {
        match halt {
            Halt::SoundnessFault(reason) => CrashSessionError::SoundnessFault(reason),
            Halt::Undecided(reason) => CrashSessionError::Undecided(reason),
            other => CrashSessionError::RefinementMismatch {
                detail: other.to_string(),
            },
        }
    }

    /// Invokes observed input rule `rule_name` with `args` in [`CrashPhase::Up`].
    ///
    /// If automatic rules become enabled, the call stays in-flight with exact
    /// `{ pre_allowed, post_after, in_flight }` semantics until automatic steps reach quiescence
    /// (via [`Self::step_auto`] or [`Self::settle_call`]). If no automatic rule is enabled,
    /// refinement against `post_after` is verified immediately.
    ///
    /// # Errors
    ///
    /// Returns [`CrashSessionError`] if the session is not [`CrashPhase::Up`], another call is
    /// already in-flight, both machines refuse the call, or the implementation diverges from the
    /// specification.
    pub fn invoke(
        &mut self,
        rule_name: &str,
        args: Vec<Val>,
    ) -> Result<CrashInvokeOutcome, CrashSessionError> {
        if self.phase != CrashPhase::Up {
            return Err(CrashSessionError::InvalidPhase {
                current: self.phase,
                expected: "Up",
            });
        }
        if let Some(pending) = &self.pending_call {
            return Err(CrashSessionError::CallInFlight {
                rule: pending.call.0.clone(),
            });
        }
        kayo_par::with_worker_stack(|| {
            let call = (rule_name.to_owned(), args);
            let (next, pending, returned) = self
                .rt
                .begin_call(&self.epoch, &self.allowed, &call)
                .map_err(|rej| Self::map_rejected(&call, rej))?;
            let has_auto = self
                .rt
                .has_enabled_auto(&next.config)
                .map_err(Self::map_halt)?;
            let step = next
                .steps
                .last()
                .cloned()
                .ok_or_else(|| CrashSessionError::Undecided("missing invoked step".to_owned()))?;
            if has_auto {
                self.epoch = next;
                self.pending_call = Some(pending);
                self.idle_auto_steps = 0;
                self.total_steps += 1;
                Ok(CrashInvokeOutcome {
                    step,
                    returned,
                    in_flight: true,
                })
            } else {
                self.rt
                    .finish_call(&next, &pending)
                    .map_err(|rej| Self::map_rejected(&call, rej))?;
                self.epoch = next;
                self.allowed = pending.post_after;
                self.pending_call = None;
                self.idle_auto_steps = 0;
                self.total_steps += 1;
                Ok(CrashInvokeOutcome {
                    step,
                    returned,
                    in_flight: false,
                })
            }
        })
    }

    /// Executes a single enabled automatic rule in [`CrashPhase::Up`], preserving
    /// `{ pre_allowed, post_after, in_flight }` while the call remains in-flight and finalizing
    /// refinement against `post_after` as soon as the machine reaches quiescence.
    ///
    /// # Errors
    ///
    /// Returns [`CrashSessionError`] if the session is not [`CrashPhase::Up`], the automatic step
    /// refuses/diverges, or post-quiescence refinement fails.
    pub fn step_auto(&mut self) -> Result<CrashAutoStep, CrashSessionError> {
        if self.phase != CrashPhase::Up {
            return Err(CrashSessionError::InvalidPhase {
                current: self.phase,
                expected: "Up",
            });
        }
        kayo_par::with_worker_stack(|| {
            let next_rule = self
                .rt
                .step_auto(&self.epoch.config)
                .map_err(Self::map_halt)?;
            let Some((rule, fired)) = next_rule else {
                if let Some(pending) = &self.pending_call {
                    self.rt
                        .finish_call(&self.epoch, pending)
                        .map_err(|rej| Self::map_rejected(&pending.call, rej))?;
                    self.allowed = Rc::clone(&pending.post_after);
                    self.pending_call = None;
                }
                self.idle_auto_steps = 0;
                return Ok(CrashAutoStep::Quiescent);
            };
            let taken = self
                .pending_call
                .as_ref()
                .map_or(self.idle_auto_steps, |p| p.auto_steps_taken);
            if taken >= self.rt.max_boot_steps {
                let halt = Halt::Divergent(taken);
                return Err(CrashSessionError::RefinementMismatch {
                    detail: halt.to_string(),
                });
            }
            let mut next = self.epoch.clone();
            next.push(&self.rt.imp, rule, Vec::new(), fired.config, fired.event);
            let more_auto = self
                .rt
                .has_enabled_auto(&next.config)
                .map_err(Self::map_halt)?;
            let step = next
                .steps
                .last()
                .cloned()
                .ok_or_else(|| CrashSessionError::Undecided("missing auto step".to_owned()))?;
            if more_auto {
                self.epoch = next;
                self.total_steps += 1;
                if let Some(pending) = &mut self.pending_call {
                    pending.auto_steps_taken += 1;
                } else {
                    self.idle_auto_steps += 1;
                }
                Ok(CrashAutoStep::Stepped {
                    step: Box::new(step),
                    settled: false,
                })
            } else {
                if let Some(pending) = &self.pending_call {
                    self.rt
                        .finish_call(&next, pending)
                        .map_err(|rej| Self::map_rejected(&pending.call, rej))?;
                    self.allowed = Rc::clone(&pending.post_after);
                    self.pending_call = None;
                }
                self.epoch = next;
                self.idle_auto_steps = 0;
                self.total_steps += 1;
                Ok(CrashAutoStep::Stepped {
                    step: Box::new(step),
                    settled: true,
                })
            }
        })
    }

    /// Runs [`Self::step_auto`] repeatedly until the machine is quiescent, returning every
    /// automatic step taken.
    ///
    /// # Errors
    ///
    /// Propagates any error from [`Self::step_auto`].
    pub fn settle_call(&mut self) -> Result<Vec<StepTraceEntry>, CrashSessionError> {
        let mut steps = Vec::new();
        loop {
            match self.step_auto()? {
                CrashAutoStep::Stepped { step, settled } => {
                    steps.push(*step);
                    if settled {
                        return Ok(steps);
                    }
                }
                CrashAutoStep::Quiescent => return Ok(steps),
            }
        }
    }

    /// Applies declared barrier `barrier_idx` at the current step (valid in [`CrashPhase::Up`]
    /// and [`CrashPhase::Recovering`]).
    ///
    /// Preserves `pending_call { pre_allowed, post_after, in_flight }` across the barrier while
    /// automatic rules remain enabled, and finalizes `pending_call` if the barrier causes the
    /// machine to become quiescent.
    ///
    /// # Errors
    ///
    /// Returns [`CrashSessionError`] if the session is [`CrashPhase::Down`], `barrier_idx` is out
    /// of range, or executing the barrier rule fails.
    pub fn insert_barrier(
        &mut self,
        barrier_idx: usize,
    ) -> Result<StepTraceEntry, CrashSessionError> {
        if self.phase == CrashPhase::Down {
            return Err(CrashSessionError::InvalidPhase {
                current: self.phase,
                expected: "Up or Recovering",
            });
        }
        if barrier_idx >= self.rt.barriers.len() {
            return Err(CrashSessionError::InvalidBarrier(format!(
                "barrier index {barrier_idx} out of bounds ({} declared)",
                self.rt.barriers.len()
            )));
        }
        kayo_par::with_worker_stack(|| {
            let mut next = self.epoch.clone();
            self.rt
                .flush_index(&mut next, barrier_idx)
                .map_err(Self::map_halt)?;
            let step = next
                .steps
                .last()
                .cloned()
                .ok_or_else(|| CrashSessionError::Undecided("missing barrier step".to_owned()))?;
            if self.phase == CrashPhase::Up
                && let Some(pending) = &self.pending_call
            {
                let more_auto = self
                    .rt
                    .has_enabled_auto(&next.config)
                    .map_err(Self::map_halt)?;
                if !more_auto {
                    self.rt
                        .finish_call(&next, pending)
                        .map_err(|rej| Self::map_rejected(&pending.call, rej))?;
                    self.allowed = Rc::clone(&pending.post_after);
                    self.pending_call = None;
                }
            }
            self.epoch = next;
            self.total_steps += 1;
            Ok(step)
        })
    }

    /// Convenience wrapper around [`Self::insert_barrier`] selecting a barrier by `(tape, rule)`.
    ///
    /// # Errors
    ///
    /// Returns [`CrashSessionError::InvalidBarrier`] if no declared barrier matches `(tape, rule)`,
    /// or propagates any error from [`Self::insert_barrier`].
    pub fn insert_barrier_by_name(
        &mut self,
        tape: &str,
        rule: &str,
    ) -> Result<StepTraceEntry, CrashSessionError> {
        let idx = self
            .rt
            .barriers
            .iter()
            .position(|b| b.tape == tape && b.rule == rule)
            .ok_or_else(|| {
                CrashSessionError::InvalidBarrier(format!(
                    "no declared barrier `{tape}.{rule}`"
                ))
            })?;
        self.insert_barrier(idx)
    }

    /// Enumerates all legal disk/power-loss fault combinations available from the current state.
    ///
    /// Returns an empty vector while [`CrashPhase::Down`].
    #[must_use]
    pub fn crash_faults(&self) -> Vec<CrashFaultOption> {
        if self.phase == CrashPhase::Down {
            return Vec::new();
        }
        kayo_par::with_worker_stack(|| {
            let mut tally = Tally::default();
            let step = self.epoch.steps.len().saturating_sub(1);
            self.rt
                .images(&self.epoch, step, &self.init, &mut tally)
                .into_iter()
                .enumerate()
                .map(|(index, img)| CrashFaultOption {
                    index,
                    faults: img.faults,
                    resulting_tapes: img.config.tapes,
                    resulting_state: img.config.state,
                })
                .collect()
        })
    }

    /// Cuts power using fault combination `fault_idx` from [`Self::crash_faults`], transitioning
    /// [`CrashPhase::Up`] or [`CrashPhase::Recovering`] -> [`CrashPhase::Down`].
    ///
    /// If an observed call is currently in-flight, the allowed specification states for recovery
    /// become `pending_call.in_flight` (`pre_allowed ∪ post_after`), matching `Engine::advance`.
    ///
    /// # Errors
    ///
    /// Returns [`CrashSessionError`] if the session is already [`CrashPhase::Down`] or if
    /// `fault_idx` is out of bounds.
    pub fn power_loss(&mut self, fault_idx: usize) -> Result<CrashFaultOption, CrashSessionError> {
        if self.phase == CrashPhase::Down {
            return Err(CrashSessionError::InvalidPhase {
                current: self.phase,
                expected: "Up or Recovering",
            });
        }
        kayo_par::with_worker_stack(|| {
            let mut tally = Tally::default();
            let step = self.epoch.steps.len().saturating_sub(1);
            let images = self.rt.images(&self.epoch, step, &self.init, &mut tally);
            let Some(image) = images.into_iter().nth(fault_idx) else {
                let available = self.crash_faults().len();
                return Err(CrashSessionError::InvalidFaultIndex {
                    index: fault_idx,
                    available,
                });
            };
            let crash_allowed = self
                .pending_call
                .take()
                .map_or_else(|| Rc::clone(&self.allowed), |p| p.in_flight);
            self.completed_epochs.push(CrashEpochTrace {
                incarnation: usize::try_from(self.incarnation).unwrap_or(usize::MAX),
                crash_faults: self.current_crash_faults.clone(),
                steps: self.epoch.steps.clone(),
                end: TraceEnd::Ok,
            });
            let option = CrashFaultOption {
                index: fault_idx,
                faults: image.faults.clone(),
                resulting_tapes: image.config.tapes.clone(),
                resulting_state: image.config.state.clone(),
            };
            self.pending_reboot = Some((image.faults, image.config));
            self.allowed = crash_allowed;
            self.phase = CrashPhase::Down;
            self.idle_auto_steps = 0;
            self.recovery_steps_taken = 0;
            Ok(option)
        })
    }

    /// Reboots the implementation into the post-crash persistent state and reboot typestate,
    /// transitioning [`CrashPhase::Down`] -> [`CrashPhase::Recovering`] and incrementing
    /// [`Self::incarnation`].
    ///
    /// # Errors
    ///
    /// Returns [`CrashSessionError::InvalidPhase`] if the session is not [`CrashPhase::Down`].
    pub fn reboot(&mut self) -> Result<StepTraceEntry, CrashSessionError> {
        if self.phase != CrashPhase::Down {
            return Err(CrashSessionError::InvalidPhase {
                current: self.phase,
                expected: "Down",
            });
        }
        let Some((faults, config)) = self.pending_reboot.take() else {
            return Err(CrashSessionError::Undecided(
                "missing post-crash state for reboot".to_owned(),
            ));
        };
        self.incarnation += 1;
        self.epoch = Epoch::boot(&self.rt.imp, config);
        self.current_crash_faults = faults;
        self.phase = CrashPhase::Recovering;
        self.recovery_steps_taken = 0;
        self.epoch
            .steps
            .first()
            .cloned()
            .ok_or_else(|| CrashSessionError::Undecided("missing reboot init step".to_owned()))
    }

    /// Executes one automatic recovery step in [`CrashPhase::Recovering`].
    ///
    /// When an automatic rule fires, the session stays in [`CrashPhase::Recovering`] so callers
    /// can inspect state, insert a barrier, or inject a mid-recovery crash. When no automatic rule
    /// is enabled, transitions [`CrashPhase::Recovering`] -> [`CrashPhase::Up`] and checks
    /// refinement against the allowed specification states.
    ///
    /// # Errors
    ///
    /// Returns [`CrashSessionError`] if the session is not [`CrashPhase::Recovering`], or if a
    /// recovery rule refuses, diverges past `max_boot_steps`, or hits a soundness fault.
    pub fn step_recovery(&mut self) -> Result<CrashRecoveryStep, CrashSessionError> {
        if self.phase != CrashPhase::Recovering {
            return Err(CrashSessionError::InvalidPhase {
                current: self.phase,
                expected: "Recovering",
            });
        }
        kayo_par::with_worker_stack(|| {
            match self.rt.step_auto(&self.epoch.config) {
                Ok(Some((rule, fired))) => {
                    if self.recovery_steps_taken >= self.rt.max_boot_steps {
                        return Err(CrashSessionError::RecoveryFailed {
                            detail: format!(
                                "recovery {}",
                                Halt::Divergent(self.recovery_steps_taken)
                            ),
                        });
                    }
                    self.recovery_steps_taken += 1;
                    self.epoch
                        .push(&self.rt.imp, rule, Vec::new(), fired.config, fired.event);
                    self.total_steps += 1;
                    let step = self.epoch.steps.last().cloned().ok_or_else(|| {
                        CrashSessionError::Undecided("missing recovery step".to_owned())
                    })?;
                    Ok(CrashRecoveryStep::Stepped(Box::new(step)))
                }
                Ok(None) => {
                    let refinement = self.observe_current(&self.allowed);
                    let steps_taken = self.recovery_steps_taken;
                    self.phase = CrashPhase::Up;
                    self.recovery_steps_taken = 0;
                    Ok(CrashRecoveryStep::Settled(CrashRecoveryOutcome {
                        steps_taken,
                        refinement,
                    }))
                }
                Err(Halt::Undecided(reason)) => Err(CrashSessionError::Undecided(reason)),
                Err(Halt::SoundnessFault(reason)) => Err(CrashSessionError::SoundnessFault(reason)),
                Err(halt) => Err(CrashSessionError::RecoveryFailed {
                    detail: format!("recovery {halt}"),
                }),
            }
        })
    }

    /// Runs automatic recovery steps until quiescent, transitions
    /// [`CrashPhase::Recovering`] -> [`CrashPhase::Up`], and returns the refinement verdict.
    ///
    /// # Errors
    ///
    /// Propagates any error from [`Self::step_recovery`].
    pub fn settle_recovery(&mut self) -> Result<CrashRecoveryOutcome, CrashSessionError> {
        if self.phase != CrashPhase::Recovering {
            return Err(CrashSessionError::InvalidPhase {
                current: self.phase,
                expected: "Recovering",
            });
        }
        loop {
            match self.step_recovery()? {
                CrashRecoveryStep::Stepped(_) => {}
                CrashRecoveryStep::Settled(outcome) => return Ok(outcome),
            }
        }
    }
}

/// Checks that refinement `refinement_name` of `program` holds across crashes.
///
/// Runs start from the initial states in the tests of `program`, and take the calls of the tests
/// and generated calls of the rules in `observes`.
/// The result is [`CrashStatus::Inconclusive`] when the refinement is unknown, has no `crash`
/// clause, has no run to check, exhausts [`CrashRefinementConfig::max_total_images`] without a
/// failure, or has a check without a verdict.
/// Such checks are a disagreement without a crash, an observed rule that cannot be compared, a
/// `map` that is not executable, an initial state of a test without a related state of the
/// specification, a crash point without a fault, and a rule that changes persistent
/// tapes more than once.
#[must_use]
pub fn check_crash_refinement(
    program: &CoreProgram,
    refinement_name: &str,
    config: &CrashRefinementConfig,
) -> CrashRefinementReport {
    kayo_par::with_worker_stack(|| check_refinement(program, refinement_name, config))
}

fn check_refinement(
    program: &CoreProgram,
    refinement_name: &str,
    config: &CrashRefinementConfig,
) -> CrashRefinementReport {
    let refinement = program.refinements.iter().find(|r| r.name == refinement_name);
    let label = |ty: Option<&TypeExpr>| ty.map(type_label).unwrap_or_default();
    let mut report = CrashRefinementReport {
        refinement: refinement_name.to_owned(),
        impl_machine: label(refinement.map(|r| &r.impl_ty)),
        spec_machine: label(refinement.map(|r| &r.spec_ty)),
        status: CrashStatus::Inconclusive,
        coverage: CrashCoverageMode::Sampled,
        traces_checked: 0,
        images_checked: 0,
        images_pruned_duplicates: 0,
        depth1_images: 0,
        depth2_images: 0,
        images_undecided: 0,
        failures: Vec::new(),
        soundness_fault: None,
        skipped_reasons: Vec::new(),
    };
    if refinement.is_none() {
        report.skipped_reasons.push(format!("refinement `{refinement_name}` is not declared"));
        return report;
    }
    let program = match closed_program(program) {
        Ok(closed) => closed,
        Err(refused) => {
            report.skipped_reasons.push(format!("undecided: the program does not close: {refused:?}"));
            return report;
        }
    };
    let Some(refinement) = program.refinements.iter().find(|r| r.name == refinement_name) else {
        report.skipped_reasons.push(format!("refinement `{refinement_name}` has no closed form"));
        return report;
    };
    let types = TypeGen::new(program);
    let mut tally = Tally::default();
    match Engine::new(program, refinement, config, &types, &mut tally) {
        Ok(engine) => {
            let schedules = engine.schedules(&types, &mut tally);
            engine.run(&schedules, &mut tally, &mut report);
            report.soundness_fault = engine.rt.eval.fault.take();
        }
        Err(reason) => {
            tally.skipped.insert(reason);
        }
    }
    report.images_checked = tally.images;
    report.images_pruned_duplicates = tally.pruned;
    report.depth1_images = tally.depth1;
    report.depth2_images = tally.deeper;
    report.images_undecided = tally.images_undecided;
    report.coverage = tally.coverage();
    report.status = if report.failures.is_empty() && report.soundness_fault.is_none() {
        tally.status()
    } else {
        CrashStatus::Failed
    };
    let undecided = tally.undecided.into_iter().map(|r| format!("undecided: {r}"));
    report.skipped_reasons = undecided.chain(tally.skipped).collect();
    report
}

/// [`check_crash_refinement`] for every refinement of `program` with a `crash` clause.
#[must_use]
pub fn check_all_crash_refinements(
    program: &CoreProgram,
    config: &CrashRefinementConfig,
) -> Vec<CrashRefinementReport> {
    program
        .refinements
        .iter()
        .filter(|r| r.crash.is_some())
        .map(|r| check_crash_refinement(program, &r.name, config))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::core_ir::IntWidth;
    use crate::lang::load_and_elaborate_with_overrides;
    use std::path::{Path, PathBuf};

    const CLAUSE: &str = "crash = { persist = disk.power_loss; faults = disk.crash_faults; barrier = disk.sync_all; };";

    fn spec_dir() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kayo-storage/spec")
    }

    fn read(name: &str) -> String {
        std::fs::read_to_string(spec_dir().join(name)).expect("storage spec")
    }

    /// `wal_examples.kayo` with `more` appended.
    fn storage(edit: impl Fn(String) -> String, more: &str) -> CoreProgram {
        let entry = spec_dir().join("wal_examples.kayo");
        let examples = read("wal_examples.kayo");
        let words = examples.split_whitespace().collect::<Vec<_>>().join(" ");
        assert_eq!(words.matches(CLAUSE).count(), 5);
        let overrides = BTreeMap::from([
            (spec_dir().join("kv_disk.kayo"), edit(read("kv_disk.kayo"))),
            (entry.clone(), edit(format!("{examples}\n{more}"))),
        ]);
        load_and_elaborate_with_overrides(&entry, &overrides)
            .unwrap_or_else(|e| panic!("{e}"))
            .1
    }

    fn at_depth(max_depth: usize) -> CrashRefinementConfig {
        CrashRefinementConfig {
            max_depth,
            ..CrashRefinementConfig::default()
        }
    }

    fn check(program: &CoreProgram, name: &str, max_depth: usize) -> CrashRefinementReport {
        let report = check_crash_refinement(program, name, &at_depth(max_depth));
        assert_eq!(report.images_checked, report.depth1_images + report.depth2_images);
        for failure in &report.failures {
            assert_eq!(failure.epochs.len(), failure.depth + 1);
            for (i, epoch) in failure.epochs.iter().enumerate() {
                assert_eq!(epoch.incarnation, i);
                assert_eq!(epoch.crash_faults.is_empty(), i == 0);
                assert_eq!(epoch.steps[0].rule_name, INIT_RULE_NAME);
            }
            let crashed = &failure.epochs[failure.depth - 1];
            let last = crashed.steps.last().expect("a step before the crash");
            assert_eq!(last.step_index, failure.crash_step_index);
            assert_eq!(last.rule_name, failure.crash_rule_name);
            assert_eq!(failure.epochs[failure.depth].crash_faults, failure.faults);
        }
        report
    }

    fn assert_passed(report: &CrashRefinementReport) {
        assert_eq!(report.status, CrashStatus::Passed, "{report:#?}");
        assert_eq!(report.coverage, CrashCoverageMode::Exhaustive);
        assert!(report.images_checked > 0);
    }

    fn assert_not_a_barrier(report: &CrashRefinementReport) {
        assert_eq!(report.status, CrashStatus::Failed, "{report:#?}");
        for f in &report.failures {
            assert!(
                matches!(&f.diagnosis, CrashDiagnosis::AtomicityOrRecovery { detail }
                    if detail.contains("still fails")),
                "{:?}",
                f.diagnosis
            );
        }
    }

    fn missing(f: &CrashRefinementFailure) -> Vec<(&str, Option<&str>)> {
        match &f.diagnosis {
            CrashDiagnosis::MissingBarrier {
                sites,
                verified_images,
            } => {
                assert!(*verified_images > 0);
                sites
                    .iter()
                    .map(|s| {
                        assert_eq!((&*s.barrier_tape, &*s.barrier_rule), ("disk", "sync_all"));
                        (&*s.before_rule, s.after_rule.as_deref())
                    })
                    .collect()
            }
            other => panic!("{other:?}"),
        }
    }

    fn assert_inconclusive(report: &CrashRefinementReport, reason: &str) {
        assert_eq!(report.status, CrashStatus::Inconclusive, "{report:#?}");
        assert_eq!(report.coverage, CrashCoverageMode::Sampled);
        let prefix = "undecided: ";
        assert!(
            report
                .skipped_reasons
                .iter()
                .any(|r| r.starts_with(prefix) && r.contains(reason)),
            "{:#?}",
            report.skipped_reasons
        );
    }

    fn client(name: &str, put: &str, get: &str, test: &str) -> String {
        let rules = format!("rule put(v: U8) {{ {put} }} rule get() -> U8 {{ {get} }}");
        machine(name, &rules, test)
    }

    /// A refinement of `KvSpec` by a machine with a `KvDisk` and the given states and rules.
    fn machine(name: &str, body: &str, test: &str) -> String {
        format!(
            "machine {name} : KvAbi {{
                 tapes {{ disk: KvDisk, }}
                 {body}
             }}
             refinement {name}RefinesKv : {name} => KvSpec {{ observes = {{ put, get }}; {CLAUSE} }}
             test {name}_run {{
                 {name}::init({{ disk: KvDisk::init({{ durable: Map::empty(), pending: [], next_id: 0 }}) }}){test}
             }}"
        )
    }

    #[test]
    fn r1_finds_the_one_failing_subset_of_four_writes() {
        let four = client(
            "FourMarks",
            "disk: d => d6, } where {
                 let (d1, _) = d.put(\"val\", encode(v));
                 let d2 = d1.sync(SyncScope::Key(\"val\"));
                 let (d3, _) = d2.put(\"k0\", encode(1));
                 let (d4, _) = d3.put(\"k1\", encode(1));
                 let (d5, _) = d4.put(\"k2\", encode(1));
                 let (d6, _) = d5.put(\"k3\", encode(1));",
            "disk: d => d5, } where {
                 let (d1, k0) = d.get(\"k0\");
                 let (d2, k1) = d1.get(\"k1\");
                 let (d3, k2) = d2.get(\"k2\");
                 let (d4, k3) = d3.get(\"k3\");
                 let (d5, val) = d4.get(\"val\");
                 if decode(k0) == 1 && decode(k1) == 0 && decode(k2) == 0 && decode(k3) == 1 {
                     TORN
                 } else {
                     decode(val)
                 }",
            ".put(15)",
        );
        let program = storage(|s| s, &four);
        let report = check(&program, "FourMarksRefinesKv", 1);
        assert_eq!(report.status, CrashStatus::Failed, "{report:#?}");
        assert_eq!(report.coverage, CrashCoverageMode::Sampled);
        assert!(report.skipped_reasons[0].contains("`FourMarks::put` performs multiple mutations"));
        assert_eq!(report.depth1_images, 17);
        let [failure] = report.failures.as_slice() else {
            panic!("{:#?}", report.failures);
        };
        assert_eq!(failure.crash_rule_name, "put");
        let mask = BTreeMap::from([("keep_mask".to_owned(), Val::Int(IntWidth::U64, 0b1001))]);
        assert_eq!(failure.faults, [("disk".to_owned(), Val::structure("KvFault", mask))]);
        assert_eq!(failure.observed_mismatch, "observed get() -> 255, KvSpec -> 15");
    }

    #[test]
    fn r2_a_torn_two_step_write_is_not_a_missing_barrier() {
        let program = storage(|s| s, "");
        for depth in [1, 2] {
            let report = check(&program, "NonAtomicTwoWriteRefinesKv", depth);
            assert_not_a_barrier(&report);
            for f in &report.failures {
                assert_eq!(f.depth, 1);
                assert!(["put", "sync_a", "write_b"].contains(&f.crash_rule_name.as_str()));
                assert!(f.observed_mismatch.contains("KvSpec -> 10 or 15"), "{}", f.observed_mismatch);
            }
        }
    }

    #[test]
    fn r3_lost_acknowledged_values_fail_against_the_specification() {
        let overwrite = machine(
            "LazyOverwrite",
            "states { Ready, Sync, }
             rule put(v: U8): Ready -> if old is Option::None { Sync } else { Ready } {
                 disk: d => d2,
             } where {
                 let (d1, old) = d.get(\"data\");
                 let (d2, _) = d1.put(\"data\", encode(v));
             }
             rule sync: Sync -> Ready { disk: d => d.sync_all(), }
             rule get() -> U8: Ready -> Ready { disk: d => d1, } where {
                 let (d1, res) = d.get(\"data\");
                 decode(res)
             }",
            ".put(1).resume().put(2)",
        );
        let program = storage(|s| s, &overwrite);
        let report = check(&program, "LazyOverwriteRefinesKv", 1);
        assert_eq!(report.status, CrashStatus::Failed, "{report:#?}");
        let failure = &report.failures[0];
        assert_eq!(failure.observed_mismatch, "observed get() -> 1, KvSpec -> 2");
        assert_eq!(missing(failure), [("put", None)]);

        let report = check(&program, "UnsyncedReadLeakRefinesKv", 1);
        assert_eq!(report.status, CrashStatus::Failed, "{report:#?}");
        let failure = &report.failures[0];
        assert_eq!(failure.observed_mismatch, "observed get() -> 10, KvSpec -> 15");
        assert_eq!(missing(failure), [("put", None)]);
    }

    #[test]
    fn r4_a_crash_during_recovery_shows_the_missing_wal_barrier() {
        let program = storage(|s| s, "");
        let name = "BuggyWalDepth2RefinesKv";
        assert_passed(&check(&program, name, 1));
        let report = check(&program, name, 2);
        assert_eq!(report.status, CrashStatus::Failed, "{report:#?}");
        for f in &report.failures {
            assert_eq!(f.depth, 2);
            assert_eq!(missing(f), [("boot_apply", Some("boot_clear"))]);
        }
        let rules = |f: &CrashRefinementFailure| -> Vec<String> {
            f.epochs[1].steps.iter().map(|s| s.rule_name.clone()).collect()
        };
        let boot = [INIT_RULE_NAME, "boot_scan", "boot_apply", "boot_clear"];
        assert!(report.failures.iter().all(|f| rules(f).starts_with(&boot.map(str::to_owned))));
        assert!(report.failures.iter().any(|f| rules(f) == boot), "{report:#?}");

        for max_depth in [2, 3] {
            let report = check(&program, "FixedWalRefinesKv", max_depth);
            assert_passed(&report);
            assert!(report.depth2_images > 0);
            assert!(report.images_pruned_duplicates > 0);
        }
        let single_epoch = CrashRefinementConfig {
            check_multi_epoch: false,
            ..CrashRefinementConfig::default()
        };
        let one = check_crash_refinement(&program, "FixedWalRefinesKv", &single_epoch);
        assert_passed(&one);
        let both = check(&program, "FixedWalRefinesKv", 2);
        assert!(both.depth2_images > one.depth2_images);
    }

    #[test]
    fn r5_a_repeated_replay_is_not_a_missing_barrier() {
        let program = storage(|s| s, "");
        assert_passed(&check(&program, "WarDoubleApplyRefinesKv", 1));
        let report = check(&program, "WarDoubleApplyRefinesKv", 2);
        assert_not_a_barrier(&report);
        assert!(report.failures.iter().all(|f| f.depth == 2));
        let mismatches: BTreeSet<&str> =
            report.failures.iter().map(|f| f.observed_mismatch.as_str()).collect();
        assert!(mismatches.contains("observed get() -> 20, KvSpec -> 10 or 15"), "{mismatches:?}");
        assert!(mismatches.contains("observed get() -> 20, KvSpec -> 15"), "{mismatches:?}");
    }

    const RENAMES: [(&str, &str); 18] = [
        ("KvDisk", "FooStore"),
        ("KvSpec", "BazRef"),
        ("KvAbi", "QuxPort"),
        ("KvFault", "Zapper"),
        ("FixedWal", "BarApp"),
        ("BuggyWalDepth2", "BarBug"),
        ("WarDoubleApply", "BarTwice"),
        ("NonAtomicTwoWrite", "BarTorn"),
        ("UnsyncedReadLeak", "BarLeak"),
        ("power_loss", "zap"),
        ("crash_faults", "zaps"),
        ("sync_all", "flush"),
        ("keep_mask", "bits"),
        ("disk", "d0"),
        ("durable", "kept"),
        ("pending", "queue"),
        ("put", "poke"),
        ("get", "peek"),
    ];

    /// Replaces identifiers outside of string literals, builtin paths and the module name.
    fn renamed(source: &str) -> String {
        let mut out = String::new();
        for (i, part) in source.split('"').enumerate() {
            if i > 0 {
                out.push('"');
            }
            if i % 2 == 1 {
                out.push_str(part);
                continue;
            }
            let mut rest = part;
            while let Some(c) = rest.chars().next() {
                let is_word = |c: char| c.is_alphanumeric() || c == '_';
                let end = rest
                    .find(|x| is_word(x) != is_word(c))
                    .unwrap_or(rest.len());
                let (word, tail) = rest.split_at(end);
                let builtin = ["Map::", "Bytes::", "List::"].iter().any(|p| out.ends_with(p));
                let new = RENAMES.iter().find(|(old, _)| *old == word && !builtin);
                out.push_str(new.map_or(word, |(_, new)| new));
                rest = tail;
            }
        }
        out
    }

    #[test]
    fn r6_verdicts_do_not_depend_on_names() {
        let plain = storage(|s| s, "");
        let other = storage(|s| renamed(&s), "");
        assert!(other.machines.iter().any(|m| m.name == "FooStore"));
        assert!(!other.machines.iter().any(|m| m.name == "KvDisk"));
        let config = CrashRefinementConfig::default();
        let a = check_all_crash_refinements(&plain, &config);
        let b = check_all_crash_refinements(&other, &config);
        assert_eq!(a.len(), 5);
        assert_eq!(a.len(), b.len());
        let new_name = |old: &str| {
            let renamed = RENAMES.iter().find(|(from, _)| *from == old);
            renamed.map_or(old, |(_, to)| to).to_owned()
        };
        for (a, b) in a.iter().zip(&b) {
            assert_eq!(new_name(&a.impl_machine), b.impl_machine);
            assert_eq!(b.spec_machine, "BazRef");
            let counts = |r: &CrashRefinementReport| {
                (
                    r.status,
                    r.coverage,
                    [
                        r.traces_checked,
                        r.images_checked,
                        r.images_pruned_duplicates,
                        r.depth1_images,
                        r.depth2_images,
                        r.images_undecided,
                    ],
                )
            };
            assert_eq!(counts(a), counts(b), "{}", a.refinement);
            assert_eq!(a.failures.len(), b.failures.len());
            for (x, y) in a.failures.iter().zip(&b.failures) {
                assert_eq!((x.depth, x.crash_step_index), (y.depth, y.crash_step_index));
                assert_eq!(new_name(&x.crash_rule_name), y.crash_rule_name);
                let expected = match x.diagnosis.clone() {
                    CrashDiagnosis::MissingBarrier {
                        sites,
                        verified_images,
                    } => CrashDiagnosis::MissingBarrier {
                        sites: sites
                            .into_iter()
                            .map(|s| BarrierSite {
                                machine: new_name(&s.machine),
                                before_rule: new_name(&s.before_rule),
                                after_rule: s.after_rule.map(|r| new_name(&r)),
                                barrier_tape: new_name(&s.barrier_tape),
                                barrier_rule: new_name(&s.barrier_rule),
                            })
                            .collect(),
                        verified_images,
                    },
                    same => same,
                };
                assert_eq!(expected, y.diagnosis);
            }
        }
    }

    const LAMP: &str = "
        abi Port { rule set(n: U8); rule get() -> U8; }
        machine Cell {
            tapes { v: U8, }
            rule set(n: U8) { v: _ => n, }
            rule read() -> U8 { v: a, } where { a }
            rule cut() { v: a => a, }
            rule pick(keep: Bool) { v: a => if keep { a } else { 0 }, }
        }
        machine Spec : Port {
            tapes { v: U8, }
            rule set(n: U8) { v: _ => n, }
            rule get() -> U8 { v: a, } where { a }
        }
        machine Lamp : Port {
            tapes { cell: Cell, ram: U8, }
            states { Load, Ready, }
            rule load: Load -> Ready { cell: c => c1, ram: _ => n, } where { let (c1, n) = c.read(); }
            rule set(n: U8): Ready -> Ready { cell: c => c.set(n), ram: _ => n, }
            rule get() -> U8: Ready -> Ready { ram: a, } where { a }
        }
        test lamp { Lamp::init({ cell: Cell::init({ v: 3 }), ram: 0 }) }
    ";

    fn lamp(edit: impl Fn(&str) -> String, clause: &str) -> CrashRefinementReport {
        let source = format!(
            "{}\nrefinement R : Lamp => Spec {{ observes = {{ set, get }}; {clause} }}",
            edit(LAMP)
        );
        let program = crate::lang::elaborate_spec(&source).unwrap_or_else(|e| panic!("{e}"));
        check_crash_refinement(&program, "R", &CrashRefinementConfig::default())
    }

    #[test]
    fn volatile_tapes_are_wiped_and_faults_default_to_the_parameter_type() {
        let same = |s: &str| s.to_owned();
        assert_passed(&lamp(same, "crash = { persist = cell.cut; };"));
        let unloaded = lamp(same, "crash = { persist = cell.cut; reboot = Ready; };");
        assert_eq!(unloaded.status, CrashStatus::Failed);
        assert!(unloaded.failures[0].observed_mismatch.starts_with("observed get() -> 0, Spec -> 3"));
        let dropped = lamp(same, "crash = { persist = cell.pick; };");
        assert_eq!(dropped.status, CrashStatus::Failed);
        assert_eq!(dropped.failures[0].faults, [("cell".to_owned(), Val::Bool(false))]);
        assert!(matches!(
            &dropped.failures[0].diagnosis,
            CrashDiagnosis::AtomicityOrRecovery { detail } if detail.contains("no `barrier`")
        ));
    }

    #[test]
    fn a_fault_fails_the_check_even_without_a_failing_schedule() {
        use super::super::state_sets::tests::{CONN, with_faulty_constant};
        for (rule, faulty) in [
            ("ram: _ => n, } where { let (c1, n) = c.read(); }", "ram: _ => touch(n), } where { let (c1, n) = c.read(); }"),
            ("{ ram: a, } where { a }", "{ ram: a, } where { touch(a) }"),
        ] {
            let source = format!(
                "const LIMIT: U8 = 7; fn touch(x: U8) -> U8 {{ let limit = LIMIT; x }}\n{CONN}{}\n\
                 refinement R : Lamp => Spec {{ observes = {{ set, get }}; crash = {{ persist = cell.cut; }}; }}",
                LAMP.replace(rule, faulty)
            );
            let program = crate::lang::elaborate_spec(&source).unwrap_or_else(|e| panic!("{e}"));
            let check = |p| check_crash_refinement(p, "R", &CrashRefinementConfig::default());
            assert_passed(&check(&program));
            let report = check(&with_faulty_constant(&program));
            assert_eq!(report.status, CrashStatus::Failed, "{report:#?}");
            assert!(report.soundness_fault.is_some(), "{report:#?}");
        }
    }

    #[test]
    fn recovery_that_does_not_finish_is_reported_as_such() {
        let clause = "crash = { persist = cell.cut; };";
        let load = "rule load: Load -> Ready { cell: c => c1, ram: _ => n, } where { let (c1, n) = c.read(); }";
        for (body, detail) in [
            ("rule load: Load -> if n == 3 { Ready } else { Load } { cell: c => c1, ram: _ => n, } where { let (c1, n) = c.read(); }", "StuckOrDivergentRecovery"),
            ("rule load: Load -> Ready { cell: c => c1, ram: _ => n, } where { let (c1, n) = c.read(); requires n == 3; }", "stuck"),
            ("rule load: Load -> Ready { cell: c => c1, ram: _ => 3 / (if n == 3 { 1 } else { 0 }), } where { let (c1, n) = c.read(); }", "refused"),
        ] {
            let report = lamp(|s| s.replace(load, body), clause);
            assert_eq!(report.status, CrashStatus::Failed, "{body}: {report:#?}");
            assert!(
                matches!(&report.failures[0].diagnosis, CrashDiagnosis::RecoveryFailed { detail: d } if d.contains(detail)),
                "{body}: {:?}",
                report.failures[0].diagnosis
            );
        }
    }

    const SYNCED_PUT: &str = "states { Ready, Sync, }
        rule put(v: U8): Ready -> Sync { disk: d => d1, } where { let (d1, _) = d.put(\"data\", encode(v)); }
        rule sync: Sync -> Ready { disk: d => d.sync_all(), }
        rule get() -> U8: Ready -> Ready { disk: d => d1, } where { let (d1, res) = d.get(\"data\"); decode(res) }";

    #[test]
    fn initial_tapes_are_durable() {
        let synced = machine("SyncedPut", SYNCED_PUT, "");
        let pending = "test unsynced {
            SyncedPut::init({ disk: KvDisk::init({
                durable: Map::empty(),
                pending: [new PendingWrite { id: 0, key: \"data\", op: Option::Some(encode(3)) }],
                next_id: 1,
            }) })
        }";
        let program = storage(|s| s, &format!("{synced}\n{pending}"));
        let report = check(&program, "SyncedPutRefinesKv", 2);
        assert_passed(&report);
        assert_eq!(report.skipped_reasons, Vec::<String>::new());
    }

    #[test]
    fn bounds_are_reported_as_sampled_coverage() {
        let program = storage(|s| s, "");
        let small = CrashRefinementConfig {
            max_total_images: 3,
            ..CrashRefinementConfig::default()
        };
        let report = check_crash_refinement(&program, "FixedWalRefinesKv", &small);
        assert_eq!(report.status, CrashStatus::Inconclusive);
        assert!(report.failures.is_empty());
        assert_eq!((report.coverage, report.images_checked), (CrashCoverageMode::Sampled, 3));
        let absent = check_crash_refinement(&program, "Absent", &small);
        assert_eq!(absent.status, CrashStatus::Inconclusive);
        assert_eq!(absent.skipped_reasons, ["refinement `Absent` is not declared"]);
    }

    /// `LAMP` whose cell remembers a crash, with `set` edited to misbehave when `bad`.
    fn scarred(bad: &str, set: &str) -> impl Fn(&str) -> String {
        let set = set.replace("BAD", bad);
        move |s: &str| {
            s.replace("tapes { v: U8, }\n            rule set(n: U8) { v: _ => n, }\n            rule read", "tapes { v: U8, hurt: Bool, }\n            rule set(n: U8) { v: _ => n, }\n            rule scar() -> Bool { hurt: h, } where { h }\n            rule read")
                .replace("rule cut() { v: a => a, }", "rule cut() { hurt: _ => true, }")
                .replace("Cell::init({ v: 3 })", "Cell::init({ v: 3, hurt: false })")
                .replace("rule set(n: U8): Ready -> Ready { cell: c => c.set(n), ram: _ => n, }", &set)
        }
    }

    const WRONG_SET: &str = "rule set(n: U8): Ready -> Ready { cell: c => c2, ram: _ => m, } where {
        let (c1, hurt) = c.scar();
        let m = if BAD { U8::wrapping_add(n, 1) } else { n };
        let c2 = c1.set(m);
    }";
    const REFUSED_SET: &str = "rule set(n: U8): Ready -> Ready { cell: c => c2, ram: _ => n, } where {
        let (c1, hurt) = c.scar();
        requires !(BAD);
        let c2 = c1.set(n);
    }";
    const CUT: &str = "crash = { persist = cell.cut; };";

    fn lamp_at(edit: impl Fn(&str) -> String, max_depth: usize) -> CrashRefinementReport {
        let source = format!(
            "{}\nrefinement R : Lamp => Spec {{ observes = {{ set, get }}; {CUT} }}",
            edit(LAMP)
        );
        let program = crate::lang::elaborate_spec(&source).unwrap_or_else(|e| panic!("{e}"));
        check(&program, "R", max_depth)
    }

    #[test]
    fn a_call_after_recovery_is_checked_at_every_depth() {
        assert_passed(&lamp_at(scarred("false", WRONG_SET), 2));
        for depth in [1, 2] {
            let corrupt = lamp_at(scarred("hurt", WRONG_SET), depth);
            assert_eq!(corrupt.status, CrashStatus::Failed, "{corrupt:#?}");
            let failure = &corrupt.failures[0];
            assert_eq!(failure.depth, 1);
            assert!(failure.observed_mismatch.starts_with("after recovery, after set("), "{failure:#?}");
            let last = failure.epochs[1].steps.last().expect("a step");
            assert_eq!(last.rule_name, "get");

            let refuse = lamp_at(scarred("hurt", REFUSED_SET), depth);
            assert_eq!(refuse.status, CrashStatus::Failed, "{refuse:#?}");
            let failure = &refuse.failures[0];
            assert!(failure.observed_mismatch.contains("`Lamp` rejects set("), "{failure:#?}");
            assert!(matches!(failure.epochs[1].end, TraceEnd::Refused(_)));
        }
    }

    #[test]
    fn a_difference_without_a_crash_never_passes() {
        for set in [WRONG_SET, REFUSED_SET] {
            let report = lamp_at(scarred("n < 255", set), 2);
            assert_ne!(report.status, CrashStatus::Passed);
            assert_ne!(report.coverage, CrashCoverageMode::Exhaustive);
            assert!(
                report.skipped_reasons.iter().any(|r| r.starts_with("undecided: without a crash, ")),
                "{report:#?}"
            );
        }
        let both = |s: &str| {
            s.replace("rule set(n: U8) { v: _ => n, }\n            rule get", "rule set(n: U8) { v: _ => n, } where { requires n < 200; }\n            rule get")
                .replace("ram: _ => n, }\n            rule get", "ram: _ => n, } where { requires n < 200; }\n            rule get")
        };
        assert_passed(&lamp_at(both, 2));
    }

    #[test]
    fn a_rule_with_two_mutations_is_not_exhaustive() {
        let get = "disk: d => d1, } where { let (d1, res) = d.get(\"data\"); decode(res)";
        let one_rule = "disk: d => d1.sync_all(), } where { let (d1, _) = d.put(\"data\", encode(v));";
        let program = storage(|s| s, &client("OneRule", one_rule, get, ""));
        let report = check(&program, "OneRuleRefinesKv", 2);
        assert_inconclusive(
            &report,
            "rule `OneRule::put` performs multiple mutations on persistent tape `disk` in one atomic step",
        );

        let split = storage(|s| s, &machine("Split", SYNCED_PUT, ""));
        assert_passed(&check(&split, "SplitRefinesKv", 2));
    }

    #[test]
    fn mutations_are_counted_per_branch_and_through_functions() {
        let rules = "
            rule put(v: U8) { disk: d => if v == 0 { d.sync_all() } else { d1 }, } where { let (d1, _) = d.put(\"a\", encode(v)); }
            rule get() -> U8 { disk: d => d2, } where { let (d1, _) = d.get(\"a\"); let (d2, r) = d1.get(\"b\"); decode(r) }
            rule deep(v: U8) { disk: d => d2, } where {
                let d2 = if v == 0 { d } else { if v == 1 { d.sync_all().sync_all() } else { d.sync_all() } };
            }
            rule fold(ks: List<Str>) { disk: d => List::fold(ks, d, |acc, k| acc.sync(SyncScope::Key(k))), }";
        let program = storage(|s| s, &machine("Counted", rules, ""));
        let imp = program.machines.iter().find(|m| m.name == "Counted").expect("machine");
        let mutations = Mutations::new(&program);
        let count = |name: &str| {
            let rule = imp.rules.iter().find(|r| r.name == name).expect("rule");
            mutations.tape_changes(imp, rule)[0].1
        };
        assert_eq!(["put", "get", "deep", "fold"].map(count), [1, 0, 2, 2]);
        assert!(!mutations.mutates("KvDisk", "get"));
        assert!(!mutations.mutates("KvDisk", "crash_faults"));
        for rule in ["put", "del", "sync", "sync_all", "power_loss"] {
            assert!(mutations.mutates("KvDisk", rule), "{rule}");
        }
    }

    #[test]
    fn a_conditional_write_is_a_mutation() {
        for write in [
            "if x == n { x } else { n }",
            "if x != n { n } else { x }",
            "match x == n { true => x, false => n }",
            "match x == n { false => n, true => x }",
            "List::fold([n], x, |acc, k| if acc == k { acc } else { k })",
            "List::fold([n], x, |acc, k| k)",
        ] {
            let source = format!(
                "abi Port {{ rule set(n: U8); rule get() -> U8; }}
                 machine Two {{
                     tapes {{ a: U8, b: U8, }}
                     rule wa(n: U8) {{ a: x => {write}, }}
                     rule wb(n: U8) {{ b: x => {write}, }}
                     rule same() {{ a: x => if x == 0 {{ x }} else {{ x }}, b: y => match y {{ 0 => y, _ => y }}, }}
                     rule read() -> U8 {{ a: x, b: y, }} where {{ if x == y {{ x }} else {{ 99 }} }}
                     rule cut() {{ a: x => x, }}
                 }}
                 machine Spec : Port {{
                     tapes {{ v: U8, }}
                     rule set(n: U8) {{ v: _ => n, }}
                     rule get() -> U8 {{ v: a, }} where {{ a }}
                 }}
                 machine Client : Port {{
                     tapes {{ d: Two, }}
                     rule set(n: U8) {{ d: d => d.wa(n).wb(n), }}
                     rule get() -> U8 {{ d: d => d1, }} where {{ let (d1, r) = d.read(); r }}
                 }}
                 refinement R : Client => Spec {{ observes = {{ set, get }}; crash = {{ persist = d.cut; }}; }}
                 test boot {{ Client::init({{ d: Two::init({{ a: 0, b: 0 }}) }}) }}"
            );
            let program = crate::lang::elaborate_spec(&source).unwrap_or_else(|e| panic!("{write}: {e}"));
            let mutations = Mutations::new(&program);
            assert!(mutations.mutates("Two", "wa") && mutations.mutates("Two", "wb"), "{write}");
            assert!(!mutations.mutates("Two", "same") && !mutations.mutates("Two", "read"));
            assert_inconclusive(
                &check(&program, "R", 2),
                "rule `Client::set` performs multiple mutations on persistent tape `d`",
            );
        }
    }

    #[test]
    fn joined_origins_keep_the_potential_write() {
        let tape = |tape, mutations| Origin::Tape {
            tape,
            mutations,
            lost: false,
        };
        let lost = |tape, mutations| Origin::Tape {
            tape,
            mutations,
            lost: true,
        };
        let pair = |a, b| Origin::pair(a, b);
        for (a, b, joined) in [
            (Origin::Bottom, tape(0, 0), tape(0, 0)),
            (Origin::Bottom, Origin::Other, Origin::Other),
            (tape(0, 0), tape(0, 2), tape(0, 2)),
            (tape(0, 0), Origin::Other, lost(0, 1)),
            (tape(0, 3), Origin::Other, lost(0, 3)),
            (
                pair(tape(0, 0), Origin::Other),
                Origin::Other,
                pair(lost(0, 1), Origin::Other),
            ),
            (
                pair(tape(0, 0), tape(1, 0)),
                pair(Origin::Other, tape(1, 0)),
                pair(lost(0, 1), tape(1, 0)),
            ),
            (tape(0, 0), pair(Origin::Other, Origin::Other), lost(0, 1)),
        ] {
            assert_eq!(a.clone().join(b.clone()), joined);
            assert_eq!(b.join(a), joined);
        }
        assert_eq!(tape(0, 0).join(tape(1, 0)), lost(0, 1));
    }

    #[test]
    fn mutations_of_a_nested_machine_add_up() {
        let nested = format!(
            "machine Kv {{
                 tapes {{ disk: KvDisk, hits: U8, }}
                 rule both(v: U8) {{ disk: d => d4, }} where {{
                     let (d1, _) = d.put(\"a\", encode(v));
                     let d2 = d1.sync_all();
                     let (d3, _) = d2.put(\"b\", encode(v));
                     let d4 = d3.sync_all();
                 }}
                 rule one(v: U8) {{ disk: d => d1, hits: h => U8::wrapping_add(h, 1), }} where {{ let (d1, _) = d.put(\"a\", encode(v)); }}
                 rule hit() {{ hits: h => U8::wrapping_add(h, 1), }}
                 rule read() -> U8 {{ disk: d => d2, }} where {{
                     let (d1, a) = d.get(\"a\");
                     let (d2, b) = d1.get(\"b\");
                     join_halves(decode(a), decode(b))
                 }}
                 rule sync_all() {{ disk: d => d.sync_all(), }}
                 rule crash_faults() -> List<KvFault> {{ disk: d => d1, }} where {{ let (d1, fs) = d.crash_faults(); fs }}
                 rule power_loss(fault: KvFault) {{ disk: d => match d.power_loss(fault) {{ Option::Some(after) => after, Option::None => d }}, }}
             }}
             machine Outer : KvAbi {{
                 tapes {{ kv: Kv, }}
                 rule put(v: U8) {{ kv: k => k.both(v), }}
                 rule get() -> U8 {{ kv: k => k1, }} where {{ let (k1, r) = k.read(); r }}
             }}
             refinement OuterRefinesKv : Outer => KvSpec {{ observes = {{ put, get }}; {} }}
             test outer_boot {{
                 Outer::init({{ kv: Kv::init({{ disk: KvDisk::init({{ durable: Map::empty(), pending: [], next_id: 0 }}), hits: 0 }}) }})
             }}",
            CLAUSE.replace("disk.", "kv.")
        );
        let import = |s: String| s.replace("import kv_disk::{KvDisk,", "import kv_disk::{KvDisk, KvFault,");
        let program = storage(import, &nested);
        let mutations = Mutations::new(&program);
        let counts = ["both", "one", "hit", "read", "sync_all"].map(|rule| mutations.changes("Kv", rule));
        assert_eq!(counts, [4, 1, 1, 0, 1]);
        assert_eq!(mutations.changes("Outer", "put"), 4);
        assert_eq!(mutations.changes("KvDisk", "sync_all"), 1);
        assert_inconclusive(
            &check(&program, "OuterRefinesKv", 2),
            "rule `Outer::put` performs multiple mutations on persistent tape `kv`",
        );
    }

    #[test]
    fn a_tested_initial_state_without_a_related_state_is_inconclusive() {
        let rules = SYNCED_PUT
            .replace("decode(res) }", "if m == 1 { 99 } else { decode(res) } }")
            .replace("rule get() -> U8: Ready -> Ready { ", "rule get() -> U8: Ready -> Ready { mode: m, ");
        let source = |broken: &str| {
            format!(
                "machine Moded : KvAbi {{ tapes {{ disk: KvDisk, mode: U8, }} {rules} }}
                 fn same(i: Trace<Moded>, s: Trace<KvSpec>) -> Bool {{ stored(i.last.tapes.disk.durable, \"data\") == s.last.tapes.val }}
                 refinement ModedRefinesKv : Moded => KvSpec {{ observes = {{ put, get }}; map = same; {CLAUSE} }}
                 test clean {{
                     Moded::init({{ disk: KvDisk::init({{ durable: Map::empty(), pending: [], next_id: 0 }}), mode: 0 }})
                 }}
                 {broken}"
            )
        };
        assert_passed(&check(&storage(|s| s, &source("")), "ModedRefinesKv", 1));
        let broken = source(
            "test broken {
                 Moded::init({ disk: KvDisk::init({ durable: Map::insert(Map::empty(), \"data\", encode(7)), pending: [], next_id: 0 }), mode: 1 })
             }",
        );
        let report = check(&storage(|s| s, &broken), "ModedRefinesKv", 1);
        assert_inconclusive(&report, "no related state of `KvSpec` found for 1 tested initial state(s)");
        assert!(report.images_checked > 0 && report.failures.is_empty());
    }

    #[test]
    fn every_required_barrier_is_reported() {
        let program = storage(
            |s| {
                let i = s.find("pub machine BuggyWalDepth2");
                i.map_or(s.clone(), |i| {
                    let (before, wal) = s.split_at(i);
                    let unsynced = "rule sync_wal: WalWritten -> WalSynced {
        disk: d => d.sync(SyncScope::Key(\"wal\")),
    }";
                    assert!(wal.contains(unsynced));
                    let idle = "rule sync_wal: WalWritten -> WalSynced { disk: d, }";
                    format!("{before}{}", wal.replacen(unsynced, idle, 1))
                })
            },
            "",
        );
        let report = check(&program, "BuggyWalDepth2RefinesKv", 2);
        assert_eq!(report.status, CrashStatus::Failed, "{report:#?}");
        for f in &report.failures {
            let sites = missing(f);
            assert_eq!(sites.len(), 2, "{sites:?}");
            assert!(["put", "sync_wal", "write_data"].contains(&sites[0].0), "{sites:?}");
            assert_eq!(sites[1], ("boot_apply", Some("boot_clear")));
        }
    }

    /// A map from keys to values whose `put` skips the barrier when `lazy`.
    fn keyed(lazy: &str) -> String {
        format!(
            "abi KeyedAbi {{ rule get(k: Str) -> U8; rule put(k: Str, v: U8); }}
             machine KeyedSpec : KeyedAbi {{
                 tapes {{ m: Map<Str, U8>, }}
                 rule get(k: Str) -> U8 {{ m: m, }} where {{ Map::get_or(m, k, 0) }}
                 rule put(k: Str, v: U8) {{ m: m => Map::insert(m, k, v), }}
             }}
             machine Keyed : KeyedAbi {{
                 tapes {{ disk: KvDisk, }}
                 states {{ Ready, Sync, }}
                 rule get(k: Str) -> U8: Ready -> Ready {{ disk: d => d1, }} where {{
                     let (d1, res) = d.get(k);
                     decode(res)
                 }}
                 rule put(k: Str, v: U8): Ready -> if {lazy} {{ Ready }} else {{ Sync }} {{ disk: d => d2, }} where {{
                     let (d1, old) = d.get(k);
                     let (d2, _) = d1.put(k, encode(v));
                 }}
                 rule sync: Sync -> Ready {{ disk: d => d.sync_all(), }}
             }}
             refinement KeyedRefines : Keyed => KeyedSpec {{ observes = {{ get, put }}; {CLAUSE} }}
             test keyed_boot {{
                 Keyed::init({{ disk: KvDisk::init({{ durable: Map::empty(), pending: [], next_id: 0 }}) }})
             }}"
        )
    }

    #[test]
    fn generated_calls_overwrite_keys_and_probes_read_them() {
        let good = storage(|s| s, &keyed("false"));
        assert_passed(&check(&good, "KeyedRefines", 1));
        let bad = storage(|s| s, &keyed("old is Option::Some(_)"));
        let report = check(&bad, "KeyedRefines", 1);
        assert_eq!(report.status, CrashStatus::Failed, "{report:#?}");
        let failure = &report.failures[0];
        assert_eq!(missing(failure), [("put", None)]);
        let puts: Vec<&Vec<Val>> = failure.epochs[0]
            .steps
            .iter()
            .filter(|s| s.rule_name == "put")
            .map(|s| &s.inputs)
            .collect();
        let [first, second] = puts[..] else {
            panic!("{puts:?}");
        };
        assert_eq!(first[0], second[0]);
        assert_ne!(first[1], second[1]);

        let config = CrashRefinementConfig::default();
        let types = TypeGen::new(&good);
        let refinement = good.refinements.iter().find(|r| r.name == "KeyedRefines");
        let refinement = refinement.expect("refinement");
        let engine = Engine::new(&good, refinement, &config, &types, &mut Tally::default());
        let engine = engine.unwrap_or_else(|e| panic!("{e}"));
        for (rule, args) in engine.rt.calls.iter().filter(|(rule, _)| rule == "put") {
            let read = ("get".to_owned(), vec![args[0].clone()]);
            assert!(engine.rt.probes.contains(&read), "{rule}({args:?})");
        }
        let pairs = engine.call_pairs();
        assert_eq!(pairs.len(), MAX_CALL_PAIRS);
        for rules in [["put", "put"], ["put", "get"], ["get", "put"], ["get", "get"]] {
            let same = |p: &&Vec<Call>| p.iter().map(|c| c.0.as_str()).eq(rules);
            assert_eq!(pairs.iter().filter(same).count(), 4, "{rules:?}");
        }
        assert!(pairs[0].iter().all(|(rule, _)| rule == "put"));
    }

    #[test]
    fn a_map_that_is_not_executable_is_inconclusive() {
        let relation = |s: &str| format!("{s}\nrelation same(i: Lamp, s: Spec);");
        let report = lamp(relation, &format!("map = same; {CUT}"));
        assert_inconclusive(&report, "refinement map `same` is not executable");
        assert!(report.images_checked > 0 && report.failures.is_empty());
    }

    #[test]
    fn a_crash_point_without_a_fault_is_inconclusive() {
        let list = |body: &'static str| {
            move |s: &str| s.replace("rule cut()", &format!("rule list() -> List<Bool> {{ v: _, }} where {{ {body} }}\n rule cut()"))
        };
        let clause = "crash = { persist = cell.pick; faults = cell.list; };";
        let empty = lamp(list("[]"), clause);
        assert_inconclusive(&empty, "cell.pick: no fault applies at crash point");
        assert!(empty.images_undecided > 0);
        assert_eq!(empty.images_checked, 0);

        let guard = |s: &str| {
            s.replace("if keep { a } else { 0 }, }", "if keep { a } else { 0 }, } where { requires a > 3; }")
        };
        let kept = lamp(|s| guard(&list("[true]")(s)), clause);
        assert_inconclusive(&kept, "cell.pick: no fault applies at crash point");
        assert!(kept.images_undecided > 0);
        let free = lamp(guard, "crash = { persist = cell.pick; };");
        assert!(free.images_undecided > 0, "{free:#?}");
        assert_ne!(free.status, CrashStatus::Passed);
    }

    #[test]
    fn an_incomplete_fault_list_is_sampled_coverage() {
        let list = |s: &str| s.replace("rule cut()", "rule list() -> List<Bool> { v: _, } where { [true] }\n rule cut()");
        let report = lamp(list, "crash = { persist = cell.pick; faults = cell.list; };");
        assert_eq!(report.status, CrashStatus::Passed, "{report:#?}");
        assert_eq!(report.coverage, CrashCoverageMode::Sampled);
        assert_eq!(report.skipped_reasons, ["cell.list leaves out faults that cell.pick accepts"]);
    }

    #[test]
    fn a_disk_with_more_writes_than_mask_bits_has_no_fault() {
        let write = |n: usize| format!("new PendingWrite {{ id: {n}, key: \"k\", op: Option::None }}");
        let disk = |n: usize| {
            let writes: Vec<String> = (0..n).map(write).collect();
            format!(
                "test boot {{ UnsyncedReadLeak::init({{ disk: KvDisk::init({{ durable: Map::empty(), pending: [{}], next_id: 0 }}) }}) }}",
                writes.join(", ")
            )
        };
        for (writes, applies) in [(64, true), (65, false)] {
            let program = storage(|s| s, &disk(writes));
            let eval = Evaluator::new(&program, NormativeLimits::DEFAULT);
            let imp = program.machines.iter().find(|m| m.name == "UnsyncedReadLeak").expect("machine");
            let persist = TapeRule::resolve(&program, imp, "disk", "power_loss").expect("rule");
            let harvest = Harvest {
                program: &program,
                eval: &eval,
            };
            let subject = Subject::new(imp);
            let runs = harvest.runs(&subject, 32);
            let is_full = |v: &&Val| matches!(v, Val::Struct(s) if matches!(s.fields.get("pending"), Some(Val::List(p)) if p.len() == writes));
            let tape = runs.iter().filter_map(|(tapes, _)| tapes.get("disk")).find(is_full).expect("disk");
            let fault = Val::structure("KvFault", BTreeMap::from([("keep_mask".to_owned(), Val::Int(IntWidth::U64, 0))]));
            let out = persist.apply(&eval, tape, vec![fault]);
            assert_eq!(out.is_ok(), applies);
            assert!(applies || out == Err(Halt::Disabled));
        }
    }

    /// Write-ahead log whose recovery leaves the data unsynced, which `get` reads after `flush`.
    fn lazy_recovery(name: &str, flush: &str) -> String {
        format!(
            "machine {name} : KvAbi {{
                 tapes {{ disk: KvDisk, wal: Option<Bytes>, }}
                 states {{ Scan, Apply, Clear, Ready, Log, Data, Sync, }}
                 rule scan: Scan -> if w is Option::None {{ Ready }} else {{ Apply }} {{ disk: d => d1, wal: _ => w, }} where {{ let (d1, w) = d.get(\"wal\"); }}
                 rule apply: Apply -> Clear {{ disk: d => d1, wal: w, }} where {{ let (d1, _) = d.put(\"data\", encode(decode(w))); }}
                 rule clear: Clear -> Ready {{ disk: d => d1, }} where {{ let (d1, _) = d.del(\"wal\"); }}
                 rule put(v: U8): Ready -> Log {{ disk: d => d1, wal: _ => Option::Some(encode(v)), }} where {{ let (d1, _) = d.put(\"wal\", encode(v)); }}
                 rule log: Log -> Data {{ disk: d => d.sync_all(), }}
                 rule data: Data -> Sync {{ disk: d => d1, wal: w, }} where {{ let (d1, _) = d.put(\"data\", encode(decode(w))); }}
                 rule sync: Sync -> Ready {{ disk: d => d.sync_all(), }}
                 rule get() -> U8: Ready -> Ready {{ disk: d => {flush}, }} where {{ let (d1, res) = d.get(\"data\"); decode(res) }}
             }}
             refinement {name}RefinesKv : {name} => KvSpec {{ observes = {{ put, get }}; {CLAUSE} }}
             test {name}_boot {{
                 {name}::init({{ disk: KvDisk::init({{ durable: Map::empty(), pending: [], next_id: 0 }}), wal: Option::None }})
             }}"
        )
    }

    #[test]
    fn only_a_client_call_shows_the_recovered_value() {
        let flushing = storage(|s| s, &lazy_recovery("ReadFlush", "d1.sync_all()"));
        assert_passed(&check(&flushing, "ReadFlushRefinesKv", 2));
        let leaking = storage(|s| s, &lazy_recovery("ReadLeak", "d1"));
        let report = check(&leaking, "ReadLeakRefinesKv", 2);
        assert_eq!(report.status, CrashStatus::Failed, "{report:#?}");
        for f in &report.failures {
            assert_eq!(f.depth, 2);
            assert_eq!(f.crash_rule_name, "get", "{f:#?}");
        }
    }

    #[test]
    fn a_second_crash_may_follow_the_first_step_after_a_crash() {
        let mirror = "
            abi Port { rule set(n: U8); rule get() -> U8; }
            enum Loss { Left, Right, Neither }
            machine Pair {
                tapes { a: Option<U8>, b: Option<U8>, }
                rule set(n: U8) { a: _ => Option::Some(n), b: _ => Option::Some(n), }
                rule read() -> U8 { a: x, b: y, } where { match x { Option::Some(n) => n, Option::None => match y { Option::Some(n) => n, Option::None => 0 } } }
                rule lose(l: Loss) {
                    a: x => if l is Loss::Left { Option::None } else { x },
                    b: y => if l is Loss::Right { Option::None } else { y },
                }
            }
            machine Spec : Port {
                tapes { v: U8, }
                rule set(n: U8) { v: _ => n, }
                rule get() -> U8 { v: a, } where { a }
            }
            machine Mirror : Port {
                tapes { pair: Pair, }
                rule set(n: U8) { pair: p => p.set(n), }
                rule get() -> U8 { pair: p => p1, } where { let (p1, n) = p.read(); n }
            }
            refinement R : Mirror => Spec { observes = { set, get }; crash = { persist = pair.lose; }; }
            test boot { Mirror::init({ pair: Pair::init({ a: Option::Some(3), b: Option::Some(3) }) }) }";
        let program = crate::lang::elaborate_spec(mirror).unwrap_or_else(|e| panic!("{e}"));
        assert_passed(&check(&program, "R", 1));
        let report = check(&program, "R", 2);
        assert_eq!(report.status, CrashStatus::Failed, "{report:#?}");
        let failure = &report.failures[0];
        assert_eq!((failure.depth, failure.crash_step_index), (2, 0));
        assert_eq!(failure.observed_mismatch, "observed get() -> 0, Spec -> 3");
    }

    #[test]
    fn samples_cover_every_item_of_every_medium() {
        assert_eq!(sample_rows(&[2, 2], 4), [[0, 0], [1, 0], [0, 1], [1, 1]]);
        assert_eq!(sample_rows(&[], 4), [Vec::<usize>::new()]);
        assert!(sample_rows(&[3, 0], 4).is_empty());
        for (lens, cap) in [(&[64, 64][..], 1024), (&[64, 64], 64), (&[16, 4, 256], 256), (&[2048; 8], 2048), (&[10], 4)] {
            let rows = sample_rows(lens, cap);
            assert_eq!(rows.len(), cap);
            assert_eq!(rows.iter().collect::<BTreeSet<_>>().len(), cap);
            for (c, len) in lens.iter().enumerate() {
                let items: BTreeSet<usize> = rows.iter().map(|r| r[c]).collect();
                assert_eq!(items.len(), cap.min(*len), "{lens:?} column {c}");
            }
        }
        let both = |bad: &str| {
            let source = format!(
                "abi Port {{ rule get() -> U8; }}
                 machine Cell {{ tapes {{ v: U8, }} rule read() -> U8 {{ v: a, }} where {{ a }} rule hit(n: U8) {{ v: _ => n, }} }}
                 machine Spec : Port {{ tapes {{ v: U8, }} rule get() -> U8 {{ v: a, }} where {{ a }} }}
                 machine Two : Port {{
                     tapes {{ left: Cell, right: Cell, }}
                     rule get() -> U8 {{ left: l => l1, right: r => r1, }} where {{
                         let (l1, a) = l.read();
                         let (r1, b) = r.read();
                         if {bad} {{ 1 }} else {{ 0 }}
                     }}
                 }}
                 refinement R : Two => Spec {{ observes = {{ get }}; crash = {{ persist = {{ left.hit, right.hit }}; }}; }}
                 test boot {{ Two::init({{ left: Cell::init({{ v: 0 }}), right: Cell::init({{ v: 0 }}) }}) }}"
            );
            let program = crate::lang::elaborate_spec(&source).unwrap_or_else(|e| panic!("{e}"));
            check(&program, "R", 1)
        };
        for bad in ["a == 77", "b == 77", "b == 201"] {
            let report = both(bad);
            assert_eq!(report.status, CrashStatus::Failed, "{bad}: {report:#?}");
            assert_eq!(report.coverage, CrashCoverageMode::Sampled);
        }
    }

    #[test]
    #[expect(clippy::too_many_lines, reason = "one scenario per unsupported handler shape")]
    fn lost_origin_wrappers_and_handled_nested_mutations_are_inconclusive() {
        let reserr = "abi Port { rule put(v: U8); rule get() -> U8; }
            machine Two {
                tapes { a: U8, b: U8, }
                rule wa(n: U8) { a: _ => n, }
                rule wb(n: U8) { b: _ => n, }
                rule read() -> U8 { a: x, b: y, } where { if x == y { x } else { 255 } }
                rule cut() { a: x => x, }
            }
            machine Spec : Port {
                tapes { v: U8, }
                rule put(n: U8) { v: _ => n, }
                rule get() -> U8 { v: a, } where { a }
            }
            machine Imp : Port {
                tapes { disk: Two, }
                rule put(v: U8) { disk: d => match r { Result::Ok(e) => e, Result::Err(e) => e }, } where {
                    let d1 = d.wa(v);
                    let d2 = d1.wb(v);
                    let r = if v == 0 { Result::Ok(d2) } else { Result::Err(d2) };
                }
                rule get() -> U8 { disk: d => d1, } where { let (d1, r) = d.read(); r }
            }
            refinement R : Imp => Spec { observes = { put, get }; crash = { persist = disk.cut; }; }
            test boot { Imp::init({ disk: Two::init({ a: 3, b: 3 }) }) }";
        let program = crate::lang::elaborate_spec(reserr).expect("reserr spec");
        let report = check(&program, "R", 1);
        assert_eq!(report.status, CrashStatus::Inconclusive, "{report:#?}");

        let effnest = "effect Clk { fn tick() -> U8; }
            machine Clock {
                tapes { n: U8, }
                rule tick() -> U8 { n: x => x, } where { x }
            }
            abi Port { rule put(v: U8); rule get() -> U8; }
            machine Leaf {
                tapes { a: U8, b: U8, }
                rule wa(n: U8) { a: _ => n, }
                rule wb(n: U8) { b: _ => n, }
                rule read() -> U8 { a: x, b: y, } where { if x == y { x } else { 255 } }
                rule cut() { a: x => x, }
            }
            machine St [Clk] {
                tapes { disk: Leaf, }
                rule both(v: U8) { disk: d => d.wa(v).wb(v), } where { let _ = Clk::tick(); }
                rule read() -> U8 { disk: d => d1, } where { let (d1, r) = d.read(); r }
                rule lose() { disk: d => d.cut(), }
            }
            machine Spec : Port {
                tapes { v: U8, }
                rule put(n: U8) { v: _ => n, }
                rule get() -> U8 { v: a, } where { a }
            }
            machine Outer : Port {
                tapes { kv: St, clk: Clock, }
                rule put(v: U8) { kv: k => k1, clk: c => c1, } where {
                    let (k1, c1) = handle k.both(v) with Clk => c;
                }
                rule get() -> U8 { kv: k => k1, clk: c => c1, } where {
                    let (k1, c1, r) = handle k.read() with Clk => c;
                    r
                }
            }
            refinement R : Outer => Spec { observes = { put, get }; crash = { persist = kv.lose; }; }
            test boot { Outer::init({ kv: St::init({ disk: Leaf::init({ a: 3, b: 3 }) }), clk: Clock::init({ n: 0 }) }) }";
        let program = crate::lang::elaborate_spec(effnest).expect("effnest spec");
        let report = check(&program, "R", 1);
        assert_eq!(report.status, CrashStatus::Inconclusive, "{report:#?}");

        // Conditional write of `Option::None` on an Option tape counts as a mutation.
        let opt_none = "abi Port { rule put(v: U8); rule get() -> U8; }
            machine Two {
                tapes { a: Option<U8>, b: Option<U8>, }
                rule wa(n: U8) { a: x => if n == 0 { Option::None } else { x }, }
                rule wb(n: U8) { b: x => if n == 0 { Option::None } else { x }, }
                rule read() -> U8 { a: x, b: y, } where {
                    match (x, y) {
                        (Option::Some(u), Option::Some(v)) => if u == v { u } else { 255 },
                        (Option::None, Option::None) => 0,
                        _ => 255,
                    }
                }
                rule cut() { a: x => x, }
            }
            machine Spec : Port {
                tapes { v: U8, }
                rule put(n: U8) { v: old => if n == 0 { 0 } else { old }, }
                rule get() -> U8 { v: a, } where { a }
            }
            machine Imp : Port {
                tapes { disk: Two, }
                rule put(v: U8) { disk: d => d.wa(v).wb(v), }
                rule get() -> U8 { disk: d => d1, } where { let (d1, r) = d.read(); r }
            }
            refinement R : Imp => Spec { observes = { put, get }; crash = { persist = disk.cut; }; }
            test boot { Imp::init({ disk: Two::init({ a: Option::Some(3), b: Option::Some(3) }) }) }";
        let program = crate::lang::elaborate_spec(opt_none).expect("opt_none spec");
        let report = check(&program, "R", 1);
        assert_eq!(report.status, CrashStatus::Inconclusive, "{report:#?}");

        // Single fallible write wrapped in Result::Ok/Err stays 1 mutation even with a recursive pure helper.
        let fallible_single = "#[decreases(n)] fn zero(n: U8) -> U8 { if n == 0 { 0 } else { zero(n - 1) } }
            abi Port { rule put(v: U8); rule get() -> U8; }
            machine One {
                tapes { a: U8, }
                rule wa(n: U8) { a: _ => n, }
                rule read() -> U8 { a: x, } where { x }
                rule cut() { a: x => x, }
            }
            machine Spec : Port {
                tapes { v: U8, }
                rule put(n: U8) { v: old => if n == 0 { old } else { n }, }
                rule get() -> U8 { v: a, } where { a }
            }
            machine Imp : Port {
                tapes { disk: One, }
                rule put(v: U8) { disk: d => match r { Result::Ok(e) => e, Result::Err(_) => d }, } where {
                    let z = zero(v);
                    let r = if v == 0 { Result::Err(1) } else { Result::Ok(d.wa(v + z)) };
                }
                rule get() -> U8 { disk: d => d1, } where { let (d1, r) = d.read(); r }
            }
            refinement R : Imp => Spec { observes = { put, get }; crash = { persist = disk.cut; }; }
            test boot { Imp::init({ disk: One::init({ a: 3 }) }) }";
        let program = crate::lang::elaborate_spec(fallible_single).expect("fallible_single spec");
        let report = check(&program, "R", 1);
        assert_passed(&report);

        // Exact budget N checks all N distinct images without false exhaustion.
        let exact_budget = check_crash_refinement(
            &program,
            "R",
            &CrashRefinementConfig {
                max_depth: 1,
                max_total_images: report.images_checked,
                ..Default::default()
            },
        );
        assert_passed(&exact_budget);
        assert_eq!(exact_budget.images_checked, report.images_checked);

        // Deep shared-helper DAG above a self-recursive leaf stays O(N) via lowlink memoization.
        let mut dag = String::from(
            "#[decreases(n)] fn h0(n: U8) -> U8 { if n == 0 { 0 } else { h0(n - 1) } }\n",
        );
        for i in 1..=28 {
            writeln!(
                dag,
                "fn h{i}(n: U8) -> U8 {{ if n == 0 {{ h{prev}(n) }} else {{ h{prev}(n) }} }}",
                prev = i - 1
            )
            .expect("write to a string");
        }
        dag.push_str(
            "abi Port { rule put(v: U8); rule get() -> U8; }
             machine One {
                 tapes { a: U8, }
                 rule wa(n: U8) { a: _ => n, }
                 rule read() -> U8 { a: x, } where { x }
                 rule cut() { a: x => x, }
             }
             machine Spec : Port {
                 tapes { v: U8, }
                 rule put(n: U8) { v: old => if n == 0 { old } else { n }, }
                 rule get() -> U8 { v: a, } where { a }
             }
             machine Imp : Port {
                 tapes { disk: One, }
                 rule put(v: U8) { disk: d => match r { Result::Ok(e) => e, Result::Err(_) => d }, } where {
                     let z = h28(v);
                     let r = if v == 0 { Result::Err(1) } else { Result::Ok(d.wa(v + z)) };
                 }
                 rule get() -> U8 { disk: d => d1, } where { let (d1, r) = d.read(); r }
             }
             refinement R : Imp => Spec { observes = { put, get }; crash = { persist = disk.cut; }; }
             test boot { Imp::init({ disk: One::init({ a: 3 }) }) }",
        );
        let program = crate::lang::elaborate_spec(&dag).expect("dag spec");
        assert_passed(&check(&program, "R", 1));
    }

    fn kv_fault_mask(option: &CrashFaultOption) -> Option<u64> {
        let (_, Val::Struct(s)) = option.faults.first()? else {
            return None;
        };
        match s.fields.get("keep_mask")? {
            Val::Int(_, n) => u64::try_from(*n).ok(),
            _ => None,
        }
    }

    fn spec_u8(tapes: &BTreeMap<String, Val>, key: &str) -> u8 {
        match tapes.get(key) {
            Some(Val::Int(_, n)) => u8::try_from(*n).expect("u8"),
            other => panic!("expected U8 for `{key}`, got {other:?}"),
        }
    }

    #[test]
    fn crash_session_reproduces_unsynced_read_leak_and_barrier_fix() {
        let program = storage(|s| s, "");
        let config = CrashRefinementConfig::default();
        let engine_report = check(&program, "UnsyncedReadLeakRefinesKv", 1);
        assert_eq!(engine_report.status, CrashStatus::Failed);
        let engine_mismatch = &engine_report.failures[0].observed_mismatch;

        let mut session =
            CrashSession::new(&program, "UnsyncedReadLeakRefinesKv", config).expect("session");
        assert_eq!(session.phase(), CrashPhase::Up);
        assert_eq!(session.incarnation(), 0);
        assert_eq!(session.step_count(), 0);
        assert!(!session.has_pending_call());
        assert_eq!(
            session.barriers(),
            vec![CrashBarrierSpec {
                index: 0,
                tape: "disk".to_owned(),
                rule: "sync_all".to_owned(),
            }]
        );
        assert_eq!(spec_u8(&session.allowed_spec_tapes()[0], "val"), 10);

        let invoked = session
            .invoke("put", vec![Val::Int(IntWidth::U8, 15)])
            .expect("put(15)");
        assert_eq!(invoked.step.rule_name, "put");
        assert!(!invoked.in_flight);
        assert!(!session.has_pending_call());
        assert_eq!(session.step_count(), 1);
        assert_eq!(spec_u8(&session.allowed_spec_tapes()[0], "val"), 15);
        assert_eq!(
            session.check_refinement(),
            CrashRefinementCheck::Agrees {
                matching_spec_states: 1
            }
        );

        // Branch A (unrepaired): crash with keep_mask=0 drops unsynced put(15).
        let mut buggy = session.fork();
        let faults = buggy.crash_faults();
        let drop_all = faults
            .iter()
            .find(|f| kv_fault_mask(f) == Some(0))
            .expect("keep_mask=0 fault")
            .index;
        buggy.power_loss(drop_all).expect("power_loss");
        assert_eq!(buggy.phase(), CrashPhase::Down);
        assert!(buggy.crash_faults().is_empty());

        let reboot_step = buggy.reboot().expect("reboot");
        assert_eq!(reboot_step.rule_name, INIT_RULE_NAME);
        assert_eq!(buggy.phase(), CrashPhase::Recovering);
        assert_eq!(buggy.incarnation(), 1);

        let outcome = buggy.settle_recovery().expect("settle_recovery");
        assert_eq!(buggy.phase(), CrashPhase::Up);
        assert_eq!(outcome.steps_taken, 0);
        assert_eq!(
            outcome.refinement,
            CrashRefinementCheck::Mismatch {
                detail: engine_mismatch.clone(),
                recovery_stuck: false,
            }
        );
        let hist = buggy.history();
        assert_eq!(hist.len(), 2);
        assert_eq!(hist[0].incarnation, 0);
        assert_eq!(hist[1].incarnation, 1);

        // Branch B (repaired): inserting disk.sync_all makes every crash fault pass.
        let mut fixed = session;
        let barrier_step = fixed.insert_barrier(0).expect("insert_barrier");
        assert_eq!(barrier_step.rule_name, "disk.sync_all");
        assert_eq!(fixed.step_count(), 2);
        for fault in fixed.crash_faults() {
            let mut branch = fixed.fork();
            branch.power_loss(fault.index).expect("power_loss");
            branch.reboot().expect("reboot");
            let outcome = branch.settle_recovery().expect("settle_recovery");
            assert_eq!(
                outcome.refinement,
                CrashRefinementCheck::Agrees {
                    matching_spec_states: 1
                }
            );
        }
    }

    fn assert_pending_bounds(s: &CrashSession<'_>, pre: u8, post: u8) {
        let bounds = s
            .pending_call_spec_bounds()
            .expect("pending_call active while in-flight");
        assert_eq!(
            bounds.pre_allowed.iter().map(|t| spec_u8(t, "val")).collect::<Vec<_>>(),
            [pre]
        );
        assert_eq!(
            bounds.post_after.iter().map(|t| spec_u8(t, "val")).collect::<Vec<_>>(),
            [post]
        );
        assert_eq!(
            bounds.in_flight.iter().map(|t| spec_u8(t, "val")).collect::<Vec<_>>(),
            [pre, post]
        );
    }

    #[test]
    fn crash_session_preserves_pending_call_across_barrier_and_step_auto() {
        let program = storage(|s| s, "");
        let config = CrashRefinementConfig::default();
        let mut session =
            CrashSession::new(&program, "BuggyWalDepth2RefinesKv", config).expect("session");
        assert_eq!(session.phase(), CrashPhase::Up);
        assert_eq!(session.step_count(), 1); // boot_scan settled on initial boot

        let put_out = session
            .invoke("put", vec![Val::Int(IntWidth::U8, 15)])
            .expect("put(15)");
        assert_eq!(put_out.step.rule_name, "put");
        assert!(put_out.in_flight);
        assert!(session.has_pending_call());
        assert_pending_bounds(&session, 10, 15);

        // Mid-call insert_barrier + step_auto preserve { pre_allowed, post_after, in_flight }.
        let mut with_barrier = session.fork();
        let b_step = with_barrier.insert_barrier(0).expect("mid-call barrier");
        assert_eq!(b_step.rule_name, "disk.sync_all");
        assert!(with_barrier.has_pending_call());
        assert_pending_bounds(&with_barrier, 10, 15);

        let s1 = with_barrier.step_auto().expect("sync_wal");
        assert!(matches!(
            s1,
            CrashAutoStep::Stepped { ref step, settled: false } if step.rule_name == "sync_wal"
        ));
        assert_pending_bounds(&with_barrier, 10, 15);

        let s2 = with_barrier.step_auto().expect("write_data");
        assert!(matches!(
            s2,
            CrashAutoStep::Stepped { ref step, settled: true } if step.rule_name == "write_data"
        ));
        assert!(!with_barrier.has_pending_call());
        assert_eq!(
            with_barrier.allowed_spec_tapes().iter().map(|t| spec_u8(t, "val")).collect::<Vec<_>>(),
            [15]
        );

        // Mid-call power loss uses `in_flight` ([10, 15]) so losing uncommitted WAL agrees.
        let drop_wal = session
            .crash_faults()
            .iter()
            .find(|f| kv_fault_mask(f) == Some(0))
            .expect("keep_mask=0")
            .index;
        session.power_loss(drop_wal).expect("mid-call power_loss");
        session.reboot().expect("reboot");
        let outcome = session.settle_recovery().expect("settle");
        assert_eq!(
            outcome.refinement,
            CrashRefinementCheck::Agrees {
                matching_spec_states: 1
            }
        );
    }

    #[test]
    fn crash_session_reproduces_buggy_wal_depth2_step_by_step() {
        let program = storage(|s| s, "");
        let config = CrashRefinementConfig::default();
        let engine_report = check(&program, "BuggyWalDepth2RefinesKv", 2);
        assert_eq!(engine_report.status, CrashStatus::Failed);
        let engine_mismatch = &engine_report.failures[0].observed_mismatch;

        let mut session =
            CrashSession::new(&program, "BuggyWalDepth2RefinesKv", config).expect("session");
        session
            .invoke("put", vec![Val::Int(IntWidth::U8, 15)])
            .expect("put(15)");
        let settled_steps = session.settle_call().expect("settle put(15)");
        assert_eq!(
            settled_steps.iter().map(|s| s.rule_name.as_str()).collect::<Vec<_>>(),
            ["sync_wal", "write_data"]
        );
        assert!(!session.has_pending_call());
        assert_eq!(session.step_auto().expect("quiescent"), CrashAutoStep::Quiescent);

        // Crash #1: drop pending write_data, keep synced WAL.
        let drop_data = session
            .crash_faults()
            .iter()
            .find(|f| kv_fault_mask(f) == Some(0))
            .expect("keep_mask=0")
            .index;
        session.power_loss(drop_data).expect("crash 1");
        assert_eq!(session.phase(), CrashPhase::Down);

        session.reboot().expect("reboot 1");
        assert_eq!(session.phase(), CrashPhase::Recovering);
        assert_eq!(session.incarnation(), 1);
        assert!(matches!(
            session.step_recovery().expect("boot_scan"),
            CrashRecoveryStep::Stepped(ref s) if s.rule_name == "boot_scan"
        ));
        assert!(matches!(
            session.step_recovery().expect("boot_apply"),
            CrashRecoveryStep::Stepped(ref s) if s.rule_name == "boot_apply"
        ));

        // Branch A (unrepaired): boot_clear without barrier -> Crash #2 drops data, keeps del("wal").
        let mut buggy = session.fork();
        assert!(matches!(
            buggy.step_recovery().expect("boot_clear"),
            CrashRecoveryStep::Stepped(ref s) if s.rule_name == "boot_clear"
        ));
        let settled = buggy.settle_recovery().expect("settle recovery 1");
        assert_eq!((buggy.phase(), settled.steps_taken), (CrashPhase::Up, 3));
        let keep_del_only = buggy
            .crash_faults()
            .iter()
            .find(|f| kv_fault_mask(f) == Some(0b10))
            .expect("keep_mask=2 fault")
            .index;
        buggy.power_loss(keep_del_only).expect("crash 2");
        buggy.reboot().expect("reboot 2");
        assert_eq!(buggy.incarnation(), 2);
        let final_outcome = buggy.settle_recovery().expect("settle recovery 2");
        assert_eq!(
            final_outcome.refinement,
            CrashRefinementCheck::Mismatch {
                detail: engine_mismatch.clone(),
                recovery_stuck: false,
            }
        );
        let hist = buggy.history();
        assert_eq!(hist.len(), 3);
        assert_eq!(
            hist[1].steps.iter().map(|s| s.rule_name.as_str()).collect::<Vec<_>>(),
            [INIT_RULE_NAME, "boot_scan", "boot_apply", "boot_clear"]
        );

        // Branch B (repaired): insert disk.sync_all between boot_apply and boot_clear.
        let bar = session
            .insert_barrier_by_name("disk", "sync_all")
            .expect("recovery barrier");
        assert_eq!(bar.rule_name, "disk.sync_all");
        assert_eq!(session.phase(), CrashPhase::Recovering);
        session.settle_recovery().expect("settle repaired");
        for fault in session.crash_faults() {
            let mut c2 = session.fork();
            c2.power_loss(fault.index).expect("crash 2");
            c2.reboot().expect("reboot 2");
            let out = c2.settle_recovery().expect("settle 2");
            assert_eq!(
                out.refinement,
                CrashRefinementCheck::Agrees {
                    matching_spec_states: 1
                }
            );
        }
    }

    #[test]
    fn crash_session_enforces_phase_guards_and_custom_initial_tapes() {
        let program = storage(|s| s, "");
        let config = CrashRefinementConfig::default();
        let mut session =
            CrashSession::new(&program, "BuggyWalDepth2RefinesKv", config).expect("session");

        // Cannot reboot or step_recovery while Up.
        assert!(matches!(
            session.reboot(),
            Err(CrashSessionError::InvalidPhase {
                current: CrashPhase::Up,
                ..
            })
        ));
        assert!(matches!(
            session.step_recovery(),
            Err(CrashSessionError::InvalidPhase {
                current: CrashPhase::Up,
                ..
            })
        ));

        // Cannot invoke a second call while put(15) is still in-flight.
        session
            .invoke("put", vec![Val::Int(IntWidth::U8, 15)])
            .expect("put");
        assert!(matches!(
            session.invoke("get", Vec::new()),
            Err(CrashSessionError::CallInFlight { ref rule }) if rule == "put"
        ));
        assert!(matches!(
            session.insert_barrier(99),
            Err(CrashSessionError::InvalidBarrier(_))
        ));
        assert!(matches!(
            session.power_loss(999),
            Err(CrashSessionError::InvalidFaultIndex { index: 999, .. })
        ));

        // Transition to Down -> verify Down phase guards.
        session.power_loss(0).expect("power_loss");
        assert!(matches!(
            session.invoke("get", Vec::new()),
            Err(CrashSessionError::InvalidPhase {
                current: CrashPhase::Down,
                ..
            })
        ));
        assert!(matches!(
            session.step_auto(),
            Err(CrashSessionError::InvalidPhase {
                current: CrashPhase::Down,
                ..
            })
        ));
        assert!(matches!(
            session.insert_barrier(0),
            Err(CrashSessionError::InvalidPhase {
                current: CrashPhase::Down,
                ..
            })
        ));
        assert!(matches!(
            session.power_loss(0),
            Err(CrashSessionError::InvalidPhase {
                current: CrashPhase::Down,
                ..
            })
        ));

        // Custom initial tapes via from_initial_tapes.
        let disk = Val::structure(
            "KvDisk__Inst",
            BTreeMap::from([
                ("durable".to_owned(), Val::Map(BTreeMap::new().into())),
                ("pending".to_owned(), Val::List(Vec::new().into())),
                ("next_id".to_owned(), Val::Int(IntWidth::U64, 0)),
            ]),
        );
        let impl_tapes = BTreeMap::from([("disk".to_owned(), disk)]);
        let spec_tapes = BTreeMap::from([("val".to_owned(), Val::Int(IntWidth::U8, 0))]);
        let mut custom = CrashSession::from_initial_tapes(
            &program,
            "UnsyncedReadLeakRefinesKv",
            impl_tapes,
            Some(spec_tapes),
            config,
        )
        .expect("custom session");
        assert_eq!(spec_u8(&custom.allowed_spec_tapes()[0], "val"), 0);
        custom
            .invoke("put", vec![Val::Int(IntWidth::U8, 42)])
            .expect("put(42)");
        assert_eq!(spec_u8(&custom.allowed_spec_tapes()[0], "val"), 42);
    }

    fn site(after: &str, before: Option<&str>, barrier: usize) -> Site {
        Site {
            after: after.to_owned(),
            before: before.map(str::to_owned),
            barrier,
        }
    }

    #[test]
    fn ddmin_guarantees_1_minimality_on_multi_barrier_candidates() {
        let candidates = vec![
            site("r0", Some("r1"), 0),
            site("r1", Some("r2"), 0),
            site("r2", Some("r3"), 0),
            site("r3", Some("r4"), 0),
            site("r4", Some("r5"), 0),
            site("r5", None, 0),
        ];
        let required: BTreeSet<Site> = [
            candidates[1].clone(),
            candidates[3].clone(),
            candidates[5].clone(),
        ]
        .into_iter()
        .collect();
        let mut memo = HashMap::new();
        let mut calls = 0_usize;
        let (minimal, verified) = ddmin_repair(candidates.clone(), 120, &mut memo, |subset| {
            calls += 1;
            if required.is_subset(subset) {
                Retest::Passed(subset.len() * 10)
            } else {
                Retest::Failed(Vec::new())
            }
        });
        assert_eq!(
            minimal,
            vec![
                candidates[1].clone(),
                candidates[3].clone(),
                candidates[5].clone()
            ]
        );
        assert_eq!(verified, 30);
        // Verify 1-minimality: removing any single site from `minimal` no longer passes.
        for i in 0..minimal.len() {
            let mut fewer = minimal.clone();
            fewer.remove(i);
            let fewer_set: BTreeSet<Site> = fewer.into_iter().collect();
            assert!(!required.is_subset(&fewer_set));
        }
        // Every unique subset evaluated at most once.
        assert_eq!(calls, memo.len());
    }

    #[test]
    fn ddmin_three_valued_undecided_maps_to_false() {
        let s0 = site("a", Some("b"), 0);
        let s1 = site("b", Some("c"), 0);
        let s2 = site("c", None, 0);
        let all = vec![s0.clone(), s1.clone(), s2.clone()];

        // Removing s2 gives Undecided (MUST map to false, NEVER accepted as a repair!);
        // removing s0 gives Passed; singletons give Undecided / Failed.
        let mut memo = HashMap::new();
        let (minimal, verified) = ddmin_repair(all, 50, &mut memo, |subset| {
            if subset.contains(&s1) && subset.contains(&s2) {
                Retest::Passed(25)
            } else if subset.contains(&s0) && subset.contains(&s1) {
                Retest::Undecided("budget exhausted".to_owned())
            } else if subset.len() == 1 && subset.contains(&s2) {
                Retest::Undecided("image cap reached".to_owned())
            } else {
                Retest::Failed(Vec::new())
            }
        });
        assert_eq!(minimal, vec![s1, s2]);
        assert_eq!(verified, 25);
        // Also verify that if ALL strict subsets are Undecided, the full set is retained.
        let mut memo2 = HashMap::new();
        let pair = vec![site("x", Some("y"), 0), site("y", None, 0)];
        let (kept, images) = ddmin_repair(pair.clone(), 99, &mut memo2, |subset| {
            if subset.len() == 2 {
                Retest::Passed(99)
            } else {
                Retest::Undecided("inconclusive".to_owned())
            }
        });
        assert_eq!(kept, pair);
        assert_eq!(images, 99);
    }

    #[test]
    fn thin_slice_fallback_and_memo_cache_reuse() {
        let s0 = site("irrelevant_read", Some("write_a"), 0);
        let s1 = site("write_a", Some("noop_gate"), 0);
        let s2 = site("noop_gate", Some("write_b"), 0);
        let s3 = site("write_b", None, 0);
        let full = vec![s0.clone(), s1.clone(), s2.clone(), s3.clone()];
        let thin = vec![s1.clone(), s3.clone()];

        // Case 1: thin slice yields Failed -> falls back to full set where {s1, s2} passes;
        // shared memo ensures no subset is evaluated twice across pruning + fallback + ddmin.
        let required: BTreeSet<Site> = [s1.clone(), s2.clone()].into_iter().collect();
        let mut memo = HashMap::new();
        let mut eval_counts: HashMap<BTreeSet<Site>, usize> = HashMap::new();
        let (_, minimal, verified) =
            minimize_repair_sites(full.clone(), thin.clone(), &mut memo, |subset| {
                *eval_counts.entry(subset.clone()).or_default() += 1;
                if required.is_subset(subset) {
                    Retest::Passed(17)
                } else {
                    Retest::Failed(Vec::new())
                }
            })
            .expect("fallback finds repair");
        assert_eq!(minimal, vec![s1.clone(), s2.clone()]);
        assert_eq!(verified, 17);
        assert!(
            eval_counts.values().all(|&c| c == 1),
            "duplicate subset evaluated: {eval_counts:?}"
        );
        assert!(memo.contains_key(&thin.iter().cloned().collect()));

        // Case 2: thin slice yields Undecided -> falls back to full set and finds minimal repair!
        let mut memo2 = HashMap::new();
        let mut eval_counts2: HashMap<BTreeSet<Site>, usize> = HashMap::new();
        let thin_set: BTreeSet<Site> = thin.iter().cloned().collect();
        let (_, minimal2, verified2) =
            minimize_repair_sites(full, thin, &mut memo2, |subset| {
                *eval_counts2.entry(subset.clone()).or_default() += 1;
                if *subset == thin_set {
                    Retest::Undecided("sampled out".to_owned())
                } else if subset.contains(&s2) {
                    Retest::Passed(33)
                } else {
                    Retest::Failed(Vec::new())
                }
            })
            .expect("fallback after undecided finds repair");
        assert_eq!(minimal2, vec![s2]);
        assert_eq!(verified2, 33);
        assert!(
            eval_counts2.values().all(|&c| c == 1),
            "duplicate subset evaluated: {eval_counts2:?}"
        );
    }

    #[test]
    fn dual_slice_blame_reports_mutations_deltas_and_spec_divergence() {
        let program = storage(|s| s, "");

        let leak = check(&program, "UnsyncedReadLeakRefinesKv", 1);
        let leak_blame = leak.failures[0]
            .dual_slice_blame
            .as_ref()
            .expect("dual-slice blame on UnsyncedReadLeak");
        assert_eq!(leak_blame.lost_on_crash.len(), 1);
        assert_eq!(leak_blame.lost_on_crash[0].tape, "disk");
        assert!(
            leak_blame
                .impl_mutations
                .iter()
                .any(|m| m.rule_name == "put" && m.tape == "disk" && m.before_crash)
        );
        assert_eq!(
            leak_blame
                .allowed_spec_states
                .iter()
                .map(|t| spec_u8(t, "val"))
                .collect::<Vec<_>>(),
            [15]
        );
        assert!(leak_blame.explanation.contains("`disk`"));
        assert!(leak_blame.explanation.contains("KvSpec"));
        assert!(leak_blame.explanation.contains(&leak.failures[0].observed_mismatch));

        let wal = check(&program, "BuggyWalDepth2RefinesKv", 2);
        let wal_blame = wal.failures[0]
            .dual_slice_blame
            .as_ref()
            .expect("dual-slice blame on BuggyWalDepth2");
        assert_eq!(wal_blame.lost_on_crash[0].tape, "disk");
        assert!(
            wal_blame
                .impl_mutations
                .iter()
                .any(|m| m.rule_name == "boot_apply" && m.tape == "disk" && m.before_crash)
        );
        assert!(
            wal_blame
                .impl_mutations
                .iter()
                .any(|m| m.rule_name == "boot_clear" && m.tape == "disk" && m.before_crash)
        );

        let torn = check(&program, "NonAtomicTwoWriteRefinesKv", 1);
        let torn_blame = torn.failures[0]
            .dual_slice_blame
            .as_ref()
            .expect("dual-slice blame on NonAtomicTwoWrite");
        assert!(
            torn_blame
                .impl_mutations
                .iter()
                .any(|m| m.tape == "disk" && m.before_crash)
        );
        assert!(!torn_blame.allowed_spec_states.is_empty());
        assert!(!torn_blame.to_string().is_empty());
    }
}
