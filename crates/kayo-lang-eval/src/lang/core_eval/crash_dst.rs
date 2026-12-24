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
    INIT_RULE_NAME, StepTraceEntry, TraceEnd, init_machine_state, invoke_input_rule, try_one_rule,
};
use super::stdlib::{coerce_type, val_eq};
use super::type_gen::TypeGen;
use super::{NormativeLimits, StepFlow, Val, World, function_world_with_limits, with_mode};
use crate::lang::canonical::canonicalize_val;
use crate::lang::core_ir::{
    CoreCrashClause, CoreMachine, CoreProgram, CoreRefinement, CoreTy, Expr, FnDecl, RuleDecl,
    TypeExpr, WhereClause, for_each_child,
};
use crate::lang::val::{Env, EvalFlow, StepVal};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt;
use std::rc::Rc;

/// Nesting depth of generated values.
const SAMPLE_DEPTH: usize = 3;
/// Calls of one observed rule in the generated schedules.
const MAX_CALLS_PER_RULE: usize = 6;
/// Calls of one observed rule that come from tests; generated arguments fill the rest.
const MAX_TESTED_CALLS_PER_RULE: usize = 4;
/// Schedules of two calls per initial state.
const MAX_CALL_PAIRS: usize = 16;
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
    /// Every listed fault was applied at every crash point of every checked schedule.
    ///
    /// A `faults` rule that lists only part of the possible faults is not detected.
    Exhaustive,
    /// A bound of [`CrashRefinementConfig`] or an infinite fault type left faults out.
    Sampled,
}

/// Verdict of a crash check.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CrashStatus {
    /// Recovery was correct for every checked image.
    Passed,
    /// Recovery was not correct for some image.
    Failed,
    /// No image was checked, or some evaluation ended without a verdict.
    Inconclusive,
}

/// Cause of a [`CrashRefinementFailure`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CrashDiagnosis {
    /// The schedule passes every crash image, at every depth, once the barrier is inserted.
    MissingBarrier {
        /// Implementation machine.
        machine: String,
        /// Rule after which the barrier is missing.
        before_rule: String,
        /// Automatic rule that must wait for the barrier; `None` when the barrier must precede the
        /// completion of the call or of the recovery.
        after_rule: Option<String>,
        /// Tape that the barrier flushes.
        barrier_tape: String,
        /// Rule of the tape's machine that flushes it.
        barrier_rule: String,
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
    /// The whole run, one entry per incarnation.
    pub epochs: Vec<CrashEpochTrace>,
}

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
    /// Failures of the first schedule that fails, at the smallest depth that fails.
    pub failures: Vec<CrashRefinementFailure>,
    /// What was not checked, and why.
    pub skipped_reasons: Vec<String>,
}

type Tapes = BTreeMap<String, Val>;
/// Rule name and arguments.
type Call = (String, Vec<Val>);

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
}

impl<'a> Evaluator<'a> {
    fn new(program: &'a CoreProgram, limits: NormativeLimits) -> Self {
        let functions = function_world_with_limits(program, &BTreeMap::new(), limits);
        Self {
            program,
            rules: with_mode(&functions, 1),
            queries: with_mode(&functions, 2),
            functions,
        }
    }

    fn refuel(&self) {
        self.functions.call_fuel.set(self.functions.limits.call_fuel);
        self.functions.cst_nodes.borrow_mut().clear();
        self.functions.last_node_id.set(None);
    }

    fn function(&self, f: &FnDecl, args: Vec<Val>) -> Result<Val, Halt> {
        self.refuel();
        value(eval_call_fn(f, args, &Env::new(), &self.functions))
    }

    fn closed(&self, e: &Expr) -> Option<Val> {
        self.refuel();
        value(eval_expr(e, &self.queries, &mut Env::new())).ok()
    }
}

fn value(flow: EvalFlow) -> Result<Val, Halt> {
    match flow {
        EvalFlow::Ok(v) => Ok(v),
        EvalFlow::Refused(code) => Err(Halt::Refused(code)),
        EvalFlow::Incomplete(reason) => Err(Halt::Undecided(reason)),
        EvalFlow::PropNone => Ok(Val::None),
        EvalFlow::PropErr(e) => Ok(Val::Err(Box::new(e))),
    }
}

/// One machine of the refinement.
struct Subject<'a> {
    machine: &'a CoreMachine,
    /// `machine` with the return value of every rule as its event.
    returning: CoreMachine,
}

impl<'a> Subject<'a> {
    fn new(machine: &'a CoreMachine) -> Self {
        let mut returning = machine.clone();
        for r in &mut returning.rules {
            let value = r.ret_expr.clone();
            r.where_clauses.extend(value.map(WhereClause::Emit));
        }
        Self { machine, returning }
    }

    fn input_rule(&self, name: &str) -> Option<&'a RuleDecl> {
        self.machine
            .rules
            .iter()
            .find(|r| r.name == name && !r.is_autonomous())
    }

    fn call(&self, eval: &Evaluator<'_>, from: &Config, (rule, args): &Call) -> Result<Fired, Halt> {
        let fire = |m: &CoreMachine| {
            eval.refuel();
            stepped(invoke_input_rule(
                m,
                rule,
                args.clone(),
                &from.tapes,
                &from.state,
                &eval.queries,
            ))
        };
        let mut fired = fire(self.machine)?;
        if self.input_rule(rule).is_some_and(|r| r.ret_expr.is_some())
            && let Val::Some(value) = fire(&self.returning)?.event
        {
            fired.returned = Some(*value);
        }
        Ok(fired)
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
            match stepped(flow) {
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
            tapes: self.coerced(tapes),
            state: init_machine_state(self.machine, &eval.program.machines),
        }
    }

    fn coerced(&self, tapes: Tapes) -> Tapes {
        tapes
            .into_iter()
            .map(|(name, v)| {
                let v = match self.machine.tapes.iter().find(|t| t.name == name) {
                    Some(t) => coerce_type(&t.ty, v),
                    None => v,
                };
                (name, v)
            })
            .collect()
    }
}

fn stepped(flow: StepFlow) -> Result<Fired, Halt> {
    match flow {
        StepFlow::Stepped(step) => Ok(Fired {
            config: Config {
                tapes: step.tapes,
                state: step.state,
            },
            event: step.event,
            returned: None,
        }),
        StepFlow::Stuck => Err(Halt::Disabled),
        StepFlow::Refused(code) if code == "input-rule-not-enabled" => Err(Halt::Disabled),
        StepFlow::Refused(code) => Err(Halt::Refused(code)),
        StepFlow::Incomplete(reason) => Err(Halt::Undecided(reason)),
    }
}

fn params(r: &RuleDecl) -> Vec<&TypeExpr> {
    r.input
        .iter()
        .chain(&r.extra_inputs)
        .map(|(_, ty)| ty)
        .collect()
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
        let machine = match ty {
            Some(TypeExpr::Named(n, _)) => n.strip_suffix("__Inst").unwrap_or(n),
            _ => return Err(format!("`{}` has no machine tape `{tape}`", imp.name)),
        };
        let name = format!("{machine}__call_{rule}");
        let helper = program.fns.iter().find(|f| f.name == name);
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

struct Medium<'a> {
    persist: TapeRule<'a>,
    faults: Option<TapeRule<'a>>,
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
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Site {
    after: String,
    before: Option<String>,
    barrier: usize,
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

    fn contains(&self, after: &str, before: Option<&str>, barrier: usize) -> bool {
        match self {
            Self::Everywhere => true,
            Self::At(sites) => sites
                .iter()
                .any(|s| s.after == after && s.before.as_deref() == before && s.barrier == barrier),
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
type Start = (Rc<Config>, Rc<SpecRun>, Vec<Vec<Call>>);

struct Image {
    faults: Vec<(String, Val)>,
    config: Config,
}

/// A failing image before its diagnosis.
struct Found {
    depth: usize,
    crash_step_index: usize,
    crash_rule_name: String,
    faults: Vec<(String, Val)>,
    mismatch: String,
    recovery_failed: bool,
    epochs: Vec<CrashEpochTrace>,
}

/// Reboot configuration, allowed specification runs and next calls of an image.
type ImageKey = (Config, Rc<Vec<SpecRun>>, Vec<Call>);

#[derive(Default)]
struct Tally {
    images: usize,
    pruned: usize,
    depth1: usize,
    deeper: usize,
    sampled: bool,
    exhausted: bool,
    /// Smallest depth at which an image was checked.
    seen: HashMap<ImageKey, usize>,
    /// Calls that the last schedule completed without a crash.
    completed_calls: usize,
    undecided: BTreeSet<String>,
    skipped: BTreeSet<String>,
}

impl Tally {
    /// Counts an image unless recovery from it was explored with at least as many crashes left.
    fn admit(&mut self, key: ImageKey, depth: usize) -> bool {
        match self.seen.get_mut(&key) {
            Some(known) if *known <= depth => {
                self.pruned += 1;
                return false;
            }
            Some(known) => {
                *known = depth;
                self.pruned += 1;
                return true;
            }
            None => {
                self.seen.insert(key, depth);
            }
        }
        self.images += 1;
        if depth == 1 {
            self.depth1 += 1;
        } else {
            self.deeper += 1;
        }
        true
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
#[derive(Clone)]
enum Retest {
    Passed(usize),
    Failed(Vec<Site>),
    Undecided(String),
}

struct Engine<'a> {
    refinement: &'a CoreRefinement,
    crash: &'a CoreCrashClause,
    config: &'a CrashRefinementConfig,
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
}

impl Engine<'_> {
    /// Runs automatic rules until none is enabled.
    fn settle(&self, epoch: &mut Epoch, repair: &Repair) -> Result<(), Halt> {
        let mut taken = 0;
        let mut flushed = epoch.steps.len() == 1;
        loop {
            let next = self.imp.automatic(&self.eval, &epoch.config)?;
            if !flushed {
                flushed = true;
                let after = epoch.steps.last().map_or("", |s| &s.rule_name).to_owned();
                let before = next.as_ref().map(|(name, _)| *name);
                let mut inserted = false;
                for (i, barrier) in self.barriers.iter().enumerate() {
                    if repair.contains(&after, before, i) {
                        self.flush(epoch, barrier)?;
                        inserted = true;
                    }
                }
                if inserted {
                    continue;
                }
            }
            let Some((rule, fired)) = next else {
                return Ok(());
            };
            if taken == self.config.max_boot_steps {
                return Err(Halt::Divergent(taken));
            }
            taken += 1;
            flushed = false;
            epoch.push(&self.imp, rule, Vec::new(), fired.config, fired.event);
        }
    }

    fn flush(&self, epoch: &mut Epoch, barrier: &TapeRule<'_>) -> Result<(), Halt> {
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
            if taken == self.config.max_boot_steps {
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
        let trace = epoch.trace();
        let mut agreeing = Vec::new();
        let mut reasons = Vec::new();
        for run in allowed {
            match self.disagreement(&shown, &trace, &epoch.config, run) {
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
        trace: &[Val],
        config: &Config,
        run: &SpecRun,
    ) -> Result<Option<Reason>, String> {
        for (i, (probe, have)) in self.probes.iter().zip(shown).enumerate() {
            let want = self
                .spec
                .call(&self.eval, &run.config, probe)
                .map(|f| f.returned);
            for side in [have, &want] {
                if let Err(Halt::Undecided(reason)) = side {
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
        let args = vec![
            self.imp.map_argument(trace, config, &map.params[0].ty),
            self.spec
                .map_argument(&run.trace, &run.config, &map.params[1].ty),
        ];
        match self.eval.function(map, args) {
            Ok(Val::Bool(true)) => Ok(None),
            Ok(_) => Ok(Some(Reason::Map(format!("map {} returned false", map.name)))),
            Err(Halt::Undecided(reason)) => Err(format!("map {}: {reason}", map.name)),
            Err(halt) => Ok(Some(Reason::Map(format!("map {} {halt}", map.name)))),
        }
    }

    /// Runs `call` on both sides and adds its crash points.
    ///
    /// An error leaves `epoch`, `allowed` and `points` unchanged.
    fn advance(
        &self,
        epoch: &mut Epoch,
        allowed: &mut Rc<Vec<SpecRun>>,
        points: &mut Vec<CrashPoint>,
        call: &Call,
        next_call: usize,
        repair: &Repair,
    ) -> Result<(), String> {
        let shown = show_call(call);
        let fired = self
            .imp
            .call(&self.eval, &epoch.config, call)
            .map_err(|h| format!("{shown} on `{}`: {h}", self.imp.machine.name))?;
        let after: Vec<SpecRun> = allowed
            .iter()
            .filter_map(|run| self.call_spec(run, call).ok())
            .filter(|(_, returned)| match (returned, &fired.returned) {
                (Some(a), Some(b)) => val_eq(a, b),
                _ => true,
            })
            .map(|(run, _)| run)
            .collect();
        let mut next = epoch.clone();
        next.push(&self.imp, &call.0, call.1.clone(), fired.config, fired.event);
        self.settle(&mut next, repair)
            .map_err(|h| format!("{shown} without a crash: {h}"))?;
        let after = match self.observe(&next, &after) {
            Observation::Agrees(after) => Rc::new(after),
            Observation::Differs { text, .. } => {
                return Err(format!("{shown} differs without a crash: {text}"));
            }
            Observation::Undecided(reason) => {
                return Err(format!("{shown} without a crash: undecided ({reason})"));
            }
        };
        let mut in_flight = Vec::clone(allowed);
        in_flight.extend(after.iter().filter(|r| !allowed.contains(r)).cloned());
        let in_flight = Rc::new(in_flight);
        let last = next.steps.len() - 1;
        points.extend((epoch.steps.len()..=last).map(|step| CrashPoint {
            step,
            allowed: Rc::clone(if step == last { &after } else { &in_flight }),
            next_call,
        }));
        *epoch = next;
        *allowed = after;
        Ok(())
    }

    fn uncrashed(&self, schedule: &Schedule, repair: &Repair, tally: &mut Tally) -> Option<Segment> {
        let mut epoch = Epoch::boot(&self.imp, Config::clone(&schedule.init));
        if let Err(halt) = self.settle(&mut epoch, repair) {
            tally.skipped.insert(format!("first boot: {halt}"));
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
        tally.completed_calls = 0;
        for (i, call) in schedule.calls.iter().enumerate() {
            if let Err(reason) =
                self.advance(&mut epoch, &mut allowed, &mut points, call, i + 1, repair)
            {
                tally.skipped.insert(reason);
                break;
            }
            tally.completed_calls = i + 1;
        }
        Some(Segment {
            earlier: Rc::new(Vec::new()),
            faults: Vec::new(),
            epoch,
            points,
        })
    }

    /// Post-crash states of a crash after `step`.
    fn images(&self, epoch: &Epoch, step: usize, init: &Config, tally: &mut Tally) -> Vec<Image> {
        let mut columns: Vec<Vec<(Val, Val)>> = Vec::new();
        for medium in &self.media {
            let tape_name = medium.persist.tape;
            let Some(tape) = epoch.tape(step, tape_name) else {
                return Vec::new();
            };
            let declared = medium.faults.as_ref().map(|rule| {
                (rule.rule, rule.apply(&self.eval, tape, Vec::new()))
            });
            let faults = match declared {
                None => {
                    tally.sampled |= medium.sampled;
                    medium.fixed.clone()
                }
                Some((_, Ok((_, Val::List(faults))))) => faults.to_vec(),
                Some((rule, other)) => {
                    let why = other.err().map_or("no list".to_owned(), |h| h.to_string());
                    tally.undecided.insert(format!("{tape_name}.{rule}: {why}"));
                    return Vec::new();
                }
            };
            let takes_fault = medium.persist.helper.params.len() > 1;
            let mut kept = Vec::new();
            for fault in faults {
                let args = if takes_fault { vec![fault.clone()] } else { Vec::new() };
                match medium.persist.apply(&self.eval, tape, args) {
                    Ok((after, _)) => kept.push((fault, after)),
                    Err(Halt::Disabled) if medium.faults.is_none() => {}
                    Err(halt) => {
                        let rule = medium.persist.rule;
                        let shown = canonicalize_val(&fault);
                        tally
                            .undecided
                            .insert(format!("{tape_name}.{rule}({shown}): {halt}"));
                    }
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
        let total = columns
            .iter()
            .try_fold(1_usize, |n, c| n.checked_mul(c.len()))
            .unwrap_or(usize::MAX);
        let cap = self.config.max_images_per_point;
        tally.sampled |= total > cap;
        spread(total, cap)
            .map(|mut row| {
                let mut faults = Vec::new();
                let mut tapes = init.tapes.clone();
                for (medium, column) in self.media.iter().zip(&columns) {
                    let (fault, after) = &column[row % column.len()];
                    row /= column.len();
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

    /// Calls to take after a recovery that agrees with `run`: the next call of the schedule, else
    /// one call of each observed rule that changes the specification.
    fn follow_ups(&self, schedule: &Schedule, next_call: usize, run: &SpecRun) -> Vec<Call> {
        if let Some(call) = schedule.calls.get(next_call) {
            return vec![call.clone()];
        }
        let mut out: Vec<Call> = Vec::new();
        for call in &self.calls {
            if !out.iter().any(|(rule, _)| *rule == call.0)
                && self
                    .call_spec(run, call)
                    .is_ok_and(|(next, _)| next.config != run.config)
            {
                out.push(call.clone());
            }
        }
        out
    }

    fn media_changed(&self, epoch: &Epoch, step: usize) -> bool {
        self.media
            .iter()
            .any(|m| epoch.tape(step, m.persist.tape) != epoch.tape(0, m.persist.tape))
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
                    let images = self.images(&segment.epoch, point.step, &schedule.init, tally);
                    for image in images {
                        if tally.images >= self.config.max_total_images {
                            tally.exhausted = true;
                            return found;
                        }
                        let next = schedule
                            .calls
                            .iter()
                            .skip(point.next_call)
                            .take(self.config.max_depth - depth)
                            .cloned()
                            .collect();
                        let key = (image.config.clone(), Rc::clone(&point.allowed), next);
                        if !tally.admit(key, depth) {
                            continue;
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

    /// Boots from `image` and returns the epochs to crash next.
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
        let mut epoch = Epoch::boot(&self.imp, image.config);
        let settled = self.settle(&mut epoch, repair);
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
                epochs,
            }))
        };
        match settled {
            Ok(()) => {}
            Err(Halt::Undecided(reason)) => {
                tally.undecided.insert(format!("recovery: {reason}"));
                return Ok(Vec::new());
            }
            Err(halt) => {
                let end = TraceEnd::from(&halt);
                return fail(epoch, end, format!("recovery {halt}"), true);
            }
        }
        let survivors = match self.observe(&epoch, &point.allowed) {
            Observation::Agrees(runs) => Rc::new(runs),
            Observation::Undecided(reason) => {
                tally.undecided.insert(reason);
                return Ok(Vec::new());
            }
            Observation::Differs { text, probe } => {
                if self.is_stuck(&epoch.config, &point.allowed) {
                    let state = canonicalize_val(&epoch.config.state);
                    let text = format!("recovery is stuck in {state}: no observed rule is enabled; {text}");
                    return fail(epoch, TraceEnd::Ok, text, true);
                }
                let mut end = TraceEnd::Ok;
                if let Some(call) = probe.map(|i| &self.probes[i]) {
                    match self.imp.call(&self.eval, &epoch.config, call) {
                        Ok(f) => epoch.push(&self.imp, &call.0, call.1.clone(), f.config, f.event),
                        Err(halt) => end = TraceEnd::from(&halt),
                    }
                }
                return fail(epoch, end, text, false);
            }
        };
        if depth == self.config.max_depth {
            return Ok(Vec::new());
        }
        let earlier = Rc::new(earlier());
        let last = epoch.steps.len() - 1;
        let points = (1..last)
            .filter(|&step| self.media_changed(&epoch, step))
            .map(|step| (step, &point.allowed))
            .chain([(last, &survivors)])
            .map(|(step, allowed)| CrashPoint {
                step,
                allowed: Rc::clone(allowed),
                next_call: point.next_call,
            })
            .collect();
        let mut out = vec![Segment {
            earlier: Rc::clone(&earlier),
            faults: image.faults.clone(),
            epoch: epoch.clone(),
            points,
        }];
        if self.config.check_multi_epoch {
            for call in self.follow_ups(schedule, point.next_call, &survivors[0]) {
                let mut epoch = epoch.clone();
                let mut allowed = Rc::clone(&survivors);
                let mut points = Vec::new();
                let next = point.next_call + 1;
                match self.advance(&mut epoch, &mut allowed, &mut points, &call, next, repair) {
                    Ok(()) => out.push(Segment {
                        earlier: Rc::clone(&earlier),
                        faults: image.faults.clone(),
                        epoch,
                        points,
                    }),
                    Err(reason) => {
                        tally.skipped.insert(format!("after recovery: {reason}"));
                    }
                }
            }
        }
        Ok(out)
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

    /// Explores `schedule` again with `repair`, with the same bounds.
    fn retest(&self, schedule: &Schedule, repair: &Repair, completed_calls: usize) -> Retest {
        let mut tally = Tally::default();
        let found = self.explore(schedule, repair, &mut tally);
        if let Some(failure) = found.first() {
            return Retest::Failed(self.sites(&failure.epochs));
        }
        if let Some(reason) = tally.undecided.first() {
            return Retest::Undecided(reason.clone());
        }
        if tally.completed_calls < completed_calls {
            return Retest::Undecided("the barrier stops the schedule early".to_owned());
        }
        if tally.sampled || tally.exhausted || tally.images == 0 {
            return Retest::Undecided("the image bounds left faults out".to_owned());
        }
        Retest::Passed(tally.images)
    }

    /// Places for a barrier in the epochs that ended in a crash, the last step first.
    fn sites(&self, epochs: &[CrashEpochTrace]) -> Vec<Site> {
        let mut out: Vec<Site> = Vec::new();
        let crashed = epochs.len().saturating_sub(1);
        for epoch in epochs[..crashed].iter().rev() {
            let rules: Vec<&RuleDecl> = epoch
                .steps
                .iter()
                .filter_map(|s| self.imp.machine.rules.iter().find(|r| r.name == s.rule_name))
                .collect();
            for (i, rule) in rules.iter().enumerate().rev() {
                let before = rules.get(i + 1).filter(|r| r.is_autonomous());
                for barrier in 0..self.barriers.len() {
                    let site = Site {
                        after: rule.name.clone(),
                        before: before.map(|r| r.name.clone()),
                        barrier,
                    };
                    if !out.contains(&site) {
                        out.push(site);
                    }
                }
            }
        }
        out
    }

    fn diagnose(
        &self,
        schedule: &Schedule,
        found: &Found,
        completed_calls: usize,
        retests: &mut BTreeMap<Repair, Retest>,
    ) -> CrashDiagnosis {
        if found.recovery_failed {
            return CrashDiagnosis::RecoveryFailed {
                detail: found.mismatch.clone(),
            };
        }
        let unrepaired = |detail: String| CrashDiagnosis::AtomicityOrRecovery { detail };
        if self.barriers.is_empty() {
            return unrepaired("the `crash` clause declares no `barrier`".to_owned());
        }
        let mut retest = |repair: Repair| {
            retests
                .entry(repair)
                .or_insert_with_key(|repair| self.retest(schedule, repair, completed_calls))
                .clone()
        };
        match retest(Repair::Everywhere) {
            Retest::Passed(_) => {}
            Retest::Failed(_) => {
                return unrepaired(
                    "the schedule still fails with every barrier after every step".to_owned(),
                );
            }
            Retest::Undecided(reason) => {
                return unrepaired(format!("the repair with every barrier has no verdict: {reason}"));
            }
        }
        let candidates = self.sites(&found.epochs);
        let missing = |site: &Site, verified_images: usize| {
            let barrier = &self.barriers[site.barrier];
            CrashDiagnosis::MissingBarrier {
                machine: self.imp.machine.name.clone(),
                before_rule: site.after.clone(),
                after_rule: site.before.clone(),
                barrier_tape: barrier.tape.to_owned(),
                barrier_rule: barrier.rule.to_owned(),
                verified_images,
            }
        };
        for site in &candidates {
            if let Retest::Passed(images) = retest(Repair::At(BTreeSet::from([site.clone()]))) {
                return missing(site, images);
            }
        }
        let mut sites: BTreeSet<Site> = candidates.iter().cloned().collect();
        for _ in 0..MAX_REPAIR_ROUNDS {
            match retest(Repair::At(sites.clone())) {
                Retest::Passed(mut images) => {
                    for site in sites.clone() {
                        let mut fewer = sites.clone();
                        fewer.remove(&site);
                        if let Retest::Passed(n) = retest(Repair::At(fewer.clone())) {
                            sites = fewer;
                            images = n;
                        }
                    }
                    let nearest = candidates.iter().find(|s| sites.contains(s));
                    if let Some(site) = nearest.or_else(|| sites.first()) {
                        return missing(site, images);
                    }
                    break;
                }
                Retest::Failed(more) => {
                    let known = sites.len();
                    sites.extend(more);
                    if sites.len() == known {
                        break;
                    }
                }
                Retest::Undecided(_) => break,
            }
        }
        unrepaired(
            "a barrier after every step repairs the schedule, but no set of places was found"
                .to_owned(),
        )
    }
}

/// Up to `cap` of the indices `0..total`, evenly spaced from `0`.
fn spread(total: usize, cap: usize) -> impl Iterator<Item = usize> {
    let count = total.min(cap);
    (0..count).map(move |i| {
        if total <= cap {
            i
        } else {
            let at = (i as u128 * total as u128) / count as u128;
            usize::try_from(at).unwrap_or(usize::MAX)
        }
    })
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
        let ty = CoreTy::Trace(machine.name.clone());
        let mut out = Vec::new();
        self.walk(&mut |e| {
            let found = e.ty() == &ty && is_closed(e);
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
        let ty = CoreTy::Trace(subject.machine.name.clone());
        let mut out = Vec::new();
        self.walk(&mut |e| {
            if let Expr::MethodCall {
                base, method, args, ..
            } = e
                && base.ty() == &ty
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

fn push_new<T: PartialEq>(out: &mut Vec<T>, item: T) {
    if !out.contains(&item) {
        out.push(item);
    }
}

fn machine_of<'a>(program: &'a CoreProgram, ty: &TypeExpr) -> Option<&'a CoreMachine> {
    match ty {
        TypeExpr::Named(n, args) if args.is_empty() => program.machines.iter().find(|m| m.name == *n),
        _ => None,
    }
}

fn type_label(ty: &TypeExpr) -> String {
    match ty {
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
        skipped: &mut BTreeSet<String>,
    ) -> Result<Self, String> {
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
                    Some(all) if all.len() <= config.max_images_per_point => (all, false),
                    _ => (types.samples(&p.ty, SAMPLE_DEPTH, config.max_images_per_point), true),
                },
            };
            media.push(Medium {
                persist,
                faults,
                fixed,
                sampled,
            });
        }
        let barriers = crash
            .barrier
            .iter()
            .map(|b| TapeRule::resolve(program, imp, &b.tape, &b.rule))
            .collect::<Result<_, _>>()?;
        let mut engine = Self {
            refinement,
            crash,
            config,
            eval: Evaluator::new(program, config.limits),
            imp: Subject::new(imp),
            spec: Subject::new(spec),
            map,
            media,
            barriers,
            calls: Vec::new(),
            probes: Vec::new(),
        };
        engine.observed_calls(types, skipped);
        if engine.calls.is_empty() {
            return Err("no observed rule can be called on both machines".to_owned());
        }
        if engine.map.is_none() && engine.probes.is_empty() {
            return Err("without an executable `map` or an observed return value, no state can be compared".to_owned());
        }
        Ok(engine)
    }

    fn observed_calls(&mut self, types: &TypeGen<'_>, skipped: &mut BTreeSet<String>) {
        let harvest = Harvest {
            program: self.eval.program,
            eval: &self.eval,
        };
        let mut tested = harvest.calls(&self.imp);
        tested.extend(harvest.calls(&self.spec));
        let mut all: Vec<Call> = Vec::new();
        let mut probes = Vec::new();
        for name in &self.refinement.observes {
            let (Some(i), Some(s)) = (self.imp.input_rule(name), self.spec.input_rule(name)) else {
                skipped.insert(format!("`{name}` is not an input rule of both machines"));
                continue;
            };
            let tys = params(s);
            if params(i) != tys {
                skipped.insert(format!("`{name}` takes different inputs on the two machines"));
                continue;
            }
            let mut rule_calls: Vec<Vec<Val>> = Vec::new();
            for (_, args) in tested.iter().filter(|(rule, _)| rule == name) {
                push_new(&mut rule_calls, args.clone());
            }
            rule_calls.truncate(MAX_TESTED_CALLS_PER_RULE);
            let columns: Vec<Vec<Val>> = tys
                .iter()
                .map(|ty| types.samples(ty, SAMPLE_DEPTH, MAX_CALLS_PER_RULE))
                .collect();
            for args in rows(&columns, MAX_CALLS_PER_RULE) {
                push_new(&mut rule_calls, args);
            }
            rule_calls.truncate(MAX_CALLS_PER_RULE);
            if rule_calls.is_empty() {
                skipped.insert(format!("`{name}` has an input type without generated values"));
            }
            let rule_calls = rule_calls.into_iter().map(|args| (name.clone(), args));
            if i.ret_expr.is_some() && s.ret_expr.is_some() {
                probes.extend(rule_calls.clone());
            }
            all.extend(rule_calls);
        }
        self.calls = all;
        self.probes = probes;
    }

    /// Specification runs that may correspond to the quiescent implementation `epoch`.
    fn spec_candidates(&self, tested: &[SpecRun], types: &TypeGen<'_>, epoch: &Epoch) -> Vec<SpecRun> {
        let mut out = tested.to_vec();
        for run in tested {
            for call in &self.calls {
                if let Ok((next, _)) = self.call_spec(run, call) {
                    push_new(&mut out, next);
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
                let mut column = Vec::new();
                for (_, v) in shown.iter().filter(|(ty, _)| **ty == t.ty) {
                    push_new(&mut column, v.clone());
                }
                for v in types.samples(&t.ty, SAMPLE_DEPTH, SPEC_TAPE_SAMPLES) {
                    push_new(&mut column, v);
                }
                column
            })
            .collect();
        for row in rows(&columns, MAX_SPEC_CANDIDATES) {
            let names = machine.tapes.iter().map(|t| t.name.clone());
            if let Ok(run) = self.spec_run(names.zip(row).collect()) {
                push_new(&mut out, run);
            }
        }
        out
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

    /// Schedules from the initial states of the tests, or from a generated state without tests:
    /// single calls, then the calls of each test, then pairs of calls.
    fn schedules(&self, types: &TypeGen<'_>, skipped: &mut BTreeSet<String>) -> Vec<Schedule> {
        let harvest = Harvest {
            program: self.eval.program,
            eval: &self.eval,
        };
        let max_steps = self.config.max_boot_steps;
        let mut runs = harvest.runs(&self.imp, max_steps);
        if runs.is_empty() {
            let generated: Option<Tapes> = self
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
        let mut tested: Vec<SpecRun> = Vec::new();
        for (tapes, _) in harvest.runs(&self.spec, max_steps) {
            if let Ok(run) = self.spec_run(tapes) {
                push_new(&mut tested, run);
            }
        }
        let mut inits: Vec<Start> = Vec::new();
        let mut unrelated = BTreeSet::new();
        for (tapes, script) in runs {
            let init = self.flushed(self.imp.initial(&self.eval, tapes));
            if let Some((_, _, scripts)) = inits.iter_mut().find(|(known, ..)| **known == init) {
                push_new(scripts, script);
                continue;
            }
            let mut epoch = Epoch::boot(&self.imp, init.clone());
            if let Err(halt) = self.settle(&mut epoch, &Repair::none()) {
                skipped.insert(format!("first boot: {halt}"));
                continue;
            }
            let spec = self
                .spec_candidates(&tested, types, &epoch)
                .into_iter()
                .find(|run| {
                    let run = std::slice::from_ref(run);
                    matches!(self.observe(&epoch, run), Observation::Agrees(_))
                });
            match spec {
                Some(spec) => inits.push((Rc::new(init), Rc::new(spec), vec![script])),
                None => {
                    unrelated.insert(canonicalize_val(&self.imp.step(&init, Val::None)));
                }
            }
        }
        if !unrelated.is_empty() {
            skipped.insert(format!(
                "{} initial state(s) without a related state of `{}`",
                unrelated.len(),
                self.spec.machine.name
            ));
        }
        let pairs: Vec<Vec<Call>> = self
            .calls
            .iter()
            .flat_map(|a| self.calls.iter().map(move |b| vec![a.clone(), b.clone()]))
            .filter(|pair| pair[0] != pair[1])
            .take(MAX_CALL_PAIRS)
            .collect();
        let singles: Vec<Vec<Call>> = self.calls.iter().map(|c| vec![c.clone()]).collect();
        let mut out: Vec<Schedule> = Vec::new();
        for phase in 0..3 {
            for (init, spec, scripts) in &inits {
                let phase_calls = match phase {
                    0 => &singles,
                    1 => scripts,
                    _ => &pairs,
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
            let found = self.explore(schedule, &Repair::none(), tally);
            report.traces_checked += 1;
            if !found.is_empty() {
                let mut retests = BTreeMap::new();
                report.failures = found
                    .into_iter()
                    .map(|f| CrashRefinementFailure {
                        diagnosis: self.diagnose(schedule, &f, tally.completed_calls, &mut retests),
                        refinement: self.refinement.name.clone(),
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

/// Checks that refinement `refinement_name` of `program` holds across crashes.
///
/// Runs start from the initial states in the tests of `program`, and take the calls of the tests
/// and generated calls of the rules in `observes`.
/// The result is [`CrashStatus::Inconclusive`] when the refinement is unknown, has no `crash`
/// clause, or has no run to check.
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
        coverage: CrashCoverageMode::Exhaustive,
        traces_checked: 0,
        images_checked: 0,
        images_pruned_duplicates: 0,
        depth1_images: 0,
        depth2_images: 0,
        failures: Vec::new(),
        skipped_reasons: Vec::new(),
    };
    let Some(refinement) = refinement else {
        report.skipped_reasons.push(format!("refinement `{refinement_name}` is not declared"));
        return report;
    };
    let types = TypeGen::new(program);
    let mut tally = Tally::default();
    match Engine::new(program, refinement, config, &types, &mut tally.skipped) {
        Ok(engine) => {
            let schedules = engine.schedules(&types, &mut tally.skipped);
            engine.run(&schedules, &mut tally, &mut report);
        }
        Err(reason) => {
            tally.skipped.insert(reason);
        }
    }
    report.images_checked = tally.images;
    report.images_pruned_duplicates = tally.pruned;
    report.depth1_images = tally.depth1;
    report.depth2_images = tally.deeper;
    if tally.sampled || tally.exhausted {
        report.coverage = CrashCoverageMode::Sampled;
    }
    report.status = if !report.failures.is_empty() {
        CrashStatus::Failed
    } else if tally.images == 0 || !tally.undecided.is_empty() {
        CrashStatus::Inconclusive
    } else {
        CrashStatus::Passed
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

    /// `wal_examples.kayo` with its `crash` clauses enabled, and `more` appended.
    fn storage(edit: impl Fn(String) -> String, more: &str) -> CoreProgram {
        let entry = spec_dir().join("wal_examples.kayo");
        let examples = read("wal_examples.kayo").replace("// crash =", "crash =");
        assert_eq!(examples.matches(CLAUSE).count(), 5);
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

    fn missing(f: &CrashRefinementFailure) -> (&str, Option<&str>) {
        match &f.diagnosis {
            CrashDiagnosis::MissingBarrier {
                before_rule,
                after_rule,
                barrier_tape,
                barrier_rule,
                verified_images,
                ..
            } => {
                assert_eq!((barrier_tape.as_str(), barrier_rule.as_str()), ("disk", "sync_all"));
                assert!(*verified_images > 0);
                (before_rule, after_rule.as_deref())
            }
            other => panic!("{other:?}"),
        }
    }

    fn client(name: &str, put: &str, get: &str, test: &str) -> String {
        format!(
            "machine {name} : KvAbi {{
                 tapes {{ disk: KvDisk, }}
                 rule put(v: U8) {{ {put} }}
                 rule get() -> U8 {{ {get} }}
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
        assert_eq!(report.coverage, CrashCoverageMode::Exhaustive);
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
        let overwrite = client(
            "LazyOverwrite",
            "disk: d => if old is Option::None { d2.sync_all() } else { d2 }, } where {
                 let (d1, old) = d.get(\"data\");
                 let (d2, _) = d1.put(\"data\", encode(v));",
            "disk: d => d1, } where {
                 let (d1, res) = d.get(\"data\");
                 decode(res)",
            ".put(1).put(2)",
        );
        let program = storage(|s| s, &overwrite);
        let report = check(&program, "LazyOverwriteRefinesKv", 1);
        assert_eq!(report.status, CrashStatus::Failed, "{report:#?}");
        let failure = &report.failures[0];
        assert_eq!(failure.observed_mismatch, "observed get() -> 1, KvSpec -> 2");
        assert_eq!(missing(failure), ("put", None));

        let report = check(&program, "UnsyncedReadLeakRefinesKv", 1);
        assert_eq!(report.status, CrashStatus::Failed, "{report:#?}");
        let failure = &report.failures[0];
        assert_eq!(failure.observed_mismatch, "observed get() -> 10, KvSpec -> 15");
        assert_eq!(missing(failure), ("put", None));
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
            assert_eq!(missing(f), ("boot_apply", Some("boot_clear")));
        }
        let rules: Vec<&str> = report.failures[0].epochs[1]
            .steps
            .iter()
            .map(|s| s.rule_name.as_str())
            .collect();
        assert_eq!(rules, [INIT_RULE_NAME, "boot_scan", "boot_apply", "boot_clear"]);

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
        let failure = &report.failures[0];
        assert_eq!(failure.depth, 2);
        assert_eq!(failure.observed_mismatch, "observed get() -> 20, KvSpec -> 15");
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
                        machine,
                        before_rule,
                        after_rule,
                        barrier_tape,
                        barrier_rule,
                        verified_images,
                    } => CrashDiagnosis::MissingBarrier {
                        machine: new_name(&machine),
                        before_rule: new_name(&before_rule),
                        after_rule: after_rule.map(|r| new_name(&r)),
                        barrier_tape: new_name(&barrier_tape),
                        barrier_rule: new_name(&barrier_rule),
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

    #[test]
    fn initial_tapes_are_durable() {
        let get = "disk: d => d1, } where { let (d1, res) = d.get(\"data\"); decode(res)";
        let put = "disk: d => d1.sync_all(), } where { let (d1, _) = d.put(\"data\", encode(v));";
        let pending = "test unsynced {
            SyncedPut::init({ disk: KvDisk::init({
                durable: Map::empty(),
                pending: [new PendingWrite { id: 0, key: \"data\", op: Option::Some(encode(3)) }],
                next_id: 1,
            }) })
        }";
        let program = storage(|s| s, &format!("{}\n{pending}", client("SyncedPut", put, get, "")));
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
        assert_eq!((report.coverage, report.images_checked), (CrashCoverageMode::Sampled, 3));
        assert_eq!(spread(10, 4).collect::<Vec<_>>(), [0, 2, 5, 7]);
        assert_eq!(spread(3, 4).collect::<Vec<_>>(), [0, 1, 2]);
        let absent = check_crash_refinement(&program, "Absent", &small);
        assert_eq!(absent.status, CrashStatus::Inconclusive);
        assert_eq!(absent.skipped_reasons, ["refinement `Absent` is not declared"]);
    }
}
