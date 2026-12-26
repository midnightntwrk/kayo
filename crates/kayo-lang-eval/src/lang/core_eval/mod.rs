#![forbid(unsafe_code)]
//! Reference Core-IR evaluator (`core_eval`) for differential oracle verification against the
//! self-hosted `kayo-lang` specification (`semantics/kayo-lang/spec/kayo.toml`).

pub mod checkpoint;
pub mod crash_dst;
mod expr;
mod grammar;
mod grammar_codec;
mod grammar_ddg;
#[cfg(test)]
mod limits_tests;
mod machine;
mod pattern;
mod state_sets;
mod stdlib;
mod type_gen;
mod wasm_hooks;

pub use checkpoint::{FiredStep, MachineSession, SavedSession, SessionStep};
pub use crash_dst::{
    BarrierSite, BlamedMutation, CrashAutoStep, CrashBarrierSpec, CrashCoverageMode,
    CrashDiagnosis, CrashEpochTrace, CrashFaultOption, CrashInvokeOutcome, CrashPhase,
    CrashRecoveryOutcome, CrashRecoveryStep, CrashRefinementCheck, CrashRefinementConfig,
    CrashRefinementFailure, CrashRefinementReport, CrashSession, CrashSessionError, CrashStatus,
    CrashTapeDelta, DualSliceBlame, PendingCallSpecBounds, check_all_crash_refinements,
    check_crash_refinement,
};
pub use grammar_codec::{GrammarCodecReport, grammar_codec_laws};
pub use machine::{
    INIT_RULE_NAME, MachineTraceRecorder, StepTraceEntry, TraceAction, TraceEnd,
};
pub use state_sets::check_runtime_state_set;
pub use type_gen::{GuardDict, TypeGen};

#[doc(hidden)]
pub use wasm_hooks::{component_val_to_val, eval_wasm_hook_runtime, val_to_component_val};

use crate::lang::core_ir::{CoreGrammar, CoreMachine, CoreProgram, IntWidth};
use crate::lang::core_ir::{Expr, FnDecl, HookBind, LawDecl, QueryDecl};
use crate::lang::grammar_lr::LrTable;
pub use crate::lang::val::{
    EvalOutcome, HookRuntime, Val, cmp_val_decl_order, mask_width, ordered_entries,
    ordered_set_elements,
};
use crate::lang::boundary::{self, Boundary};
use crate::lang::core_ir::TestDecl;
use crate::lang::coverage::{CoverageSchema, InstanceNames, RichCaseCoverage, RichCoverageCollector};
use crate::lang::ide_contract::CancelToken;
use crate::lang::val::{Env, EvalFlow};
use expr::{eval_call_fn, eval_expr, finish_fn_call};
pub use kayo_budget::{Budget, HostBudgetLimits, NormativeLimits};
use kayo_hooks::WasmHookRuntime;
use std::cell::{Cell, OnceCell, RefCell};
use std::collections::BTreeMap;
use std::ops::Deref;
use std::rc::Rc;
use std::sync::{Arc, OnceLock};

#[doc(hidden)]
#[must_use]
pub fn matches_byte(pat: &crate::lang::core_ir::Pat, byte: u8) -> bool {
    pattern::match_pat(pat, &Val::Int(IntWidth::U8, byte.into()), &Env::new()).is_some()
}

pub(super) struct StepResult {
    pub(super) tapes: BTreeMap<String, Val>,
    pub(super) state: Val,
    pub(super) event: Val,
    pub(super) fired_rule_id: Option<u32>,
    /// Name of the rule that fired, recorded unconditionally.
    pub fired_rule_name: Option<String>,
    /// Value of the rule's return expression.
    pub(super) returned: Option<Val>,
}

pub(super) enum StepFlow {
    Stepped(Box<StepResult>),
    Stuck,
    Refused(String),
    Incomplete(String),
    SoundnessFault(String),
}

#[derive(Clone)]
pub(super) struct HookEntry {
    hook: String,
    op: String,
    args: Vec<Val>,
    result: Val,
}

/// Immutable chain of `with` hook bindings, innermost scope first.
#[derive(Default)]
pub(super) struct HookScope {
    entries: Vec<HookEntry>,
    parent: Option<Rc<HookScope>>,
}

impl HookScope {
    fn root(entries: Vec<HookEntry>) -> Rc<Self> {
        Rc::new(Self {
            entries,
            parent: None,
        })
    }

    /// `entries` shadowing every binding of `parent`.
    fn nested(entries: Vec<HookEntry>, parent: &Rc<Self>) -> Rc<Self> {
        if entries.is_empty() {
            return Rc::clone(parent);
        }
        Rc::new(Self {
            entries,
            parent: Some(Rc::clone(parent)),
        })
    }

    /// Every binding in lookup order (innermost scope first).
    pub(super) fn bindings(&self) -> impl Iterator<Item = &HookEntry> {
        std::iter::successors(Some(self), |s| s.parent.as_deref()).flat_map(|s| s.entries.iter())
    }
}

/// Declaration name borrowed from a program, found by `&str` and `&String` keys alike.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct DeclName<'p>(&'p String);

impl std::borrow::Borrow<str> for DeclName<'_> {
    fn borrow(&self) -> &str {
        self.0
    }
}

impl std::borrow::Borrow<String> for DeclName<'_> {
    fn borrow(&self) -> &String {
        self.0
    }
}

type DeclIndex<'p, T> = BTreeMap<DeclName<'p>, T>;

fn decl_index<'p, D>(decls: &'p [D], name: impl Fn(&'p D) -> &'p String) -> DeclIndex<'p, &'p D> {
    decls.iter().map(|d| (DeclName(name(d)), d)).collect()
}

/// Declaration indexes of one [`CoreProgram`], shared by every evaluation of it.
///
/// Holds no state of a run: call fuel, evaluated constants, hit counts and coverage belong to the
/// [`World`] of each evaluation, so sharing one index never changes an outcome.
///
/// The indexed program is the closed form of its source. A source without a closed form keeps the
/// refusal of [`CoreProgram::executable`], which is the outcome of every evaluation of it.
pub struct PreparedProgram<'p> {
    pub(super) program: &'p CoreProgram,
    refusal: Option<EvalOutcome>,
    pub(super) const_index: DeclIndex<'p, usize>,
    pub(super) fns: DeclIndex<'p, &'p FnDecl>,
    pub(super) grammars: DeclIndex<'p, &'p CoreGrammar>,
    pub(super) machines: DeclIndex<'p, &'p CoreMachine>,
    pub(super) queries: DeclIndex<'p, &'p QueryDecl>,
    pub(super) laws: DeclIndex<'p, &'p LawDecl>,
    /// Local slot count per function, measured once at its first call, used to presize call frames.
    frame_lens: DeclIndex<'p, OnceLock<u32>>,
    restricted_decls: state_sets::RestrictedDecls<'p>,
}

impl<'p> PreparedProgram<'p> {
    /// Indexes the declarations of the closed form of `program`.
    #[must_use]
    pub fn new(program: &'p CoreProgram) -> Self {
        match closed_program(program) {
            Ok(closed) => Self::index(closed),
            Err(refused) => Self {
                refusal: Some(refused),
                ..Self::index(program)
            },
        }
    }

    /// Indexes the declarations of `program`, which is closed.
    fn index(program: &'p CoreProgram) -> Self {
        Self {
            program,
            refusal: None,
            const_index: program
                .consts
                .iter()
                .enumerate()
                .map(|(i, c)| (DeclName(&c.name), i))
                .collect(),
            fns: decl_index(&program.fns, |f| &f.name),
            grammars: decl_index(&program.grammars, |g| &g.name),
            machines: decl_index(&program.machines, |m| &m.name),
            queries: decl_index(&program.queries, |q| &q.name),
            laws: decl_index(&program.laws, |l| &l.name),
            frame_lens: program
                .fns
                .iter()
                .map(|f| (DeclName(&f.name), OnceLock::new()))
                .collect(),
            restricted_decls: state_sets::RestrictedDecls::of(program),
        }
    }

    /// Refusal of a program without a closed form.
    fn check_closed(&self) -> Result<(), EvalOutcome> {
        self.refusal.clone().map_or(Ok(()), Err)
    }

    /// The machine instance `name`, or the only instance of the generic machine `name`.
    fn machine_instance(&self, name: &str) -> Option<&'p CoreMachine> {
        let mut instances = self.program.machines.iter().filter(|m| m.source_name() == name);
        match (instances.next(), instances.next()) {
            (Some(only), None) => Some(only),
            _ => self.machines.get(name).copied(),
        }
    }

    /// The indexed program.
    #[must_use]
    pub const fn program(&self) -> &'p CoreProgram {
        self.program
    }

    fn world(&self, limits: NormativeLimits) -> World<'_> {
        world_of(ProgramRef::Borrowed(self), &BTreeMap::new(), limits)
    }

    /// Evaluates `body` in a fresh world as the body of a `test` without hook bindings.
    #[must_use]
    pub fn eval_test_body(&self, body: &Expr, limits: NormativeLimits) -> EvalOutcome {
        match self.check_closed() {
            Ok(()) => eval_test_body_in_world(&[], body, &mut self.world(limits)),
            Err(refused) => refused,
        }
    }

    /// Evaluates `body` in a fresh world under an explicit host [`Budget`].
    #[must_use]
    pub fn eval_test_body_with_budget(
        &self,
        body: &Expr,
        limits: NormativeLimits,
        budget: Arc<Budget>,
    ) -> EvalOutcome {
        match self.check_closed() {
            Ok(()) => {
                let mut world = self.world(limits);
                world.set_budget(budget);
                eval_test_body_in_world(&[], body, &mut world)
            }
            Err(refused) => refused,
        }
    }

    /// Evaluates the function `fn_name` on `args` in a fresh world without hook runtimes.
    #[must_use]
    pub fn eval_fn(&self, fn_name: &str, args: Vec<Val>, limits: NormativeLimits) -> EvalOutcome {
        match self.check_closed() {
            Ok(()) => eval_fn_in_world(&self.world(limits), fn_name, args),
            Err(refused) => refused,
        }
    }

    /// Evaluates the function `fn_name` on `args` under an explicit host [`Budget`].
    #[must_use]
    pub fn eval_fn_with_budget(
        &self,
        fn_name: &str,
        args: Vec<Val>,
        limits: NormativeLimits,
        budget: Arc<Budget>,
    ) -> EvalOutcome {
        match self.check_closed() {
            Ok(()) => {
                let mut world = self.world(limits);
                world.set_budget(budget);
                eval_fn_in_world(&world, fn_name, args)
            }
            Err(refused) => refused,
        }
    }

    /// Evaluates the query `query_name` on `args` in a fresh world without hook runtimes; also
    /// returns the call fuel used.
    #[must_use]
    pub fn eval_query(
        &self,
        query_name: &str,
        args: Vec<Val>,
        limits: NormativeLimits,
    ) -> (EvalOutcome, u64) {
        if let Err(refused) = self.check_closed() {
            return (refused, 0);
        }
        let mut world = self.world(limits);
        let outcome = eval_query_in_world(&mut world, query_name, args);
        (outcome, limits.call_fuel - world.call_fuel.get())
    }
}

/// The index of a [`World`]: borrowed from the caller, or built for a single evaluation.
#[derive(Clone)]
pub(super) enum ProgramRef<'a> {
    Borrowed(&'a PreparedProgram<'a>),
    Owned(Rc<PreparedProgram<'a>>),
}

/// Runtime state of one evaluation; its declarations are the fields of [`PreparedProgram`].
///
/// A clone shares every counter and memo table.
#[derive(Clone)]
pub(super) struct World<'a> {
    prepared: ProgramRef<'a>,
    pub(super) const_slots: Rc<[OnceCell<Val>]>,
    pub(super) const_active: Rc<RefCell<Vec<bool>>>,
    pub(super) hooks: Rc<HookScope>,
    pub(super) wasm_hooks: Rc<BTreeMap<String, Arc<WasmHookRuntime>>>,
    /// `0` = World-1 fn, `1` = World-1 rule, `2` = World-2 query/test
    pub(super) mode: u8,
    /// Dynamic rule/step execution hit counts (`"Machine::rule"` -> count).
    pub(super) rule_hits: Rc<RefCell<BTreeMap<String, usize>>>,
    /// Dynamic function call hit counts (`"fn_name"` -> count).
    pub(super) fn_hits: Rc<RefCell<BTreeMap<String, usize>>>,
    /// Dynamic grammar production reduction hit counts (`"grammar::G::Nt -> ..."` -> count).
    pub(super) grammar_hits: Rc<RefCell<BTreeMap<String, usize>>>,
    /// Lazily compiled `LALR(1)` parse tables keyed by grammar name.
    pub(super) lr_tables: Rc<RefCell<BTreeMap<String, Arc<LrTable>>>>,
    /// Node-ID indexed CST provenance tree populated by `G_parse_cst`.
    pub(super) cst_nodes: Rc<RefCell<BTreeMap<u64, crate::lang::cst::CstSpanNode>>>,
    /// Monotonic allocator for CST node IDs within this evaluation world.
    pub(super) next_cst_id: Rc<Cell<u64>>,
    /// Side-channel CST node ID of the most recently evaluated variable/field/parse result.
    pub(super) last_node_id: Rc<Cell<Option<u64>>>,
    /// Stack of active call argument CST origins for `Result::Err` stack-origin capture.
    pub(super) origin_stack: Rc<RefCell<Vec<u64>>>,
    /// Optional cooperative cancellation token paired with its expected generation snapshot.
    pub(super) cancel: Option<(CancelToken, u64)>,
    /// Monotonic evaluation tick counter for amortized `CancelToken` polling.
    pub(super) cancel_ticks: Rc<Cell<u64>>,
    /// Active non-tail function call recursion depth guard.
    pub(super) call_depth: Rc<Cell<usize>>,
    /// Deterministic fuel budget across function calls, tail-call iterations and `List::fold` elements.
    pub(super) call_fuel: Rc<Cell<u64>>,
    /// Normative machine-step, call-depth and call-fuel limits shared by every leg.
    pub(super) limits: NormativeLimits,
    /// Optional leg-local host resource budget (`None` during normal evaluation = zero overhead).
    pub budget: Option<Arc<Budget>>,
    /// Opt-in dense semantic coverage collector (`None` during normal evaluation = zero overhead).
    pub(super) rich_cov: Option<Rc<RefCell<crate::lang::coverage::RichCoverageCollector>>>,
    /// First [`World::observe_grammar_fault`] stop of the running grammar operation.
    pub(super) grammar_fault: Rc<RefCell<Option<EvalFlow>>>,
}

/// Refusal of a runtime call to a `relation`, which has a meaning only in proofs.
pub(super) const RELATION_IN_EXEC: &str = "proof-only-relation-in-exec";

/// Cooperative cancellation polling stride in evaluation ticks.
pub(super) const CANCEL_CHECK_INTERVAL: u64 = 1024;

/// Refusal code emitted when evaluation is preempted via a [`CancelToken`].
pub const CANCELLED_REFUSAL: &str = "cancelled";

impl<'a> Deref for World<'a> {
    type Target = PreparedProgram<'a>;

    #[inline]
    fn deref(&self) -> &PreparedProgram<'a> {
        match &self.prepared {
            ProgramRef::Borrowed(p) => p,
            ProgramRef::Owned(p) => p,
        }
    }
}

impl World<'_> {
    /// Attaches a leg-local host [`Budget`] to this world.
    pub fn set_budget(&mut self, budget: Arc<Budget>) {
        self.budget = Some(budget);
    }

    #[inline]
    pub(super) fn charge_work(&self, n: u64) -> Option<EvalFlow> {
        let budget = self.budget.as_ref()?;
        budget
            .charge_work(n)
            .err()
            .map(|err| EvalFlow::Incomplete(err.reason()))
    }

    #[inline]
    pub(super) fn charge_bytes(&self, n: usize) -> Option<EvalFlow> {
        let budget = self.budget.as_ref()?;
        budget
            .charge_bytes(n)
            .err()
            .map(|err| EvalFlow::Incomplete(err.reason()))
    }

    #[inline]
    pub(super) fn charge_limbs(&self, result_limbs: usize) -> Option<EvalFlow> {
        if let Some(budget) = self.budget.as_ref() {
            return budget
                .charge_limbs(result_limbs)
                .err()
                .map(|err| EvalFlow::Incomplete(err.reason()));
        }
        if result_limbs > HostBudgetLimits::DEFAULT_MAX_LIMBS {
            let err = kayo_budget::BudgetError {
                kind: kayo_budget::BudgetKind::Limbs,
                requested: u64::try_from(result_limbs).unwrap_or(u64::MAX),
                limit: u64::try_from(HostBudgetLimits::DEFAULT_MAX_LIMBS).unwrap_or(u64::MAX),
            };
            return Some(EvalFlow::Incomplete(err.reason()));
        }
        None
    }

    #[inline]
    pub(super) fn enter_depth(&self) -> Result<Option<kayo_budget::DepthGuard<'_>>, EvalFlow> {
        let Some(budget) = self.budget.as_ref() else {
            return Ok(None);
        };
        budget
            .enter_depth()
            .map(Some)
            .map_err(|err| EvalFlow::Incomplete(err.reason()))
    }

    /// Attaches a cooperative [`CancelToken`] and expected generation snapshot to this world.
    pub fn set_cancel_token(&mut self, token: CancelToken, expected_gen: u64) {
        self.cancel = Some((token, expected_gen));
    }

    /// Builder variant of [`Self::set_cancel_token`].
    #[must_use]
    pub fn with_cancel_token(mut self, token: CancelToken, expected_gen: u64) -> Self {
        self.set_cancel_token(token, expected_gen);
        self
    }

    /// Returns `true` when the attached [`CancelToken`] has advanced past its expected generation.
    #[must_use]
    pub fn is_cancelled(&self) -> bool {
        self.cancel
            .as_ref()
            .is_some_and(|(token, expected_gen)| token.is_stale(*expected_gen))
    }

    /// Advances the cooperative preemption tick counter and checks cancellation every
    /// [`CANCEL_CHECK_INTERVAL`] ticks (including tick `0`).
    #[inline]
    pub(super) fn check_cancel_tick(&self) -> Option<EvalFlow> {
        self.cancel.as_ref()?;
        let tick = self.cancel_ticks.get();
        self.cancel_ticks.set(tick.wrapping_add(1));
        if (tick & (CANCEL_CHECK_INTERVAL - 1)) == 0 && self.is_cancelled() {
            return Some(EvalFlow::Refused(CANCELLED_REFUSAL.to_owned()));
        }
        None
    }

    /// Allocates a fresh synthetic [`crate::lang::cst::CstSpanNode`] and returns its node ID.
    pub(super) fn alloc_cst_node(&self, node: crate::lang::cst::CstSpanNode) -> u64 {
        let id = self.next_cst_id.get();
        self.next_cst_id.set(id + 1);
        self.cst_nodes.borrow_mut().insert(id, node);
        id
    }

    /// Allocates a single-child wrapper node preserving `child_nid`'s span and child link.
    pub(super) fn alloc_origin_wrapper(&self, child_nid: u64) -> u64 {
        let span = self
            .cst_nodes
            .borrow()
            .get(&child_nid)
            .map(|n| n.span)
            .unwrap_or_default();
        self.alloc_cst_node(crate::lang::cst::CstSpanNode::new(
            span,
            vec![child_nid],
            BTreeMap::new(),
        ))
    }

    /// Looks up positional child `idx` of `node_id`, filtering out the empty sentinel `0`.
    pub(super) fn child_node_id(&self, node_id: Option<u64>, idx: usize) -> Option<u64> {
        let nid = node_id?;
        self.cst_nodes
            .borrow()
            .get(&nid)
            .and_then(|n| n.child_at(idx))
            .filter(|&id| id != 0)
    }

    /// Looks up named field `field` of `node_id`, filtering out the empty sentinel `0`.
    pub(super) fn field_node_id(&self, node_id: Option<u64>, field: &str) -> Option<u64> {
        let nid = node_id?;
        self.cst_nodes
            .borrow()
            .get(&nid)
            .and_then(|n| n.fields.get(field).copied())
            .filter(|&id| id != 0)
    }

    /// Computes the bounding [`crate::lang::cst::NodeSpan`] covering all valid `node_ids`.
    pub(super) fn merged_span(
        &self,
        node_ids: impl IntoIterator<Item = u64>,
    ) -> crate::lang::cst::NodeSpan {
        let nodes = self.cst_nodes.borrow();
        let mut merged: Option<crate::lang::cst::NodeSpan> = None;
        for id in node_ids {
            if id == 0 {
                continue;
            }
            let Some(node) = nodes.get(&id) else {
                continue;
            };
            let sp = node.span;
            if sp.line == 0 && sp.end == 0 && sp.start == 0 {
                continue;
            }
            merged = Some(match merged {
                None => sp,
                Some(mut cur) => {
                    if sp.start < cur.start {
                        cur.start = sp.start;
                        cur.line = sp.line;
                        cur.col = sp.col;
                    }
                    if sp.end > cur.end {
                        cur.end = sp.end;
                    }
                    cur
                }
            });
        }
        merged.unwrap_or_default()
    }

    /// Records a stop inside a grammar expression that is not a failed match: a resource limit,
    /// `undef`, a const argument out of range, cancellation, or a relation call.
    /// A soundness fault replaces an earlier stop of another kind.
    /// The enclosing grammar operation returns it instead of its parse result.
    pub(super) fn observe_grammar_fault(&self, flow: EvalFlow) -> EvalFlow {
        let fault = match &flow {
            EvalFlow::Incomplete(r) => EvalFlow::Incomplete(r.clone()),
            EvalFlow::SoundnessFault(r) => EvalFlow::SoundnessFault(r.clone()),
            EvalFlow::Refused(r)
                if r == RELATION_IN_EXEC
                    || r == crate::lang::resolve::CONST_NAT_OUT_OF_RANGE
                    || r == CANCELLED_REFUSAL
                    || r.starts_with(crate::lang::val::UNDEF_REFUSAL_PREFIX) =>
            {
                EvalFlow::Refused(r.clone())
            }
            _ => return flow,
        };
        let mut first = self.grammar_fault.borrow_mut();
        if matches!(fault, EvalFlow::SoundnessFault(_))
            && !matches!(*first, Some(EvalFlow::SoundnessFault(_)))
        {
            *first = Some(fault);
        } else {
            first.get_or_insert(fault);
        }
        flow
    }

    /// Number of local slots a call frame of `f` needs.
    pub(super) fn frame_len(&self, f: &FnDecl) -> u32 {
        let measure = || {
            let exprs = [Some(&f.body), f.requires.as_ref(), f.decreases.as_ref()];
            crate::lang::val::frame_len_of(
                f.params.iter().map(|p| p.id),
                exprs.into_iter().flatten(),
            )
        };
        self.frame_lens
            .get(f.name.as_str())
            .map_or_else(measure, |n| *n.get_or_init(measure))
    }

    /// Lazily evaluate and memoize a top-level `const` in `mode = 0` (`World-1` purity).
    pub(super) fn resolve_const(&self, name: &str) -> EvalFlow {
        let Some(&idx) = self.const_index.get(name) else {
            return EvalFlow::Refused("unbound-var".into());
        };
        if let Some(v) = self.const_slots[idx].get() {
            return EvalFlow::Ok(v.clone());
        }
        {
            let mut active = self.const_active.borrow_mut();
            if active[idx] {
                return EvalFlow::Refused(format!("const-cycle:{name}"));
            }
            active[idx] = true;
        }
        let c = &self.program.consts[idx];
        let owned_world;
        let eval_world = if self.mode == 0 {
            self
        } else {
            owned_world = with_mode(self, 0);
            &owned_world
        };
        let res = kayo_par::with_worker_stack(|| eval_expr(&c.value, eval_world, &mut Env::new()));
        self.const_active.borrow_mut()[idx] = false;
        match res {
            EvalFlow::Ok(v) => {
                let coerced = match self.coerce_and_check(&c.ty, v, || format!("constant `{name}`")) {
                    Ok(v) => v,
                    Err(fault) => return fault.into(),
                };
                let _ = self.const_slots[idx].set(coerced.clone());
                EvalFlow::Ok(coerced)
            }
            other => other,
        }
    }
}

/// Normative non-tail call depth limit ([`NormativeLimits::DEFAULT_CALL_DEPTH`]).
pub const MAX_CALL_DEPTH: usize = NormativeLimits::DEFAULT_CALL_DEPTH;

/// Normative function-call / tail-call / `List::fold` element fuel per test or top-level evaluation
/// ([`NormativeLimits::DEFAULT_CALL_FUEL`]).
pub const DEFAULT_CALL_FUEL: u64 = NormativeLimits::DEFAULT_CALL_FUEL;

/// Normative machine-run transition budget ([`NormativeLimits::DEFAULT_MACHINE_STEPS`]).
pub const MAX_MACHINE_STEPS: u64 = NormativeLimits::DEFAULT_MACHINE_STEPS;

/// Final outcome of a `flow` that completed the boundary `boundary`.
///
/// A failing `?` that reaches a boundary without a propagation target
/// ([`boundary::Abrupt::Refused`]) is refused with `try-without-target`;
/// at a `fn` or `query` boundary the residual becomes the boundary's own result.
pub(super) fn outcome_at(boundary: Boundary, flow: EvalFlow) -> EvalOutcome {
    match (flow, boundary::absorb(boundary)) {
        (EvalFlow::Ok(v), _) => EvalOutcome::Finished(v),
        (EvalFlow::Refused(r), _) => EvalOutcome::Refused(r),
        (EvalFlow::Incomplete(reason), _) => EvalOutcome::Incomplete { reason },
        (EvalFlow::SoundnessFault(reason), _) => EvalOutcome::SoundnessFault { reason },
        (EvalFlow::PropNone | EvalFlow::PropErr(_), boundary::Abrupt::Refused) => {
            EvalOutcome::Refused(TRY_WITHOUT_TARGET.to_owned())
        }
        (EvalFlow::PropNone, boundary::Abrupt::Propagate(_)) => EvalOutcome::Finished(Val::None),
        (EvalFlow::PropErr(e), boundary::Abrupt::Propagate(_)) => {
            EvalOutcome::Finished(Val::Err(Box::new(e)))
        }
    }
}

/// Refusal code of a `?` whose boundary has no propagation target.
pub(super) const TRY_WITHOUT_TARGET: &str = "try-without-target";

pub(super) struct CallDepthGuard(pub(super) Rc<Cell<usize>>);

impl Drop for CallDepthGuard {
    fn drop(&mut self) {
        self.0.set(self.0.get().saturating_sub(1));
    }
}

/// The closed form of `program`, which is what evaluation runs.
///
/// A program without a closed form has the refusal of [`CoreProgram::executable`] as its outcome.
pub(super) fn closed_program(program: &CoreProgram) -> Result<&CoreProgram, EvalOutcome> {
    program.executable().map_err(|e| {
        let reason = e.refusal_code().map_or_else(|| e.to_string(), str::to_owned);
        EvalOutcome::Refused(reason)
    })
}

/// Runs `run` on the closed form of `program` and of `test`, which need not be a test of `program`
/// and may reach instances that no declaration of `program` reaches.
fn with_closed_test<T>(
    program: &CoreProgram,
    test: &TestDecl,
    run: impl FnOnce(&CoreProgram, &TestDecl) -> T,
) -> Result<T, EvalOutcome> {
    let closed = closed_program(program)?;
    if std::ptr::eq(closed, program) {
        return Ok(run(program, test));
    }
    let own = program.tests.iter().position(|t| std::ptr::eq(t, test) || t == test);
    if let Some(test) = own.and_then(|i| closed.tests.get(i)) {
        return Ok(run(closed, test));
    }
    let single = program
        .with_tests(vec![test.clone()])
        .map_err(|e| EvalOutcome::Refused(e.to_string()))?;
    let closed = closed_program(&single)?;
    Ok(run(closed, &closed.tests[0]))
}

/// `hits` of a closed program, counted for the declarations of its source.
fn source_hits(
    names: &InstanceNames,
    hits: &RefCell<BTreeMap<String, usize>>,
) -> BTreeMap<String, usize> {
    let mut out = BTreeMap::new();
    for (key, count) in hits.borrow().iter() {
        *out.entry(names.source_path(key).into_owned()).or_default() += count;
    }
    out
}

/// Evaluate the last (or sole) `test` block in a sealed [`CoreProgram`].
#[must_use]
pub fn eval_program(program: &CoreProgram) -> EvalOutcome {
    eval_program_with_wasm_hooks(program, &BTreeMap::new())
}

/// Evaluate the last (or sole) `test` block in a sealed [`CoreProgram`] with optional live
/// WebAssembly Component / Core Module hook runtimes keyed by `extern hook` namespace name.
#[must_use]
pub fn eval_program_with_wasm_hooks(
    program: &CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> EvalOutcome {
    eval_program_with_coverage(program, wasm_hooks).0
}

/// Evaluate the last (or sole) `test` block in a sealed [`CoreProgram`] and also return exact
/// dynamic rule/step execution hit counts (`"Machine::rule"` -> fire count).
#[must_use]
pub fn eval_program_with_coverage(
    program: &CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> (EvalOutcome, BTreeMap<String, usize>) {
    let (out, rule_hits, _) = eval_program_with_full_coverage(program, wasm_hooks);
    (out, rule_hits)
}

/// Evaluate the first `test` block in a sealed [`CoreProgram`] and return its outcome,
/// dynamic machine rule/step hit counts, and dynamic function call hit counts.
#[must_use]
pub fn eval_program_with_full_coverage(
    program: &CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> (
    EvalOutcome,
    BTreeMap<String, usize>,
    BTreeMap<String, usize>,
) {
    let (out, r, f, _) = eval_program_with_grammar_coverage(program, wasm_hooks);
    (out, r, f)
}

/// Result of evaluating a sealed [`CoreProgram`] with dynamic rule, function, and grammar
/// production hit counts.
pub type EvalCoverageResult = (
    EvalOutcome,
    BTreeMap<String, usize>,
    BTreeMap<String, usize>,
    BTreeMap<String, usize>,
);

/// Result of evaluating all `test` blocks in a sealed [`CoreProgram`] with aggregated dynamic
/// rule, function, and grammar production hit counts.
pub type EvalAllCoverageResult = (
    Vec<(String, EvalOutcome)>,
    BTreeMap<String, usize>,
    BTreeMap<String, usize>,
    BTreeMap<String, usize>,
);

/// Evaluate every test independently and aggregate the hit counts.
#[must_use]
pub fn eval_program_all_tests_with_grammar_coverage(
    program: &CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> EvalAllCoverageResult {
    eval_all_tests_with_coverage_and_limits(program, wasm_hooks, NormativeLimits::DEFAULT)
}

/// Evaluate every test independently under `limits` and aggregate the hit counts.
#[must_use]
pub fn eval_all_tests_with_coverage_and_limits(
    program: &CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    limits: NormativeLimits,
) -> EvalAllCoverageResult {
    let mut rules = BTreeMap::new();
    let mut functions = BTreeMap::new();
    let mut grammars = BTreeMap::new();
    let mut outcomes = Vec::with_capacity(program.tests.len());
    let closed = match closed_program(program) {
        Ok(closed) => closed,
        Err(refused) => {
            if program.tests.is_empty() {
                outcomes.push((String::new(), refused));
            } else {
                outcomes.extend(program.tests.iter().map(|t| (t.name.clone(), refused.clone())));
            }
            return (outcomes, rules, functions, grammars);
        }
    };
    let names = InstanceNames::new(program, closed);
    if program.tests.is_empty() {
        outcomes.push((String::new(), EvalOutcome::Finished(Val::Unit)));
    }
    let prepared = PreparedProgram::index(closed);
    for test in &closed.tests {
        let mut world = world_of(ProgramRef::Borrowed(&prepared), wasm_hooks, limits);
        let outcome = eval_test_in_world(test, &mut world);
        outcomes.push((test.name.clone(), outcome));
        for (total, hits) in [
            (&mut rules, &world.rule_hits),
            (&mut functions, &world.fn_hits),
            (&mut grammars, &world.grammar_hits),
        ] {
            for (key, count) in source_hits(&names, hits) {
                *total.entry(key).or_default() += count;
            }
        }
    }
    (outcomes, rules, functions, grammars)
}

/// Evaluate every `test` block in a sealed [`CoreProgram`] and return `(test_name, outcome)` in
/// declaration order.
#[must_use]
pub fn eval_program_all_tests(program: &CoreProgram) -> Vec<(String, EvalOutcome)> {
    eval_program_all_tests_with_grammar_coverage(program, &BTreeMap::new()).0
}

/// Evaluate every `test` block independently under explicit normative `limits`.
#[must_use]
pub fn eval_program_all_tests_with_limits(
    program: &CoreProgram,
    limits: NormativeLimits,
) -> Vec<(String, EvalOutcome)> {
    let closed = match closed_program(program) {
        Ok(closed) => closed,
        Err(refused) => {
            let refused = |t: &TestDecl| (t.name.clone(), refused.clone());
            return program.tests.iter().map(refused).collect();
        }
    };
    let prepared = PreparedProgram::index(closed);
    closed
        .tests
        .iter()
        .map(|test| {
            let outcome = eval_test_in_world(test, &mut prepared.world(limits));
            (test.name.clone(), outcome)
        })
        .collect()
}

/// Evaluate every `test` block independently under explicit normative `limits` and a fresh
/// [`Budget`] per test created from `host_limits`.
#[must_use]
pub fn eval_program_all_tests_with_budget(
    program: &CoreProgram,
    limits: NormativeLimits,
    host_limits: HostBudgetLimits,
) -> Vec<(String, EvalOutcome)> {
    let closed = match closed_program(program) {
        Ok(closed) => closed,
        Err(refused) => {
            let refused = |t: &TestDecl| (t.name.clone(), refused.clone());
            return program.tests.iter().map(refused).collect();
        }
    };
    let prepared = PreparedProgram::index(closed);
    closed
        .tests
        .iter()
        .map(|test| {
            let mut world = prepared.world(limits);
            world.set_budget(Arc::new(Budget::new(host_limits)));
            let outcome = eval_test_in_world(test, &mut world);
            (test.name.clone(), outcome)
        })
        .collect()
}

/// Evaluate the first `test` block in a sealed [`CoreProgram`] under explicit normative `limits`
/// and a host [`Budget`].
#[must_use]
pub fn eval_program_with_budget(
    program: &CoreProgram,
    limits: NormativeLimits,
    budget: Arc<Budget>,
) -> EvalOutcome {
    let Some(test) = program.tests.first() else {
        return EvalOutcome::Finished(Val::Unit);
    };
    with_closed_test(program, test, |closed, test| {
        let mut world = function_world_with_limits(closed, &BTreeMap::new(), limits);
        world.set_budget(budget);
        eval_test_in_world(test, &mut world)
    })
    .unwrap_or_else(|refused| refused)
}

/// Evaluate the first `test` block in a sealed [`CoreProgram`] and return its outcome,
/// dynamic machine rule/step hit counts, function call hit counts, and grammar production hit counts.
#[must_use]
pub fn eval_program_with_grammar_coverage(
    program: &CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> EvalCoverageResult {
    let stopped = |outcome| (outcome, BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
    let closed = match closed_program(program) {
        Ok(closed) => closed,
        Err(refused) => return stopped(refused),
    };
    let Some(test) = closed.tests.first() else {
        return stopped(EvalOutcome::Finished(Val::Unit));
    };
    let mut world = function_world(closed, wasm_hooks);
    let outcome = eval_test_in_world(test, &mut world);
    let names = InstanceNames::new(program, closed);
    (
        outcome,
        source_hits(&names, &world.rule_hits),
        source_hits(&names, &world.fn_hits),
        world.grammar_hits.take(),
    )
}

/// Evaluate each test in an independent world against the same sealed program.
#[must_use]
pub fn eval_tests_batch_with_wasm_hooks(
    program: &CoreProgram,
    tests: &[&TestDecl],
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> Vec<EvalOutcome> {
    let limits = NormativeLimits::DEFAULT;
    if !closed_program(program).is_ok_and(|closed| std::ptr::eq(closed, program)) {
        return tests
            .iter()
            .map(|test| eval_test_with_limits(program, test, wasm_hooks, limits))
            .collect();
    }
    let prepared = PreparedProgram::index(program);
    tests
        .iter()
        .map(|test| {
            let mut world = world_of(ProgramRef::Borrowed(&prepared), wasm_hooks, limits);
            eval_test_in_world(test, &mut world)
        })
        .collect()
}

/// Evaluate one test in a fresh world of `program` under explicit normative `limits`.
#[must_use]
pub fn eval_test_with_limits(
    program: &CoreProgram,
    test: &TestDecl,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    limits: NormativeLimits,
) -> EvalOutcome {
    with_closed_test(program, test, |closed, test| {
        eval_test_in_world(test, &mut function_world_with_limits(closed, wasm_hooks, limits))
    })
    .unwrap_or_else(|refused| refused)
}

/// Like [`eval_test_with_limits`], also returning the rule, function and grammar production hit
/// counts of the evaluation and the call fuel used.
#[must_use]
pub fn eval_test_with_coverage_and_limits(
    program: &CoreProgram,
    test: &TestDecl,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    limits: NormativeLimits,
) -> (EvalCoverageResult, u64) {
    with_closed_test(program, test, |closed, test| {
        let mut world = function_world_with_limits(closed, wasm_hooks, limits);
        let outcome = eval_test_in_world(test, &mut world);
        let names = InstanceNames::new(program, closed);
        let coverage = (
            outcome,
            source_hits(&names, &world.rule_hits),
            source_hits(&names, &world.fn_hits),
            world.grammar_hits.take(),
        );
        (coverage, limits.call_fuel - world.call_fuel.get())
    })
    .unwrap_or_else(|refused| {
        ((refused, BTreeMap::new(), BTreeMap::new(), BTreeMap::new()), 0)
    })
}

/// Evaluate the first `test` block in a sealed [`CoreProgram`] under explicit normative `limits`.
#[must_use]
pub fn eval_program_with_limits(
    program: &CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    limits: NormativeLimits,
) -> EvalOutcome {
    program.tests.first().map_or(EvalOutcome::Finished(Val::Unit), |test| {
        eval_test_with_limits(program, test, wasm_hooks, limits)
    })
}

fn eval_test_in_world(test: &TestDecl, world: &mut World<'_>) -> EvalOutcome {
    eval_test_body_in_world(&test.hook_binds, &test.body, world)
}

fn eval_test_body_in_world(
    hook_binds: &[HookBind],
    body: &Expr,
    world: &mut World<'_>,
) -> EvalOutcome {
    world.mode = 2;
    let mut env = Env::new();
    let result = match eval_hook_binds(hook_binds, world, &mut env) {
        Ok(hooks) => {
            world.hooks = HookScope::root(hooks);
            kayo_par::with_worker_stack(|| eval_expr(body, world, &mut env))
        }
        Err(flow) => flow,
    };
    outcome_at(Boundary::Test, result)
}

pub(super) fn eval_hook_binds(
    binds: &[HookBind],
    w: &World<'_>,
    env: &mut Env,
) -> Result<Vec<HookEntry>, EvalFlow> {
    let mut value = |expr, error: &str| match eval_expr(expr, w, env) {
        EvalFlow::Ok(v) => Ok(v),
        EvalFlow::PropNone | EvalFlow::PropErr(_) => Err(EvalFlow::Refused(error.to_owned())),
        flow => Err(flow),
    };
    let mut out = Vec::new();
    for b in binds {
        let mut args = Vec::with_capacity(b.args.len());
        for a in &b.args {
            args.push(value(a, "hook-arg-error")?);
        }
        let res = value(&b.result, "hook-res-error")?;
        out.push(HookEntry {
            hook: b.hook.clone(),
            op: b.op.clone(),
            args,
            result: res,
        });
    }
    Ok(out)
}

/// Evaluate a named function `fn_name(args...)` in a sealed [`CoreProgram`] and return its
/// outcome plus dynamic rule hits and function call hits.
///
/// Used by spec-driven `FLOW.toml` execution (`[spec] entry = "<lang>.kayo"`, `eval = "<fn>"`).
#[must_use]
pub fn eval_fn_with_coverage(
    program: &CoreProgram,
    fn_name: &str,
    args: Vec<Val>,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> (
    EvalOutcome,
    BTreeMap<String, usize>,
    BTreeMap<String, usize>,
) {
    let closed = match closed_program(program) {
        Ok(closed) => closed,
        Err(refused) => return (refused, BTreeMap::new(), BTreeMap::new()),
    };
    let world = function_world(closed, wasm_hooks);
    let outcome = eval_fn_in_world(&world, fn_name, args);
    let names = InstanceNames::new(program, closed);
    (
        outcome,
        source_hits(&names, &world.rule_hits),
        source_hits(&names, &world.fn_hits),
    )
}

fn eval_fn_in_world(world: &World<'_>, fn_name: &str, args: Vec<Val>) -> EvalOutcome {
    let Some(&func) = world.fns.get(fn_name) else {
        return EvalOutcome::Refused(format!("unknown-entry-fn:{fn_name}"));
    };
    outcome_at(Boundary::Fn, eval_call_fn(func, args, &Env::new(), world))
}

pub(super) fn with_mode<'a>(w: &World<'a>, mode: u8) -> World<'a> {
    World { mode, ..w.clone() }
}

pub(super) fn with_hooks<'a>(w: &World<'a>, extra: Vec<HookEntry>) -> World<'a> {
    World {
        hooks: HookScope::nested(extra, &w.hooks),
        ..w.clone()
    }
}

fn function_world<'a>(
    program: &'a CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> World<'a> {
    function_world_with_limits(program, wasm_hooks, NormativeLimits::DEFAULT)
}

fn function_world_with_limits<'a>(
    program: &'a CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    limits: NormativeLimits,
) -> World<'a> {
    let prepared = ProgramRef::Owned(Rc::new(PreparedProgram::index(program)));
    world_of(prepared, wasm_hooks, limits)
}

fn world_of<'a>(
    prepared: ProgramRef<'a>,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    limits: NormativeLimits,
) -> World<'a> {
    let consts = match &prepared {
        ProgramRef::Borrowed(p) => p.program.consts.len(),
        ProgramRef::Owned(p) => p.program.consts.len(),
    };
    World {
        prepared,
        const_slots: (0..consts).map(|_| OnceCell::new()).collect(),
        const_active: Rc::new(RefCell::new(vec![false; consts])),
        hooks: Rc::default(),
        wasm_hooks: Rc::new(wasm_hooks.clone()),
        mode: 0,
        rule_hits: Rc::new(RefCell::new(BTreeMap::new())),
        fn_hits: Rc::new(RefCell::new(BTreeMap::new())),
        grammar_hits: Rc::new(RefCell::new(BTreeMap::new())),
        lr_tables: Rc::new(RefCell::new(BTreeMap::new())),
        cst_nodes: Rc::new(RefCell::new(BTreeMap::new())),
        next_cst_id: Rc::new(Cell::new(1)),
        last_node_id: Rc::new(Cell::new(None)),
        origin_stack: Rc::new(RefCell::new(Vec::new())),
        cancel: None,
        cancel_ticks: Rc::new(Cell::new(0)),
        call_depth: Rc::new(Cell::new(0)),
        call_fuel: Rc::new(Cell::new(limits.call_fuel)),
        limits,
        budget: None,
        rich_cov: None,
        grammar_fault: Rc::new(RefCell::new(None)),
    }
}

/// Number of 64-bit magnitude limbs of `n` (`0` for zero).
pub(super) fn kayo_int_limbs(n: &kayo_native_rt::KayoInt) -> usize {
    match n {
        kayo_native_rt::KayoInt::Small(0) => 0,
        kayo_native_rt::KayoInt::Small(v) => {
            if v.unsigned_abs() <= u128::from(u64::MAX) {
                1
            } else {
                2
            }
        }
        kayo_native_rt::KayoInt::Big(b) => {
            use std::fmt::Write as _;
            struct CommaCounter(usize);
            impl std::fmt::Write for CommaCounter {
                fn write_str(&mut self, s: &str) -> std::fmt::Result {
                    self.0 += s.bytes().filter(|&byte| byte == b',').count();
                    Ok(())
                }
            }
            let mut counter = CommaCounter(0);
            let _ = write!(&mut counter, "{b:?}");
            counter.0
        }
    }
}

/// Evaluate a single [`TestDecl`] against a pinned `base_program` using
/// a prebuilt `Arc<CoverageSchema>` (no World-1 cloning and no `CoverageSchema` rebuild per
/// corpus vector).
///
/// When `schema` was built for a program with a different coverage site layout,
/// a schema for `base_program` is built instead,
/// so dense site IDs never attribute hits to another program's branches.
#[must_use]
pub fn eval_test_with_shared_schema(
    base_program: &CoreProgram,
    test: &TestDecl,
    schema: &Arc<CoverageSchema>,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> (EvalOutcome, RichCaseCoverage) {
    eval_test_with_schema_and_limits(
        base_program,
        test,
        schema,
        wasm_hooks,
        NormativeLimits::DEFAULT,
    )
}

/// Like [`eval_test_with_shared_schema`], under explicit normative `limits`.
#[must_use]
pub fn eval_test_with_schema_and_limits(
    base_program: &CoreProgram,
    test: &TestDecl,
    schema: &Arc<CoverageSchema>,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    limits: NormativeLimits,
) -> (EvalOutcome, RichCaseCoverage) {
    let schema = if schema.matches_program(base_program) {
        Arc::clone(schema)
    } else {
        Arc::new(CoverageSchema::from_program(base_program))
    };
    with_closed_test(base_program, test, |closed, test| {
        let schema = closed_schema(schema, base_program, closed);
        eval_closed_test_with_schema(closed, test, schema, wasm_hooks, limits)
    })
    .unwrap_or_else(|refused| (refused, RichCaseCoverage::default()))
}

/// `schema` of `program`, recording the evaluation of `closed`.
fn closed_schema(
    schema: Arc<CoverageSchema>,
    program: &CoreProgram,
    closed: &CoreProgram,
) -> Arc<CoverageSchema> {
    if std::ptr::eq(program, closed) {
        schema
    } else {
        Arc::new(schema.for_closed(program, closed))
    }
}

/// `schema` must be the [`closed_schema`] of `closed`.
fn eval_closed_test_with_schema(
    closed: &CoreProgram,
    test: &TestDecl,
    schema: Arc<CoverageSchema>,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    limits: NormativeLimits,
) -> (EvalOutcome, RichCaseCoverage) {
    let collector = Rc::new(RefCell::new(RichCoverageCollector::from_shared(schema)));
    let mut world = function_world_with_limits(closed, wasm_hooks, limits);
    world.rich_cov = Some(Rc::clone(&collector));
    let outcome = eval_test_in_world(test, &mut world);
    let mut cov = collector.borrow().into_summary();
    for (k, v) in world.grammar_hits.borrow().iter() {
        cov.grammar_label_hits
            .insert(k.clone(), u32::try_from(*v).unwrap_or(u32::MAX));
    }
    (outcome, cov)
}

/// Evaluate the first `test` block in a sealed [`CoreProgram`] with dense opt-in
/// [`RichCaseCoverage`] collection (depth-1 + depth-2).
#[must_use]
pub fn eval_program_with_rich_coverage(
    program: &CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> (EvalOutcome, RichCaseCoverage) {
    let schema = Arc::new(CoverageSchema::from_program(program));
    let Some(test) = program.tests.first() else {
        return (
            EvalOutcome::Finished(Val::Unit),
            RichCaseCoverage::default(),
        );
    };
    eval_test_with_shared_schema(program, test, &schema, wasm_hooks)
}

/// Evaluate ALL `test` blocks in a sealed [`CoreProgram`] reusing ONE `CoverageSchema` and
/// returning the merged [`RichCaseCoverage`].
#[must_use]
pub fn eval_program_all_tests_with_rich_coverage(
    program: &CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> RichCaseCoverage {
    let mut merged = RichCaseCoverage::default();
    let Ok(closed) = closed_program(program) else {
        return merged;
    };
    let schema = Arc::new(CoverageSchema::from_program(program));
    let schema = closed_schema(schema, program, closed);
    for test in &closed.tests {
        let (_, cov) = eval_closed_test_with_schema(
            closed,
            test,
            Arc::clone(&schema),
            wasm_hooks,
            NormativeLimits::DEFAULT,
        );
        merged.merge(&cov);
    }
    merged
}

/// Evaluate a named World-1 function `fn_name(args...)` with dense opt-in
/// [`RichCaseCoverage`] collection.
#[must_use]
pub fn eval_fn_with_rich_coverage(
    program: &CoreProgram,
    fn_name: &str,
    args: Vec<Val>,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> (EvalOutcome, RichCaseCoverage) {
    let closed = match closed_program(program) {
        Ok(closed) => closed,
        Err(refused) => return (refused, RichCaseCoverage::default()),
    };
    let schema = Arc::new(CoverageSchema::from_program(program));
    let schema = closed_schema(schema, program, closed);
    let collector = Rc::new(RefCell::new(RichCoverageCollector::from_shared(schema)));
    let mut world = function_world(closed, wasm_hooks);
    world.rich_cov = Some(Rc::clone(&collector));
    let Some(&func) = world.fns.get(fn_name) else {
        let cov = collector.borrow().into_summary();
        return (EvalOutcome::Refused(format!("unknown-entry-fn:{fn_name}")), cov);
    };
    let outcome = outcome_at(Boundary::Fn, eval_call_fn(func, args, &Env::new(), &world));
    let mut cov = collector.borrow().into_summary();
    for (label, count) in world.grammar_hits.borrow().iter() {
        *cov.grammar_label_hits.entry(label.clone()).or_default() +=
            u32::try_from(*count).unwrap_or(u32::MAX);
    }
    (outcome, cov)
}

/// Evaluate a named World-2 `query` declaration `query_name(args...)` against a sealed
/// [`CoreProgram`] (used by harness-bound `[[obligation]] query = "..."` checks).
#[must_use]
pub fn eval_query_by_name(
    program: &CoreProgram,
    query_name: &str,
    args: Vec<Val>,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> EvalOutcome {
    let closed = match closed_program(program) {
        Ok(closed) => closed,
        Err(refused) => return refused,
    };
    let mut world = function_world(closed, wasm_hooks);
    eval_query_in_world(&mut world, query_name, args)
}

/// Evaluate the first `test` block in a sealed [`CoreProgram`] with cooperative [`CancelToken`]
/// preemption under explicit normative `limits`.
#[must_use]
pub fn eval_program_with_cancel(
    program: &CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    limits: NormativeLimits,
    cancel: CancelToken,
    expected_gen: u64,
) -> EvalOutcome {
    let closed = match closed_program(program) {
        Ok(closed) => closed,
        Err(refused) => return refused,
    };
    closed.tests.first().map_or(EvalOutcome::Finished(Val::Unit), |test| {
        let mut world =
            function_world_with_limits(closed, wasm_hooks, limits).with_cancel_token(cancel, expected_gen);
        eval_test_in_world(test, &mut world)
    })
}

/// Evaluate a named World-1 function `fn_name(args...)` with cooperative [`CancelToken`]
/// preemption under explicit normative `limits`.
#[must_use]
pub fn eval_fn_with_cancel(
    program: &CoreProgram,
    fn_name: &str,
    args: Vec<Val>,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    limits: NormativeLimits,
    cancel: CancelToken,
    expected_gen: u64,
) -> EvalOutcome {
    let closed = match closed_program(program) {
        Ok(closed) => closed,
        Err(refused) => return refused,
    };
    let world = function_world_with_limits(closed, wasm_hooks, limits)
        .with_cancel_token(cancel, expected_gen);
    eval_fn_in_world(&world, fn_name, args)
}

/// Evaluate a named World-2 `query` declaration `query_name(args...)` with cooperative
/// [`CancelToken`] preemption under explicit normative `limits`.
#[must_use]
pub fn eval_query_with_cancel(
    program: &CoreProgram,
    query_name: &str,
    args: Vec<Val>,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    limits: NormativeLimits,
    cancel: CancelToken,
    expected_gen: u64,
) -> EvalOutcome {
    let closed = match closed_program(program) {
        Ok(closed) => closed,
        Err(refused) => return refused,
    };
    let mut world = function_world_with_limits(closed, wasm_hooks, limits)
        .with_cancel_token(cancel, expected_gen);
    eval_query_in_world(&mut world, query_name, args)
}

fn eval_query_in_world(world: &mut World<'_>, query_name: &str, args: Vec<Val>) -> EvalOutcome {
    world.mode = 2;
    let Some(&q) = world.queries.get(query_name) else {
        return EvalOutcome::Refused(format!("unknown-query:{query_name}"));
    };
    if q.params.len() != args.len() {
        return EvalOutcome::Refused(format!(
            "query-arity-mismatch:{query_name}:expected-{}:got-{}",
            q.params.len(),
            args.len()
        ));
    }
    let mut qenv = Env::new();
    for (p, v) in q.params.iter().zip(args) {
        if let Err(fault) = world.bind_param(query_name, p, v, None, &mut qenv) {
            return outcome_at(Boundary::Query, fault.into());
        }
    }
    let flow = match kayo_par::with_worker_stack(|| eval_expr(&q.body, world, &mut qenv)) {
        flow @ EvalFlow::Ok(_) => finish_fn_call(query_name, &q.ret_ty, flow, world),
        flow => flow,
    };
    outcome_at(Boundary::Query, flow)
}

fn initialize_constants(world: &World<'_>) -> Result<(), String> {
    for c in &world.program.consts {
        match world.resolve_const(&c.name) {
            EvalFlow::Ok(_) => {}
            EvalFlow::Refused(reason) => {
                return Err(format!("cannot initialize {} ({reason})", c.name));
            }
            EvalFlow::Incomplete(reason) => {
                return Err(format!("cannot initialize {} (incomplete: {reason})", c.name));
            }
            EvalFlow::SoundnessFault(reason) => {
                return Err(format!("cannot initialize {} (soundness fault: {reason})", c.name));
            }
            EvalFlow::PropNone | EvalFlow::PropErr(_) => {
                return Err(format!("cannot initialize {}", c.name));
            }
        }
    }
    Ok(())
}

#[doc(hidden)]
pub fn check_constants(program: &CoreProgram) -> Result<(), String> {
    let closed = program.executable().map_err(|e| e.to_string())?;
    initialize_constants(&function_world(closed, &BTreeMap::new()))
}

#[cfg(test)]
mod prims_tests;

#[cfg(test)]
#[test]
fn incomplete_hook_arguments_and_results_preserve_depth_limit() {
    let core = crate::lang::elaborate_spec(
        "
        effect Io { fn ping(n: Int) -> Int; }
        partial fn deep() -> Int { 1 + deep() }
        test arg with { Io::ping(deep()) => 1 } { 1 }
        test res with { Io::ping(1) => deep() } { 1 }
    ",
    )
    .expect("hook bindings");
    let outcomes = eval_program_all_tests(&core);
    assert_eq!(outcomes.len(), 2);
    for (_, outcome) in outcomes {
        assert_eq!(
            outcome,
            EvalOutcome::Incomplete {
                reason: "call-depth-limit:512".into()
            }
        );
    }
}

#[cfg(test)]
mod cancel_tests {
    use super::{
        CANCEL_CHECK_INTERVAL, CANCELLED_REFUSAL, CancelToken, EvalFlow, EvalOutcome,
        NormativeLimits, Val, eval_fn_with_cancel, eval_program_with_cancel, eval_query_with_cancel,
        function_world_with_limits,
    };
    use std::collections::BTreeMap;

    #[test]
    fn cancel_token_preempts_before_start_and_respects_generation() {
        let core = crate::lang::elaborate_spec(
            "fn double(x: Int) -> Int { x + x }
             query q_double(x: Int) -> Int { double(x) }
             test t { double(21) }",
        )
        .expect("valid spec");

        let token = CancelToken::new();
        let gen0 = token.snapshot_gen();
        token.cancel();

        let limits = NormativeLimits::DEFAULT;
        assert_eq!(
            eval_fn_with_cancel(
                &core,
                "double",
                vec![Val::Z(21.into())],
                &BTreeMap::new(),
                limits,
                token.clone(),
                gen0,
            ),
            EvalOutcome::Refused(CANCELLED_REFUSAL.to_owned())
        );
        assert_eq!(
            eval_query_with_cancel(
                &core,
                "q_double",
                vec![Val::Z(21.into())],
                &BTreeMap::new(),
                limits,
                token.clone(),
                gen0,
            ),
            EvalOutcome::Refused(CANCELLED_REFUSAL.to_owned())
        );
        assert_eq!(
            eval_program_with_cancel(&core, &BTreeMap::new(), limits, token.clone(), gen0),
            EvalOutcome::Refused(CANCELLED_REFUSAL.to_owned())
        );

        let gen1 = token.snapshot_gen();
        assert_eq!(
            eval_fn_with_cancel(
                &core,
                "double",
                vec![Val::Z(21.into())],
                &BTreeMap::new(),
                limits,
                token.clone(),
                gen1,
            ),
            EvalOutcome::Finished(Val::Z(42.into()))
        );
        assert_eq!(
            eval_query_with_cancel(
                &core,
                "q_double",
                vec![Val::Z(21.into())],
                &BTreeMap::new(),
                limits,
                token,
                gen1,
            ),
            EvalOutcome::Finished(Val::Z(42.into()))
        );
    }

    #[test]
    fn cancel_token_polls_every_1024_ticks() {
        let core = crate::lang::elaborate_spec("test t { 1 }").expect("valid spec");
        let token = CancelToken::new();
        let gen0 = token.snapshot_gen();
        let mut world = function_world_with_limits(&core, &BTreeMap::new(), NormativeLimits::DEFAULT);
        world.set_cancel_token(token.clone(), gen0);
        assert!(!world.is_cancelled());
        assert!(world.check_cancel_tick().is_none());

        token.cancel();
        assert!(world.is_cancelled());

        for _ in 1..CANCEL_CHECK_INTERVAL {
            assert!(world.check_cancel_tick().is_none());
        }
        assert!(matches!(
            world.check_cancel_tick(),
            Some(EvalFlow::Refused(r)) if r == CANCELLED_REFUSAL
        ));
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn cancel_token_preempts_mid_loop_fn_and_query() {
        let core = crate::lang::elaborate_spec(
            "partial fn spin() -> Int { spin() }
             query q_spin() -> Int { spin() }
             test t { spin() }",
        )
        .expect("valid spec");

        let limits = NormativeLimits {
            call_fuel: u64::MAX,
            ..NormativeLimits::DEFAULT
        };

        let token = CancelToken::new();
        let gen0 = token.snapshot_gen();
        let cancel_handle = token.clone();
        let canceller = std::thread::spawn(move || {
            std::thread::sleep(std::time::Duration::from_millis(5));
            cancel_handle.cancel();
        });
        let outcome = eval_fn_with_cancel(&core, "spin", vec![], &BTreeMap::new(), limits, token, gen0);
        canceller.join().expect("canceller thread");
        assert_eq!(outcome, EvalOutcome::Refused(CANCELLED_REFUSAL.to_owned()));

        let q_token = CancelToken::new();
        let q_gen0 = q_token.snapshot_gen();
        let q_handle = q_token.clone();
        let q_canceller = std::thread::spawn(move || {
            std::thread::sleep(std::time::Duration::from_millis(5));
            q_handle.cancel();
        });
        let q_outcome = eval_query_with_cancel(
            &core,
            "q_spin",
            vec![],
            &BTreeMap::new(),
            limits,
            q_token,
            q_gen0,
        );
        q_canceller.join().expect("query canceller thread");
        assert_eq!(q_outcome, EvalOutcome::Refused(CANCELLED_REFUSAL.to_owned()));
    }

    #[test]
    fn stateless_effect_machine_synthetic_tool_fns_execute_in_core_eval() {
        let core = crate::lang::elaborate_spec(
            r#"
            effect EffA {
                fn op(x: Int) -> Int;
            }
            effect EffB {
                fn fmt(s: Str) -> Str;
            }
            fn target_fn(x: Int) -> Int { x * 3 + 1 }
            fn toy_fmt(s: Str, n: Int) -> Str {
                if n > 0 { s } else { "" }
            }
            machine ToyIde : EffA, EffB {
                rule op = target_fn;
                rule fmt(s: Str) -> Str = toy_fmt(s, 1);
            }
            "#,
        )
        .expect("ToyIde elaborates");

        let eval = super::PreparedProgram::new(&core);
        assert_eq!(
            eval.eval_fn(
                &crate::lang::core_ir::synthesized_tool_fn_name("ToyIde", "op"),
                vec![Val::Z(7.into())],
                NormativeLimits::DEFAULT,
            ),
            EvalOutcome::Finished(Val::Z(22.into()))
        );
        assert_eq!(
            eval.eval_fn(
                &crate::lang::core_ir::synthesized_tool_fn_name("ToyIde", "fmt"),
                vec![Val::Str(std::sync::Arc::new("hello".to_owned()))],
                NormativeLimits::DEFAULT,
            ),
            EvalOutcome::Finished(Val::Str(std::sync::Arc::new("hello".to_owned())))
        );
    }

    #[test]
    fn generic_effect_machine_synthetic_tool_fns_execute_in_core_eval() {
        let core = crate::lang::elaborate_spec(
            r#"
            pub struct ToyDoc { text: Str }
            pub effect Formatter<Ast> {
                fn parse(s: Str) -> Option<Ast>;
                fn unparse(a: Ast) -> Str;
                fn fmt(s: Str) -> Str;
            }
            fn toy_parse(s: Str) -> Option<ToyDoc> {
                if s == "" { Option::None } else { Option::Some(new ToyDoc { text: s }) }
            }
            fn toy_unparse(a: ToyDoc) -> Str { a.text }
            fn toy_fmt(s: Str, n: Int) -> Str {
                if n > 0 { s } else { "" }
            }
            pub machine ToyFmt : Formatter<ToyDoc> {
                rule parse = toy_parse;
                rule unparse = toy_unparse;
                rule fmt(s: Str) -> Str = toy_fmt(s, 1);
            }
            "#,
        )
        .expect("ToyFmt elaborates");

        let eval = super::PreparedProgram::new(&core);
        let parse_fn = crate::lang::core_ir::synthesized_tool_fn_name("ToyFmt", "parse");
        let unparse_fn = crate::lang::core_ir::synthesized_tool_fn_name("ToyFmt", "unparse");
        let fmt_fn = crate::lang::core_ir::synthesized_tool_fn_name("ToyFmt", "fmt");
        let parsed = eval.eval_fn(
            &parse_fn,
            vec![Val::Str(std::sync::Arc::new("doc".to_owned()))],
            NormativeLimits::DEFAULT,
        );
        let EvalOutcome::Finished(Val::Some(doc)) = parsed else {
            panic!("expected Some(ToyDoc), got {parsed:?}");
        };
        assert_eq!(
            eval.eval_fn(
                &parse_fn,
                vec![Val::Str(std::sync::Arc::new(String::new()))],
                NormativeLimits::DEFAULT,
            ),
            EvalOutcome::Finished(Val::None)
        );
        assert_eq!(
            eval.eval_fn(
                &unparse_fn,
                vec![(*doc).clone()],
                NormativeLimits::DEFAULT,
            ),
            EvalOutcome::Finished(Val::Str(std::sync::Arc::new("doc".to_owned())))
        );
        assert_eq!(
            eval.eval_fn(
                &fmt_fn,
                vec![Val::Str(std::sync::Arc::new("formatted".to_owned()))],
                NormativeLimits::DEFAULT,
            ),
            EvalOutcome::Finished(Val::Str(std::sync::Arc::new("formatted".to_owned())))
        );
    }

    #[test]
    fn injective_tool_fn_names_disambiguate_double_underscore_machine_and_rule() {
        let core = crate::lang::elaborate_spec(
            r"
            pub effect E1 { fn b__c(x: U64) -> U64; }
            pub effect E2 { fn c(x: U64) -> U64; }
            pub machine A : E1 { rule b__c(x: U64) -> U64 = x; }
            pub machine A__b : E2 { rule c(x: U64) -> U64 = 999; }
            ",
        )
        .expect("distinct synthetic names");
        let fn_a = crate::lang::core_ir::synthesized_tool_fn_name("A", "b__c");
        let fn_ab = crate::lang::core_ir::synthesized_tool_fn_name("A__b", "c");
        assert_ne!(fn_a, fn_ab);
        let eval = super::PreparedProgram::new(&core);
        assert_eq!(
            eval.eval_fn(
                &fn_a,
                vec![Val::Int(crate::lang::core_ir::IntWidth::U64, 5)],
                NormativeLimits::DEFAULT,
            ),
            EvalOutcome::Finished(Val::Int(crate::lang::core_ir::IntWidth::U64, 5))
        );
        assert_eq!(
            eval.eval_fn(
                &fn_ab,
                vec![Val::Int(crate::lang::core_ir::IntWidth::U64, 5)],
                NormativeLimits::DEFAULT,
            ),
            EvalOutcome::Finished(Val::Int(crate::lang::core_ir::IntWidth::U64, 999))
        );
    }

    #[test]
    fn kayo_int_limbs_reports_exact_64bit_limb_counts() {
        use kayo_native_rt::KayoInt;
        assert_eq!(super::kayo_int_limbs(&KayoInt::from_i128(0)), 0);
        assert_eq!(super::kayo_int_limbs(&KayoInt::from_i128(1)), 1);
        assert_eq!(super::kayo_int_limbs(&KayoInt::from_i128(-1)), 1);
        assert_eq!(super::kayo_int_limbs(&KayoInt::from_i128(i128::from(u64::MAX))), 1);
        assert_eq!(super::kayo_int_limbs(&KayoInt::from_i128(i128::MAX)), 2);
        assert_eq!(super::kayo_int_limbs(&KayoInt::from_i128(i128::MIN)), 2);
        let big2 = KayoInt::from_words([0, 1u64 << 63, 0, 0]);
        assert_eq!(super::kayo_int_limbs(&big2), 2);
        let big3 = KayoInt::from_words([0, 0, 1, 0]);
        assert_eq!(super::kayo_int_limbs(&big3), 3);
        let big4 = KayoInt::from_words([0, 0, 0, 1]);
        assert_eq!(super::kayo_int_limbs(&big4), 4);
        let big7 = big4.clone() * big4;
        assert_eq!(super::kayo_int_limbs(&big7), 7);
    }
}

