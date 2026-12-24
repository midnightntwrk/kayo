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
mod stdlib;
mod type_gen;
mod wasm_hooks;

pub use checkpoint::{
    MachineCheckpoint, MachineSession, RunSuffix, SessionStep, capture_checkpoint,
    restore_checkpoint, step_from_checkpoint,
};
pub use crash_dst::{
    CrashDstError, CrashFailure, CrashImage, CrashReport, CrashStatus, DiskOp, MissingSync,
    RecoveryTarget, core_eval_check, crash_schedule, diagnose_missing_sync, disk_ops_from_trace,
    pathfinder_crash_images, run_crash_images, validate_log,
};
pub use grammar_codec::{GrammarCodecReport, grammar_codec_laws};
pub use machine::{
    INIT_RULE_NAME, MachineTraceRecorder, StepTraceEntry, TraceAction, TraceEnd,
};
pub use type_gen::{GuardDict, TypeGen};

#[doc(hidden)]
pub use wasm_hooks::{component_val_to_val, eval_wasm_hook_runtime, val_to_component_val};

use crate::lang::core_ir::{CoreGrammar, CoreMachine, CoreProgram, IntWidth};
use crate::lang::core_ir::{FnDecl, HookBind, LawDecl, QueryDecl};
use crate::lang::grammar_lr::LrTable;
pub use crate::lang::val::{
    EvalOutcome, HookRuntime, Val, cmp_val_decl_order, mask_width, ordered_entries,
    ordered_set_elements,
};
use crate::lang::boundary::{self, Boundary};
use crate::lang::ide_contract::CancelToken;
use crate::lang::val::{Env, EvalFlow};
use expr::{eval_call_fn, eval_expr};
pub use kayo_budget::NormativeLimits;
use kayo_hooks::WasmHookRuntime;
use std::cell::{Cell, OnceCell, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;
use std::sync::Arc;
use stdlib::coerce_type;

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
}

pub(super) enum StepFlow {
    Stepped(Box<StepResult>),
    Stuck,
    Refused(String),
    Incomplete(String),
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

pub(super) struct World<'a> {
    pub(super) program: &'a CoreProgram,
    pub(super) const_slots: Rc<[OnceCell<Val>]>,
    pub(super) const_index: Rc<BTreeMap<String, usize>>,
    pub(super) const_active: Rc<RefCell<Vec<bool>>>,
    pub(super) fns: Rc<BTreeMap<String, &'a FnDecl>>,
    pub(super) grammars: Rc<BTreeMap<String, &'a CoreGrammar>>,
    pub(super) machines: Rc<BTreeMap<String, &'a CoreMachine>>,
    pub(super) queries: Rc<BTreeMap<String, &'a QueryDecl>>,
    pub(super) laws: Rc<BTreeMap<String, &'a LawDecl>>,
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
    /// Deterministic fuel budget across function calls and tail-call iterations.
    pub(super) call_fuel: Rc<Cell<u64>>,
    /// Normative machine-step, call-depth and call-fuel limits shared by every leg.
    pub(super) limits: NormativeLimits,
    /// Opt-in dense semantic coverage collector (`None` during normal evaluation = zero overhead).
    pub(super) rich_cov: Option<Rc<RefCell<crate::lang::coverage::RichCoverageCollector>>>,
    /// Lazily computed local slot count per function, used to presize call frames.
    pub(super) frame_lens: Rc<RefCell<BTreeMap<String, u32>>>,
    /// First [`World::observe_grammar_fault`] stop of the running grammar operation.
    pub(super) grammar_fault: Rc<RefCell<Option<EvalFlow>>>,
}

/// Refusal of a runtime call to a `relation`, which has a meaning only in proofs.
pub(super) const RELATION_IN_EXEC: &str = "proof-only-relation-in-exec";

/// Cooperative cancellation polling stride in evaluation ticks.
pub(super) const CANCEL_CHECK_INTERVAL: u64 = 1024;

/// Refusal code emitted when evaluation is preempted via a [`CancelToken`].
pub const CANCELLED_REFUSAL: &str = "cancelled";

impl World<'_> {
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
        self.alloc_cst_node(crate::lang::cst::CstSpanNode {
            span,
            children: vec![child_nid],
            fields: BTreeMap::new(),
        })
    }

    /// Looks up positional child `idx` of `node_id`, filtering out the empty sentinel `0`.
    pub(super) fn child_node_id(&self, node_id: Option<u64>, idx: usize) -> Option<u64> {
        let nid = node_id?;
        self.cst_nodes
            .borrow()
            .get(&nid)
            .and_then(|n| n.children.get(idx).copied())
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
    /// `undef`, cancellation, or a relation call.
    /// The enclosing grammar operation returns it instead of its parse result.
    pub(super) fn observe_grammar_fault(&self, flow: EvalFlow) -> EvalFlow {
        let fault = match &flow {
            EvalFlow::Incomplete(r) => EvalFlow::Incomplete(r.clone()),
            EvalFlow::Refused(r)
                if r == RELATION_IN_EXEC
                    || r == CANCELLED_REFUSAL
                    || r.starts_with(crate::lang::val::UNDEF_REFUSAL_PREFIX) =>
            {
                EvalFlow::Refused(r.clone())
            }
            _ => return flow,
        };
        self.grammar_fault.borrow_mut().get_or_insert(fault);
        flow
    }

    /// Number of local slots a call frame of `f` needs.
    pub(super) fn frame_len(&self, f: &FnDecl) -> u32 {
        if let Some(&n) = self.frame_lens.borrow().get(f.name.as_str()) {
            return n;
        }
        let exprs = [Some(&f.body), f.requires.as_ref(), f.decreases.as_ref()];
        let n = crate::lang::val::frame_len_of(
            f.params.iter().map(|p| p.id),
            exprs.into_iter().flatten(),
        );
        self.frame_lens.borrow_mut().insert(f.name.clone(), n);
        n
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
                let coerced = coerce_type(&c.ty, v);
                let _ = self.const_slots[idx].set(coerced.clone());
                EvalFlow::Ok(coerced)
            }
            other => other,
        }
    }
}

/// Normative non-tail call depth limit ([`NormativeLimits::DEFAULT_CALL_DEPTH`]).
pub const MAX_CALL_DEPTH: usize = NormativeLimits::DEFAULT_CALL_DEPTH;

/// Normative function-call / tail-call fuel per test or top-level evaluation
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
    if program.tests.is_empty() {
        outcomes.push((String::new(), EvalOutcome::Finished(Val::Unit)));
    }
    for test in &program.tests {
        let mut world = function_world_with_limits(program, wasm_hooks, limits);
        let outcome = eval_test_in_world(test, &mut world);
        outcomes.push((test.name.clone(), outcome));
        for (total, hits) in [
            (&mut rules, &world.rule_hits),
            (&mut functions, &world.fn_hits),
            (&mut grammars, &world.grammar_hits),
        ] {
            for (key, count) in hits.borrow().iter() {
                *total.entry(key.clone()).or_default() += count;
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
    program
        .tests
        .iter()
        .map(|test| {
            let mut world = function_world_with_limits(program, &BTreeMap::new(), limits);
            (test.name.clone(), eval_test_in_world(test, &mut world))
        })
        .collect()
}

/// Evaluate the first `test` block in a sealed [`CoreProgram`] and return its outcome,
/// dynamic machine rule/step hit counts, function call hit counts, and grammar production hit counts.
#[must_use]
pub fn eval_program_with_grammar_coverage(
    program: &CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> EvalCoverageResult {
    let mut world = function_world(program, wasm_hooks);

    let Some(test) = program.tests.first() else {
        return (
            EvalOutcome::Finished(Val::Unit),
            world.rule_hits.borrow().clone(),
            world.fn_hits.borrow().clone(),
            world.grammar_hits.borrow().clone(),
        );
    };

    let outcome = eval_test_in_world(test, &mut world);
    let hits = world.rule_hits.borrow().clone();
    let fn_hits = world.fn_hits.borrow().clone();
    let grammar_hits = world.grammar_hits.borrow().clone();
    (outcome, hits, fn_hits, grammar_hits)
}

/// Evaluate each test in an independent world against the same sealed program.
#[must_use]
pub fn eval_tests_batch_with_wasm_hooks(
    program: &CoreProgram,
    tests: &[&crate::lang::core_ir::TestDecl],
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> Vec<EvalOutcome> {
    tests
        .iter()
        .map(|test| eval_test_with_limits(program, test, wasm_hooks, NormativeLimits::DEFAULT))
        .collect()
}

/// Evaluate one test in a fresh world of `program` under explicit normative `limits`.
#[must_use]
pub fn eval_test_with_limits(
    program: &CoreProgram,
    test: &crate::lang::core_ir::TestDecl,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    limits: NormativeLimits,
) -> EvalOutcome {
    eval_test_in_world(test, &mut function_world_with_limits(program, wasm_hooks, limits))
}

/// Like [`eval_test_with_limits`], also returning the rule, function and grammar production hit
/// counts of the evaluation.
#[must_use]
pub fn eval_test_with_coverage_and_limits(
    program: &CoreProgram,
    test: &crate::lang::core_ir::TestDecl,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    limits: NormativeLimits,
) -> EvalCoverageResult {
    let mut world = function_world_with_limits(program, wasm_hooks, limits);
    let outcome = eval_test_in_world(test, &mut world);
    (
        outcome,
        world.rule_hits.take(),
        world.fn_hits.take(),
        world.grammar_hits.take(),
    )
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

fn eval_test_in_world(test: &crate::lang::core_ir::TestDecl, world: &mut World<'_>) -> EvalOutcome {
    world.mode = 2;
    let mut env = Env::new();
    let result = match eval_hook_binds(&test.hook_binds, world, &mut env) {
        Ok(hooks) => {
            world.hooks = HookScope::root(hooks);
            kayo_par::with_worker_stack(|| eval_expr(&test.body, world, &mut env))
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
    let world = function_world(program, wasm_hooks);

    let Some(&func) = world.fns.get(fn_name) else {
        return (
            EvalOutcome::Refused(format!("unknown-entry-fn:{fn_name}")),
            world.rule_hits.borrow().clone(),
            world.fn_hits.borrow().clone(),
        );
    };
    let outcome = outcome_at(Boundary::Fn, eval_call_fn(func, args, &Env::new(), &world));
    (
        outcome,
        world.rule_hits.borrow().clone(),
        world.fn_hits.borrow().clone(),
    )
}

pub(super) fn with_mode<'a>(w: &World<'a>, mode: u8) -> World<'a> {
    World {
        program: w.program,
        const_slots: Rc::clone(&w.const_slots),
        const_index: Rc::clone(&w.const_index),
        const_active: Rc::clone(&w.const_active),
        fns: Rc::clone(&w.fns),
        grammars: Rc::clone(&w.grammars),
        machines: Rc::clone(&w.machines),
        queries: Rc::clone(&w.queries),
        laws: Rc::clone(&w.laws),
        hooks: Rc::clone(&w.hooks),
        wasm_hooks: Rc::clone(&w.wasm_hooks),
        mode,
        rule_hits: Rc::clone(&w.rule_hits),
        fn_hits: Rc::clone(&w.fn_hits),
        grammar_hits: Rc::clone(&w.grammar_hits),
        lr_tables: Rc::clone(&w.lr_tables),
        cst_nodes: Rc::clone(&w.cst_nodes),
        next_cst_id: Rc::clone(&w.next_cst_id),
        last_node_id: Rc::clone(&w.last_node_id),
        origin_stack: Rc::clone(&w.origin_stack),
        cancel: w.cancel.clone(),
        cancel_ticks: Rc::clone(&w.cancel_ticks),
        call_depth: Rc::clone(&w.call_depth),
        call_fuel: Rc::clone(&w.call_fuel),
        limits: w.limits,
        rich_cov: w.rich_cov.as_ref().map(Rc::clone),
        frame_lens: Rc::clone(&w.frame_lens),
        grammar_fault: Rc::clone(&w.grammar_fault),
    }
}

pub(super) fn with_hooks<'a>(w: &World<'a>, extra: Vec<HookEntry>) -> World<'a> {
    World {
        program: w.program,
        const_slots: Rc::clone(&w.const_slots),
        const_index: Rc::clone(&w.const_index),
        const_active: Rc::clone(&w.const_active),
        fns: Rc::clone(&w.fns),
        grammars: Rc::clone(&w.grammars),
        machines: Rc::clone(&w.machines),
        queries: Rc::clone(&w.queries),
        laws: Rc::clone(&w.laws),
        hooks: HookScope::nested(extra, &w.hooks),
        wasm_hooks: Rc::clone(&w.wasm_hooks),
        mode: w.mode,
        rule_hits: Rc::clone(&w.rule_hits),
        fn_hits: Rc::clone(&w.fn_hits),
        grammar_hits: Rc::clone(&w.grammar_hits),
        lr_tables: Rc::clone(&w.lr_tables),
        cst_nodes: Rc::clone(&w.cst_nodes),
        next_cst_id: Rc::clone(&w.next_cst_id),
        last_node_id: Rc::clone(&w.last_node_id),
        origin_stack: Rc::clone(&w.origin_stack),
        cancel: w.cancel.clone(),
        cancel_ticks: Rc::clone(&w.cancel_ticks),
        call_depth: Rc::clone(&w.call_depth),
        call_fuel: Rc::clone(&w.call_fuel),
        limits: w.limits,
        rich_cov: w.rich_cov.as_ref().map(Rc::clone),
        frame_lens: Rc::clone(&w.frame_lens),
        grammar_fault: Rc::clone(&w.grammar_fault),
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
    let const_slots: Rc<[OnceCell<Val>]> = (0..program.consts.len())
        .map(|_| OnceCell::new())
        .collect::<Vec<_>>()
        .into();
    let const_index: Rc<BTreeMap<String, usize>> = Rc::new(
        program
            .consts
            .iter()
            .enumerate()
            .map(|(i, c)| (c.name.clone(), i))
            .collect(),
    );
    World {
        program,
        const_slots,
        const_index,
        const_active: Rc::new(RefCell::new(vec![false; program.consts.len()])),
        fns: Rc::new(program.fns.iter().map(|f| (f.name.clone(), f)).collect()),
        grammars: Rc::new(
            program
                .grammars
                .iter()
                .map(|g| (g.name.clone(), g))
                .collect(),
        ),
        machines: Rc::new(
            program
                .machines
                .iter()
                .map(|m| (m.name.clone(), m))
                .collect(),
        ),
        queries: Rc::new(
            program
                .queries
                .iter()
                .map(|q| (q.name.clone(), q))
                .collect(),
        ),
        laws: Rc::new(program.laws.iter().map(|l| (l.name.clone(), l)).collect()),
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
        rich_cov: None,
        frame_lens: Rc::new(RefCell::new(BTreeMap::new())),
        grammar_fault: Rc::new(RefCell::new(None)),
    }
}

/// Evaluate a single [`crate::lang::core_ir::TestDecl`] against a pinned `base_program` using
/// a prebuilt `Arc<CoverageSchema>` (no World-1 cloning and no `CoverageSchema` rebuild per
/// corpus vector).
///
/// When `schema` was built for a program with a different coverage site layout,
/// a schema for `base_program` is built instead,
/// so dense site IDs never attribute hits to another program's branches.
#[must_use]
pub fn eval_test_with_shared_schema(
    base_program: &CoreProgram,
    test: &crate::lang::core_ir::TestDecl,
    schema: &Arc<crate::lang::coverage::CoverageSchema>,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> (EvalOutcome, crate::lang::coverage::RichCaseCoverage) {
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
    test: &crate::lang::core_ir::TestDecl,
    schema: &Arc<crate::lang::coverage::CoverageSchema>,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
    limits: NormativeLimits,
) -> (EvalOutcome, crate::lang::coverage::RichCaseCoverage) {
    let schema = if schema.matches_program(base_program) {
        Arc::clone(schema)
    } else {
        Arc::new(crate::lang::coverage::CoverageSchema::from_program(base_program))
    };
    let collector = Rc::new(RefCell::new(
        crate::lang::coverage::RichCoverageCollector::from_shared(schema),
    ));
    let mut world = function_world_with_limits(base_program, wasm_hooks, limits);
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
/// [`crate::lang::coverage::RichCaseCoverage`] collection (depth-1 + depth-2).
#[must_use]
pub fn eval_program_with_rich_coverage(
    program: &CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> (EvalOutcome, crate::lang::coverage::RichCaseCoverage) {
    let schema = Arc::new(crate::lang::coverage::CoverageSchema::from_program(program));
    let Some(test) = program.tests.first() else {
        return (
            EvalOutcome::Finished(Val::Unit),
            crate::lang::coverage::RichCaseCoverage::default(),
        );
    };
    eval_test_with_shared_schema(program, test, &schema, wasm_hooks)
}

/// Evaluate ALL `test` blocks in a sealed [`CoreProgram`] reusing ONE `CoverageSchema` and
/// returning the merged [`crate::lang::coverage::RichCaseCoverage`].
#[must_use]
pub fn eval_program_all_tests_with_rich_coverage(
    program: &CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> crate::lang::coverage::RichCaseCoverage {
    let schema = Arc::new(crate::lang::coverage::CoverageSchema::from_program(program));
    let mut merged = crate::lang::coverage::RichCaseCoverage::default();
    for test in &program.tests {
        let (_, cov) = eval_test_with_shared_schema(program, test, &schema, wasm_hooks);
        merged.merge(&cov);
    }
    merged
}

/// Evaluate a named World-1 function `fn_name(args...)` with dense opt-in
/// [`crate::lang::coverage::RichCaseCoverage`] collection.
#[must_use]
pub fn eval_fn_with_rich_coverage(
    program: &CoreProgram,
    fn_name: &str,
    args: Vec<Val>,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> (EvalOutcome, crate::lang::coverage::RichCaseCoverage) {
    let schema = crate::lang::coverage::CoverageSchema::from_program(program);
    let collector = Rc::new(RefCell::new(
        crate::lang::coverage::RichCoverageCollector::new(schema),
    ));
    let mut world = function_world(program, wasm_hooks);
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
    let mut world = function_world(program, wasm_hooks);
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
    program.tests.first().map_or(EvalOutcome::Finished(Val::Unit), |test| {
        let mut world =
            function_world_with_limits(program, wasm_hooks, limits).with_cancel_token(cancel, expected_gen);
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
    let world = function_world_with_limits(program, wasm_hooks, limits)
        .with_cancel_token(cancel, expected_gen);
    let Some(&func) = world.fns.get(fn_name) else {
        return EvalOutcome::Refused(format!("unknown-entry-fn:{fn_name}"));
    };
    outcome_at(Boundary::Fn, eval_call_fn(func, args, &Env::new(), &world))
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
    let mut world = function_world_with_limits(program, wasm_hooks, limits)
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
        qenv.insert(p.id, coerce_type(&p.ty, v));
    }
    match kayo_par::with_worker_stack(|| eval_expr(&q.body, world, &mut qenv)) {
        EvalFlow::Ok(v) => EvalOutcome::Finished(coerce_type(&q.ret_ty, v)),
        flow => outcome_at(Boundary::Query, flow),
    }
}

fn initialize_constants(world: &World<'_>) -> Result<(), String> {
    for c in &world.program.consts {
        match world.resolve_const(&c.name) {
            EvalFlow::Ok(_) => {}
            EvalFlow::Refused(reason) => {
                return Err(format!("cannot initialize {} ({reason})", c.name));
            }
            _ => return Err(format!("cannot initialize {}", c.name)),
        }
    }
    Ok(())
}

#[doc(hidden)]
pub fn check_constants(program: &CoreProgram) -> Result<(), String> {
    initialize_constants(&function_world(program, &BTreeMap::new()))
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
}

