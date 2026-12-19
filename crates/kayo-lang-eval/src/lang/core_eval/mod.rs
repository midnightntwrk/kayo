#![forbid(unsafe_code)]
//! Reference Core-IR evaluator (`core_eval`) for differential oracle verification against the
//! self-hosted `kayo-lang` specification (`semantics/kayo-lang/spec/kayo.toml`).

mod expr;
mod grammar;
mod grammar_ddg;
mod machine;
mod pattern;
mod stdlib;
mod wasm_hooks;

#[doc(hidden)]
pub use wasm_hooks::{component_val_to_val, val_to_component_val};

use crate::lang::core_ir::{CoreGrammar, CoreMachine, CoreProgram, IntWidth};
use crate::lang::core_ir::{FnDecl, HookBind, LawDecl, QueryDecl};
use crate::lang::grammar_lr::LrTable;
pub use crate::lang::val::{
    EvalOutcome, HookRuntime, Val, cmp_val_decl_order, mask_width, ordered_entries,
    ordered_set_elements,
};
use crate::lang::val::{Env, EvalFlow};
use expr::{eval_call_fn, eval_expr};
use kayo_hooks::WasmHookRuntime;
use std::cell::{Cell, RefCell};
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

pub(super) struct World<'a> {
    pub(super) program: &'a CoreProgram,
    pub(super) consts: BTreeMap<String, Val>,
    pub(super) fns: BTreeMap<String, &'a FnDecl>,
    pub(super) grammars: BTreeMap<String, &'a CoreGrammar>,
    pub(super) machines: BTreeMap<String, &'a CoreMachine>,
    pub(super) queries: BTreeMap<String, &'a QueryDecl>,
    pub(super) laws: BTreeMap<String, &'a LawDecl>,
    pub(super) hooks: Vec<HookEntry>,
    pub(super) wasm_hooks: BTreeMap<String, Arc<WasmHookRuntime>>,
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
    /// Active function call recursion depth guard (prevents native stack overflow on non-terminating mutants).
    pub(super) call_depth: Rc<Cell<u32>>,
    /// Opt-in dense semantic coverage collector (`None` during normal evaluation = zero overhead).
    pub(super) rich_cov: Option<Rc<RefCell<crate::lang::coverage::RichCoverageCollector>>>,
}

/// Host stack-safety guard on nested function call depth in `core_eval` (yields `Incomplete`,
/// never a semantic `Refused`).
pub(super) const MAX_CALL_DEPTH: u32 = 512;

pub(super) struct CallDepthGuard(pub(super) Rc<Cell<u32>>);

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

/// Evaluate every `test` block in a sealed [`CoreProgram`] (sharing constants and LR(1) tables
/// once) and return `(per_test_outcomes, rule_hits, fn_hits, grammar_hits)`.
#[must_use]
#[expect(
    clippy::too_many_lines,
    reason = "evaluates consts once and executes every test block with coverage tracking"
)]
pub fn eval_program_all_tests_with_grammar_coverage(
    program: &CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> EvalAllCoverageResult {
    let mut world = World {
        program,
        consts: BTreeMap::new(),
        fns: program.fns.iter().map(|f| (f.name.clone(), f)).collect(),
        grammars: program
            .grammars
            .iter()
            .map(|g| (g.name.clone(), g))
            .collect(),
        machines: program
            .machines
            .iter()
            .map(|m| (m.name.clone(), m))
            .collect(),
        queries: program
            .queries
            .iter()
            .map(|q| (q.name.clone(), q))
            .collect(),
        laws: program.laws.iter().map(|l| (l.name.clone(), l)).collect(),
        hooks: Vec::new(),
        wasm_hooks: wasm_hooks.clone(),
        mode: 0,
        rule_hits: Rc::new(RefCell::new(BTreeMap::new())),
        fn_hits: Rc::new(RefCell::new(BTreeMap::new())),
        grammar_hits: Rc::new(RefCell::new(BTreeMap::new())),
        lr_tables: Rc::new(RefCell::new(BTreeMap::new())),
        cst_nodes: Rc::new(RefCell::new(BTreeMap::new())),
        next_cst_id: Rc::new(Cell::new(1)),
        last_node_id: Rc::new(Cell::new(None)),
        call_depth: Rc::new(Cell::new(0)),
        rich_cov: None,
    };

    for c in &program.consts {
        match eval_expr(&c.value, &world, &Env::new()) {
            EvalFlow::Ok(v) => {
                world.consts.insert(c.name.clone(), coerce_type(&c.ty, v));
            }
            EvalFlow::Refused(r) => {
                let outcomes = if program.tests.is_empty() {
                    vec![(String::new(), EvalOutcome::Refused(r))]
                } else {
                    program
                        .tests
                        .iter()
                        .map(|t| (t.name.clone(), EvalOutcome::Refused(r.clone())))
                        .collect()
                };
                return (
                    outcomes,
                    world.rule_hits.borrow().clone(),
                    world.fn_hits.borrow().clone(),
                    world.grammar_hits.borrow().clone(),
                );
            }
            EvalFlow::Incomplete(reason) => {
                let outcomes = if program.tests.is_empty() {
                    vec![(String::new(), EvalOutcome::Incomplete { reason })]
                } else {
                    program
                        .tests
                        .iter()
                        .map(|t| {
                            (
                                t.name.clone(),
                                EvalOutcome::Incomplete {
                                    reason: reason.clone(),
                                },
                            )
                        })
                        .collect()
                };
                return (
                    outcomes,
                    world.rule_hits.borrow().clone(),
                    world.fn_hits.borrow().clone(),
                    world.grammar_hits.borrow().clone(),
                );
            }
            EvalFlow::PropNone => {
                let outcomes = if program.tests.is_empty() {
                    vec![(String::new(), EvalOutcome::Finished(Val::None))]
                } else {
                    program
                        .tests
                        .iter()
                        .map(|t| (t.name.clone(), EvalOutcome::Finished(Val::None)))
                        .collect()
                };
                return (
                    outcomes,
                    world.rule_hits.borrow().clone(),
                    world.fn_hits.borrow().clone(),
                    world.grammar_hits.borrow().clone(),
                );
            }
            EvalFlow::PropErr(e) => {
                let outcomes = if program.tests.is_empty() {
                    vec![(String::new(), EvalOutcome::Finished(Val::Err(Box::new(e))))]
                } else {
                    program
                        .tests
                        .iter()
                        .map(|t| {
                            (
                                t.name.clone(),
                                EvalOutcome::Finished(Val::Err(Box::new(e.clone()))),
                            )
                        })
                        .collect()
                };
                return (
                    outcomes,
                    world.rule_hits.borrow().clone(),
                    world.fn_hits.borrow().clone(),
                    world.grammar_hits.borrow().clone(),
                );
            }
        }
    }

    if program.tests.is_empty() {
        return (
            vec![(String::new(), EvalOutcome::Finished(Val::Unit))],
            world.rule_hits.borrow().clone(),
            world.fn_hits.borrow().clone(),
            world.grammar_hits.borrow().clone(),
        );
    }

    world.mode = 2;
    let mut outcomes = Vec::with_capacity(program.tests.len());
    for test in &program.tests {
        let hooks = match eval_hook_binds(&test.hook_binds, &world, &Env::new()) {
            Ok(h) => h,
            Err(r) => {
                outcomes.push((test.name.clone(), EvalOutcome::Refused(r)));
                continue;
            }
        };
        world.hooks = hooks;
        let outcome = match eval_expr(&test.body, &world, &Env::new()) {
            EvalFlow::Ok(v) => EvalOutcome::Finished(v),
            EvalFlow::Refused(r) => EvalOutcome::Refused(r),
            EvalFlow::Incomplete(reason) => EvalOutcome::Incomplete { reason },
            EvalFlow::PropNone => EvalOutcome::Finished(Val::None),
            EvalFlow::PropErr(e) => EvalOutcome::Finished(Val::Err(Box::new(e))),
        };
        outcomes.push((test.name.clone(), outcome));
    }
    let hits = world.rule_hits.borrow().clone();
    let fn_hits = world.fn_hits.borrow().clone();
    let grammar_hits = world.grammar_hits.borrow().clone();
    (outcomes, hits, fn_hits, grammar_hits)
}

/// Evaluate every `test` block in a sealed [`CoreProgram`] and return `(test_name, outcome)` in
/// declaration order.
#[must_use]
pub fn eval_program_all_tests(program: &CoreProgram) -> Vec<(String, EvalOutcome)> {
    eval_program_all_tests_with_grammar_coverage(program, &BTreeMap::new()).0
}

/// Evaluate the first `test` block in a sealed [`CoreProgram`] and return its outcome,
/// dynamic machine rule/step hit counts, function call hit counts, and grammar production hit counts.
#[must_use]
#[expect(clippy::too_many_lines, reason = "evaluates consts once and runs first test with full coverage")]
pub fn eval_program_with_grammar_coverage(
    program: &CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> EvalCoverageResult {
    let mut world = World {
        program,
        consts: BTreeMap::new(),
        fns: program.fns.iter().map(|f| (f.name.clone(), f)).collect(),
        grammars: program
            .grammars
            .iter()
            .map(|g| (g.name.clone(), g))
            .collect(),
        machines: program
            .machines
            .iter()
            .map(|m| (m.name.clone(), m))
            .collect(),
        queries: program
            .queries
            .iter()
            .map(|q| (q.name.clone(), q))
            .collect(),
        laws: program.laws.iter().map(|l| (l.name.clone(), l)).collect(),
        hooks: Vec::new(),
        wasm_hooks: wasm_hooks.clone(),
        mode: 0,
        rule_hits: Rc::new(RefCell::new(BTreeMap::new())),
        fn_hits: Rc::new(RefCell::new(BTreeMap::new())),
        grammar_hits: Rc::new(RefCell::new(BTreeMap::new())),
        lr_tables: Rc::new(RefCell::new(BTreeMap::new())),
        cst_nodes: Rc::new(RefCell::new(BTreeMap::new())),
        next_cst_id: Rc::new(Cell::new(1)),
        last_node_id: Rc::new(Cell::new(None)),
        call_depth: Rc::new(Cell::new(0)),
        rich_cov: None,
    };

    for c in &program.consts {
        match eval_expr(&c.value, &world, &Env::new()) {
            EvalFlow::Ok(v) => {
                world.consts.insert(c.name.clone(), coerce_type(&c.ty, v));
            }
            EvalFlow::Refused(r) => {
                return (
                    EvalOutcome::Refused(r),
                    world.rule_hits.borrow().clone(),
                    world.fn_hits.borrow().clone(),
                    world.grammar_hits.borrow().clone(),
                );
            }
            EvalFlow::Incomplete(reason) => {
                return (
                    EvalOutcome::Incomplete { reason },
                    world.rule_hits.borrow().clone(),
                    world.fn_hits.borrow().clone(),
                    world.grammar_hits.borrow().clone(),
                );
            }
            EvalFlow::PropNone => {
                return (
                    EvalOutcome::Finished(Val::None),
                    world.rule_hits.borrow().clone(),
                    world.fn_hits.borrow().clone(),
                    world.grammar_hits.borrow().clone(),
                );
            }
            EvalFlow::PropErr(e) => {
                return (
                    EvalOutcome::Finished(Val::Err(Box::new(e))),
                    world.rule_hits.borrow().clone(),
                    world.fn_hits.borrow().clone(),
                    world.grammar_hits.borrow().clone(),
                );
            }
        }
    }

    let Some(test) = program.tests.first() else {
        return (
            EvalOutcome::Finished(Val::Unit),
            world.rule_hits.borrow().clone(),
            world.fn_hits.borrow().clone(),
            world.grammar_hits.borrow().clone(),
        );
    };

    world.mode = 2;
    let hooks = match eval_hook_binds(&test.hook_binds, &world, &Env::new()) {
        Ok(h) => h,
        Err(r) => {
            return (
                EvalOutcome::Refused(r),
                world.rule_hits.borrow().clone(),
                world.fn_hits.borrow().clone(),
                world.grammar_hits.borrow().clone(),
            );
        }
    };
    world.hooks = hooks;

    let outcome = match eval_expr(&test.body, &world, &Env::new()) {
        EvalFlow::Ok(v) => EvalOutcome::Finished(v),
        EvalFlow::Refused(r) => EvalOutcome::Refused(r),
        EvalFlow::Incomplete(reason) => EvalOutcome::Incomplete { reason },
        EvalFlow::PropNone => EvalOutcome::Finished(Val::None),
        EvalFlow::PropErr(e) => EvalOutcome::Finished(Val::Err(Box::new(e))),
    };
    let hits = world.rule_hits.borrow().clone();
    let fn_hits = world.fn_hits.borrow().clone();
    let grammar_hits = world.grammar_hits.borrow().clone();
    (outcome, hits, fn_hits, grammar_hits)
}

/// Evaluate a batch of `TestDecl`s against a single sealed [`CoreProgram`], building `World`,
/// evaluating constants, and caching LR(1) parser tables ONCE across all tests (zero
/// `CoreProgram::clone()` overhead).
#[must_use]
pub fn eval_tests_batch_with_wasm_hooks(
    program: &CoreProgram,
    tests: &[&crate::lang::core_ir::TestDecl],
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> Vec<EvalOutcome> {
    let mut world = World {
        program,
        consts: BTreeMap::new(),
        fns: program.fns.iter().map(|f| (f.name.clone(), f)).collect(),
        grammars: program
            .grammars
            .iter()
            .map(|g| (g.name.clone(), g))
            .collect(),
        machines: program
            .machines
            .iter()
            .map(|m| (m.name.clone(), m))
            .collect(),
        queries: program
            .queries
            .iter()
            .map(|q| (q.name.clone(), q))
            .collect(),
        laws: program.laws.iter().map(|l| (l.name.clone(), l)).collect(),
        hooks: Vec::new(),
        wasm_hooks: wasm_hooks.clone(),
        mode: 0,
        rule_hits: Rc::new(RefCell::new(BTreeMap::new())),
        fn_hits: Rc::new(RefCell::new(BTreeMap::new())),
        grammar_hits: Rc::new(RefCell::new(BTreeMap::new())),
        lr_tables: Rc::new(RefCell::new(BTreeMap::new())),
        cst_nodes: Rc::new(RefCell::new(BTreeMap::new())),
        next_cst_id: Rc::new(Cell::new(1)),
        last_node_id: Rc::new(Cell::new(None)),
        call_depth: Rc::new(Cell::new(0)),
        rich_cov: None,
    };

    for c in &program.consts {
        match eval_expr(&c.value, &world, &Env::new()) {
            EvalFlow::Ok(v) => {
                world.consts.insert(c.name.clone(), coerce_type(&c.ty, v));
            }
            EvalFlow::Refused(r) => return vec![EvalOutcome::Refused(r); tests.len()],
            EvalFlow::Incomplete(reason) => {
                return vec![EvalOutcome::Incomplete { reason }; tests.len()];
            }
            EvalFlow::PropNone => return vec![EvalOutcome::Finished(Val::None); tests.len()],
            EvalFlow::PropErr(e) => {
                return vec![EvalOutcome::Finished(Val::Err(Box::new(e))); tests.len()];
            }
        }
    }

    world.mode = 2;
    let mut out = Vec::with_capacity(tests.len());
    for test in tests {
        world.call_depth.set(0);
        world.hooks = match eval_hook_binds(&test.hook_binds, &world, &Env::new()) {
            Ok(h) => h,
            Err(r) => {
                out.push(EvalOutcome::Refused(r));
                continue;
            }
        };
        let res = match eval_expr(&test.body, &world, &Env::new()) {
            EvalFlow::Ok(v) => EvalOutcome::Finished(v),
            EvalFlow::Refused(r) => EvalOutcome::Refused(r),
            EvalFlow::Incomplete(reason) => EvalOutcome::Incomplete { reason },
            EvalFlow::PropNone => EvalOutcome::Finished(Val::None),
            EvalFlow::PropErr(e) => EvalOutcome::Finished(Val::Err(Box::new(e))),
        };
        out.push(res);
    }
    out
}

pub(super) fn eval_hook_binds(
    binds: &[HookBind],
    w: &World<'_>,
    env: &Env,
) -> Result<Vec<HookEntry>, String> {
    let mut out = Vec::new();
    for b in binds {
        let mut args = Vec::with_capacity(b.args.len());
        for a in &b.args {
            match eval_expr(a, w, env) {
                EvalFlow::Ok(v) => args.push(v),
                EvalFlow::Refused(r) => return Err(r),
                _ => return Err("hook-arg-error".to_owned()),
            }
        }
        let res = match eval_expr(&b.result, w, env) {
            EvalFlow::Ok(v) => v,
            EvalFlow::Refused(r) => return Err(r),
            _ => return Err("hook-res-error".to_owned()),
        };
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
    let mut world = function_world(program, wasm_hooks);

    for c in &program.consts {
        match eval_expr(&c.value, &world, &Env::new()) {
            EvalFlow::Ok(v) => {
                world.consts.insert(c.name.clone(), coerce_type(&c.ty, v));
            }
            EvalFlow::Refused(r) => {
                return (
                    EvalOutcome::Refused(r),
                    world.rule_hits.borrow().clone(),
                    world.fn_hits.borrow().clone(),
                );
            }
            EvalFlow::Incomplete(reason) => {
                return (
                    EvalOutcome::Incomplete { reason },
                    world.rule_hits.borrow().clone(),
                    world.fn_hits.borrow().clone(),
                );
            }
            EvalFlow::PropNone => {
                return (
                    EvalOutcome::Finished(Val::None),
                    world.rule_hits.borrow().clone(),
                    world.fn_hits.borrow().clone(),
                );
            }
            EvalFlow::PropErr(e) => {
                return (
                    EvalOutcome::Finished(Val::Err(Box::new(e))),
                    world.rule_hits.borrow().clone(),
                    world.fn_hits.borrow().clone(),
                );
            }
        }
    }

    let Some(&func) = world.fns.get(fn_name) else {
        return (
            EvalOutcome::Refused(format!("unknown-entry-fn:{fn_name}")),
            world.rule_hits.borrow().clone(),
            world.fn_hits.borrow().clone(),
        );
    };
    *world
        .fn_hits
        .borrow_mut()
        .entry(fn_name.to_owned())
        .or_default() += 1;
    let outcome = match eval_call_fn(func, args, &Env::new(), &world) {
        EvalFlow::Ok(v) => EvalOutcome::Finished(v),
        EvalFlow::Refused(r) => EvalOutcome::Refused(r),
        EvalFlow::Incomplete(reason) => EvalOutcome::Incomplete { reason },
        EvalFlow::PropNone => EvalOutcome::Finished(Val::None),
        EvalFlow::PropErr(e) => EvalOutcome::Finished(Val::Err(Box::new(e))),
    };
    (
        outcome,
        world.rule_hits.borrow().clone(),
        world.fn_hits.borrow().clone(),
    )
}

pub(super) fn with_mode<'a>(w: &World<'a>, mode: u8) -> World<'a> {
    World {
        program: w.program,
        consts: w.consts.clone(),
        fns: w.fns.clone(),
        grammars: w.grammars.clone(),
        machines: w.machines.clone(),
        queries: w.queries.clone(),
        laws: w.laws.clone(),
        hooks: w.hooks.clone(),
        wasm_hooks: w.wasm_hooks.clone(),
        mode,
        rule_hits: Rc::clone(&w.rule_hits),
        fn_hits: Rc::clone(&w.fn_hits),
        grammar_hits: Rc::clone(&w.grammar_hits),
        lr_tables: Rc::clone(&w.lr_tables),
        cst_nodes: Rc::clone(&w.cst_nodes),
        next_cst_id: Rc::clone(&w.next_cst_id),
        last_node_id: Rc::clone(&w.last_node_id),
        call_depth: Rc::clone(&w.call_depth),
        rich_cov: w.rich_cov.as_ref().map(Rc::clone),
    }
}

pub(super) fn with_hooks<'a>(w: &World<'a>, mut extra: Vec<HookEntry>) -> World<'a> {
    extra.extend(w.hooks.iter().cloned());
    World {
        program: w.program,
        consts: w.consts.clone(),
        fns: w.fns.clone(),
        grammars: w.grammars.clone(),
        machines: w.machines.clone(),
        queries: w.queries.clone(),
        laws: w.laws.clone(),
        hooks: extra,
        wasm_hooks: w.wasm_hooks.clone(),
        mode: w.mode,
        rule_hits: Rc::clone(&w.rule_hits),
        fn_hits: Rc::clone(&w.fn_hits),
        grammar_hits: Rc::clone(&w.grammar_hits),
        lr_tables: Rc::clone(&w.lr_tables),
        cst_nodes: Rc::clone(&w.cst_nodes),
        next_cst_id: Rc::clone(&w.next_cst_id),
        last_node_id: Rc::clone(&w.last_node_id),
        call_depth: Rc::clone(&w.call_depth),
        rich_cov: w.rich_cov.as_ref().map(Rc::clone),
    }
}

fn function_world<'a>(
    program: &'a CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> World<'a> {
    World {
        program,
        consts: BTreeMap::new(),
        fns: program.fns.iter().map(|f| (f.name.clone(), f)).collect(),
        grammars: program
            .grammars
            .iter()
            .map(|g| (g.name.clone(), g))
            .collect(),
        machines: program
            .machines
            .iter()
            .map(|m| (m.name.clone(), m))
            .collect(),
        queries: program
            .queries
            .iter()
            .map(|q| (q.name.clone(), q))
            .collect(),
        laws: program.laws.iter().map(|l| (l.name.clone(), l)).collect(),
        hooks: Vec::new(),
        wasm_hooks: wasm_hooks.clone(),
        mode: 0,
        rule_hits: Rc::new(RefCell::new(BTreeMap::new())),
        fn_hits: Rc::new(RefCell::new(BTreeMap::new())),
        grammar_hits: Rc::new(RefCell::new(BTreeMap::new())),
        lr_tables: Rc::new(RefCell::new(BTreeMap::new())),
        cst_nodes: Rc::new(RefCell::new(BTreeMap::new())),
        next_cst_id: Rc::new(Cell::new(1)),
        last_node_id: Rc::new(Cell::new(None)),
        call_depth: Rc::new(Cell::new(0)),
        rich_cov: None,
    }
}

/// Evaluate the first `test` block in a sealed [`CoreProgram`] with dense opt-in
/// [`crate::lang::coverage::RichCaseCoverage`] collection (depth-1 + depth-2).
#[must_use]
pub fn eval_program_with_rich_coverage(
    program: &CoreProgram,
    wasm_hooks: &BTreeMap<String, Arc<WasmHookRuntime>>,
) -> (EvalOutcome, crate::lang::coverage::RichCaseCoverage) {
    let schema = crate::lang::coverage::CoverageSchema::from_program(program);
    let collector = Rc::new(RefCell::new(
        crate::lang::coverage::RichCoverageCollector::new(schema),
    ));
    let mut world = function_world(program, wasm_hooks);
    world.rich_cov = Some(Rc::clone(&collector));
    for c in &program.consts {
        match eval_expr(&c.value, &world, &Env::new()) {
            EvalFlow::Ok(v) => {
                world.consts.insert(c.name.clone(), coerce_type(&c.ty, v));
            }
            EvalFlow::Refused(r) => {
                let cov = collector.borrow().into_summary();
                return (EvalOutcome::Refused(r), cov);
            }
            EvalFlow::Incomplete(reason) => {
                let cov = collector.borrow().into_summary();
                return (EvalOutcome::Incomplete { reason }, cov);
            }
            EvalFlow::PropNone => {
                let cov = collector.borrow().into_summary();
                return (EvalOutcome::Finished(Val::None), cov);
            }
            EvalFlow::PropErr(e) => {
                let cov = collector.borrow().into_summary();
                return (EvalOutcome::Finished(Val::Err(Box::new(e))), cov);
            }
        }
    }
    let Some(test) = program.tests.first() else {
        let cov = collector.borrow().into_summary();
        return (EvalOutcome::Finished(Val::Unit), cov);
    };
    world.mode = 2;
    let hooks = match eval_hook_binds(&test.hook_binds, &world, &Env::new()) {
        Ok(h) => h,
        Err(r) => {
            let cov = collector.borrow().into_summary();
            return (EvalOutcome::Refused(r), cov);
        }
    };
    world.hooks = hooks;
    let outcome = match eval_expr(&test.body, &world, &Env::new()) {
        EvalFlow::Ok(v) => EvalOutcome::Finished(v),
        EvalFlow::Refused(r) => EvalOutcome::Refused(r),
        EvalFlow::Incomplete(reason) => EvalOutcome::Incomplete { reason },
        EvalFlow::PropNone => EvalOutcome::Finished(Val::None),
        EvalFlow::PropErr(e) => EvalOutcome::Finished(Val::Err(Box::new(e))),
    };
    let mut cov = collector.borrow().into_summary();
    for (k, v) in world.grammar_hits.borrow().iter() {
        cov.grammar_label_hits
            .insert(k.clone(), u32::try_from(*v).unwrap_or(u32::MAX));
    }
    (outcome, cov)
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
    for c in &program.consts {
        match eval_expr(&c.value, &world, &Env::new()) {
            EvalFlow::Ok(v) => {
                world.consts.insert(c.name.clone(), coerce_type(&c.ty, v));
            }
            EvalFlow::Refused(r) => {
                let cov = collector.borrow().into_summary();
                return (EvalOutcome::Refused(r), cov);
            }
            EvalFlow::Incomplete(reason) => {
                let cov = collector.borrow().into_summary();
                return (EvalOutcome::Incomplete { reason }, cov);
            }
            EvalFlow::PropNone => {
                let cov = collector.borrow().into_summary();
                return (EvalOutcome::Finished(Val::None), cov);
            }
            EvalFlow::PropErr(e) => {
                let cov = collector.borrow().into_summary();
                return (EvalOutcome::Finished(Val::Err(Box::new(e))), cov);
            }
        }
    }
    let Some(&func) = world.fns.get(fn_name) else {
        let cov = collector.borrow().into_summary();
        return (EvalOutcome::Refused(format!("unknown-entry-fn:{fn_name}")), cov);
    };
    *world
        .fn_hits
        .borrow_mut()
        .entry(fn_name.to_owned())
        .or_default() += 1;
    let outcome = match eval_call_fn(func, args, &Env::new(), &world) {
        EvalFlow::Ok(v) => EvalOutcome::Finished(v),
        EvalFlow::Refused(r) => EvalOutcome::Refused(r),
        EvalFlow::Incomplete(reason) => EvalOutcome::Incomplete { reason },
        EvalFlow::PropNone => EvalOutcome::Finished(Val::None),
        EvalFlow::PropErr(e) => EvalOutcome::Finished(Val::Err(Box::new(e))),
    };
    let cov = collector.borrow().into_summary();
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
    if let Err(reason) = initialize_constants(&mut world) {
        return EvalOutcome::Refused(reason);
    }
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
    match eval_expr(&q.body, &world, &qenv) {
        EvalFlow::Ok(v) => EvalOutcome::Finished(coerce_type(&q.ret_ty, v)),
        EvalFlow::Refused(r) => EvalOutcome::Refused(r),
        EvalFlow::Incomplete(reason) => EvalOutcome::Incomplete { reason },
        EvalFlow::PropNone => EvalOutcome::Finished(Val::None),
        EvalFlow::PropErr(e) => EvalOutcome::Finished(Val::Err(Box::new(e))),
    }
}

fn initialize_constants(world: &mut World<'_>) -> Result<(), String> {
    for c in &world.program.consts {
        let v = match eval_expr(&c.value, world, &Env::new()) {
            EvalFlow::Ok(v) => v,
            EvalFlow::Refused(reason) => {
                return Err(format!("cannot initialize {} ({reason})", c.name));
            }
            _ => return Err(format!("cannot initialize {}", c.name)),
        };
        world.consts.insert(c.name.clone(), coerce_type(&c.ty, v));
    }
    Ok(())
}

#[doc(hidden)]
pub fn check_constants(program: &CoreProgram) -> Result<(), String> {
    initialize_constants(&mut function_world(program, &BTreeMap::new()))
}

#[doc(hidden)]
pub fn grammar_roundtrip(
    program: &CoreProgram,
    g: &CoreGrammar,
    source: &str,
) -> Result<(), String> {
    let mut world = function_world(program, &BTreeMap::new());
    initialize_constants(&mut world)?;
    let Val::Some(ast) = grammar::grammar_parse_str(g, source, &world) else {
        return Err("AST parse refused".into());
    };
    let text = if g.is_data_dependent() {
        grammar_ddg::unparse_ddg_str(g, &ast, &world)
    } else {
        crate::lang::cst::unparse_ast(g, &ast)
    }
    .ok_or("AST unparse refused")?;
    if grammar::grammar_parse_str(g, &text, &world) != Val::Some(ast) {
        return Err(format!("AST roundtrip mismatch on {text:?}"));
    }
    let tree = crate::lang::cst::parse_cst_lr(g, source).ok_or("CST parse refused")?;
    if crate::lang::cst::unparse_cst(&tree) != source {
        return Err("CST roundtrip mismatch".into());
    }
    Ok(())
}
