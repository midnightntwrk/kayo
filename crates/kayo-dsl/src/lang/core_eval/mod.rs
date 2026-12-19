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

pub(crate) use wasm_hooks::{component_val_to_val, val_to_component_val};

use crate::lang::core_ir::{CoreGrammar, CoreMachine, CoreProgram, IntWidth};
use crate::lang::core_ir::{FnDecl, HookBind, LawDecl, QueryDecl};
use crate::lang::grammar_lr::LrTable;
use crate::lang::u256::KayoU256;
use expr::{eval_call_fn, eval_expr};
use kayo_hooks::WasmHookRuntime;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use std::sync::Arc;
use stdlib::coerce_type;
pub(crate) use stdlib::mask_width;

pub(crate) fn matches_byte(pat: &crate::lang::core_ir::Pat, byte: u8) -> bool {
    pattern::match_pat(pat, &Val::Int(IntWidth::U8, byte.into()), &Env::new()).is_some()
}

pub(crate) fn ordered_entries(m: &BTreeMap<Val, Val>) -> Vec<(&Val, &Val)> {
    m.iter().collect()
}

/// Runtime value in `core_eval`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Val {
    /// `()`
    Unit,
    /// `Bool`
    Bool(bool),
    /// Unbounded mathematical integer.
    Z(kayo_native_rt::KayoInt),
    /// Fixed-width integer up to 64 bits.
    Int(IntWidth, i128),
    /// Exact unsigned 256-bit integer (`U256`).
    U256(KayoU256),
    /// Byte vector (`Bytes`), copy-on-write via `Arc` for O(1) tape snapshots.
    Bytes(Arc<Vec<u8>>),
    /// `Str`
    Str(String),
    /// `Option::Some(v)`
    Some(Box<Self>),
    /// `Option::None`
    None,
    /// `Result::Ok(v)`
    Ok(Box<Self>),
    /// `Result::Err(e)`
    Err(Box<Self>),
    /// `(a, b)`
    Tuple(Box<Self>, Box<Self>),
    /// `List<T>` or `Trace<M>`
    List(Vec<Self>),
    /// `Map<K, V>`, copy-on-write via `Arc` for O(1) store snapshots.
    Map(Arc<BTreeMap<Self, Self>>),
    /// `Set<T>`
    Set(BTreeSet<Self>),
    /// `struct S { ... }` or `Tapes { ... }`
    Struct(String, BTreeMap<String, Self>),
    /// `Enum::Variant` or `Enum::Variant(args...)`
    Ctor(String, String, Vec<Self>),
    /// `Enum::Variant { fields... }`
    CtorStruct(String, String, BTreeMap<String, Self>),
    /// Trace step `{ machine, tapes, state, event }`.
    Step {
        /// Machine name.
        machine: String,
        /// Tape values.
        tapes: BTreeMap<String, Self>,
        /// Current machine state value (`Unit` if stateless).
        state: Box<Self>,
        /// Optional emitted event (`Option::Some(...)` or `Option::None`).
        event: Box<Self>,
    },
}

impl Ord for IntWidth {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (*self as u8).cmp(&(*other as u8))
    }
}

impl PartialOrd for IntWidth {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// Terminal outcome of evaluating a `kayo-lang` test.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EvalOutcome {
    /// Finished with a value.
    Finished(Val),
    /// Refused with canonical refusal reason.
    Refused(String),
}

pub(super) enum EvalFlow {
    Ok(Val),
    PropNone,
    PropErr(Val),
    Refused(String),
}

pub(super) struct StepResult {
    pub(super) tapes: BTreeMap<String, Val>,
    pub(super) state: Val,
    pub(super) event: Val,
}

pub(super) enum StepFlow {
    Stepped(Box<StepResult>),
    Stuck,
    Refused(String),
}

#[derive(Default, Clone)]
pub(super) struct Env {
    values: BTreeMap<u32, Val>,
    measure: Option<(String, kayo_native_rt::KayoInt)>,
}
impl Env {
    pub fn new() -> Self {
        Self::default()
    }
    fn extend(&mut self, other: Self) {
        self.values.extend(other.values);
    }
    fn get(&self, id: u32) -> Option<&Val> {
        self.values.get(&id)
    }
    fn insert(&mut self, id: u32, v: Val) {
        self.values.insert(id, v);
    }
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
    /// Automatic AST-node `Span` provenance side-table populated by `G_parse_cst`.
    pub(super) node_spans: Rc<RefCell<Vec<(Val, crate::lang::cst::NodeSpan)>>>,
    /// Active function call recursion depth guard (prevents native stack overflow on non-terminating mutants).
    pub(super) call_depth: Rc<Cell<u32>>,
}

/// Maximum nested function call depth in `core_eval` (fits comfortably inside 2 MiB Rust test threads and WASM stacks).
pub(super) const MAX_CALL_DEPTH: u32 = 256;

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

/// Evaluate all top-level `const` initializers in dependency order at elaboration time.
///
/// # Errors
/// Returns `const-eval-refused` if any constant initializer refuses or propagates `None`/`Err`.
pub(crate) fn eval_consts_for_elaboration(program: &CoreProgram) -> Result<(), super::LangError> {
    if program.consts.is_empty() {
        return Ok(());
    }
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
        wasm_hooks: BTreeMap::new(),
        mode: 0,
        rule_hits: Rc::new(RefCell::new(BTreeMap::new())),
        fn_hits: Rc::new(RefCell::new(BTreeMap::new())),
        grammar_hits: Rc::new(RefCell::new(BTreeMap::new())),
        lr_tables: Rc::new(RefCell::new(BTreeMap::new())),
        node_spans: Rc::new(RefCell::new(Vec::new())),
        call_depth: Rc::new(Cell::new(0)),
    };
    for c in &program.consts {
        match eval_expr(&c.value, &world, &Env::new()) {
            EvalFlow::Ok(v) => {
                world.consts.insert(c.name.clone(), coerce_type(&c.ty, v));
            }
            EvalFlow::Refused(code) => {
                return Err(super::LangError::refusal(
                    "const-eval-refused",
                    super::Span::default(),
                    format!("constant `{}` refused during elaboration: {code}", c.name),
                ));
            }
            EvalFlow::PropNone | EvalFlow::PropErr(_) => {
                return Err(super::LangError::refusal(
                    "const-eval-refused",
                    super::Span::default(),
                    format!(
                        "constant `{}` propagated early exit during elaboration",
                        c.name
                    ),
                ));
            }
        }
    }
    Ok(())
}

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
        node_spans: Rc::new(RefCell::new(Vec::new())),
        call_depth: Rc::new(Cell::new(0)),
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
        node_spans: Rc::new(RefCell::new(Vec::new())),
        call_depth: Rc::new(Cell::new(0)),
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
        node_spans: Rc::new(RefCell::new(Vec::new())),
        call_depth: Rc::new(Cell::new(0)),
    };

    for c in &program.consts {
        match eval_expr(&c.value, &world, &Env::new()) {
            EvalFlow::Ok(v) => {
                world.consts.insert(c.name.clone(), coerce_type(&c.ty, v));
            }
            EvalFlow::Refused(r) => return vec![EvalOutcome::Refused(r); tests.len()],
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
        node_spans: Rc::clone(&w.node_spans),
        call_depth: Rc::clone(&w.call_depth),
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
        node_spans: Rc::clone(&w.node_spans),
        call_depth: Rc::clone(&w.call_depth),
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
        node_spans: Rc::new(RefCell::new(Vec::new())),
        call_depth: Rc::new(Cell::new(0)),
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

pub(crate) fn check_constants(program: &CoreProgram) -> Result<(), String> {
    initialize_constants(&mut function_world(program, &BTreeMap::new()))
}

pub(crate) fn grammar_roundtrip(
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
