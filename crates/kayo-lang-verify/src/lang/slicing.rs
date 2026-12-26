#![forbid(unsafe_code)]
//! Post-mortem trace slicing, dual Impl/Spec refinement slicing, and O(1)-depth Whyline
//! (`why_value` / `why_not_rule`) over ADR-015 `.itf.json` and Tier-2 `.ktrc` traces.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;

use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use thiserror::Error;

use super::core_eval::{EvalOutcome, MachineSession, NormativeLimits, PreparedProgram};
use super::core_ir::{
    BinOp, BinaryMode, BitField, CoreMachine, CoreProgram, CoreTy, CtorOwner, Expr, FieldPat,
    FnDecl, FnOrigin, MachineRef, Pat, QualTarget, RuleDecl, StatePat, StateTrans, TapeDiff,
    TypeExpr, UnOp, VariantDecl, VariantKind, WhereClause, for_each_child,
};
use super::itf_export::itf_value;
use super::itf_replay::{decode_itf_value, decode_itf_variant};
use super::trace_engine::{
    NormalizedStep, TraceEngine, TraceEngineError, WatchDirection, resolve_itf_state_path,
};
use super::val::{StepVal, Val};

/// Default call-fuel cap applied when evaluating guard or refinement `map` conjuncts.
pub const DEFAULT_SLICE_EVAL_FUEL: u64 = 10_000;

/// Canonical dimension name for a machine's typestate.
pub const STATE_DIM: &str = "kayo::state";

/// Canonical dimension name for emitted step events.
pub const EVENTS_DIM: &str = "kayo::events";

/// Errors returned by trace slicing and Whyline operations.
#[derive(Debug, Error)]
pub enum SlicingError {
    /// Underlying trace engine failure.
    #[error("trace engine error: {0}")]
    Trace(#[from] TraceEngineError),
    /// Requested machine was not found in the [`CoreProgram`].
    #[error("unknown machine `{0}`")]
    UnknownMachine(String),
    /// Requested refinement was not found in the [`CoreProgram`].
    #[error("unknown refinement `{0}`")]
    UnknownRefinement(String),
    /// Refinement does not declare an executable `map` function.
    #[error("refinement `{0}` has no executable `map` function")]
    MissingRefinementMap(String),
    /// Requested function was not found in the [`CoreProgram`].
    #[error("unknown function `{0}`")]
    UnknownFunction(String),
    /// Requested step index is out of bounds.
    #[error("step {step} out of range (total_steps={total_steps})")]
    StepOutOfRange {
        /// Requested step index.
        step: usize,
        /// Total steps in the trace.
        total_steps: usize,
    },
    /// Value decoding or `core_eval` probe execution failed.
    #[error("slicing evaluation error: {0}")]
    Eval(String),
}

// ============================================================================
// Static Producer (`ProdDeps`) vs Explanatory (`ExplDeps`) Extraction
// ============================================================================

/// Producer (data-flow) and explanatory (control/guard) dependencies for one written target
/// dimension of a [`RuleDecl`].
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct TargetDeps {
    /// Tapes/dimensions read in value-producing RHS expressions (`ProdDeps`).
    pub prod_deps: BTreeSet<String>,
    /// Tapes/dimensions read only in rule guards (`requires`), `if` conditions, `match`
    /// scrutinees, or refutable patterns (`ExplDeps`). Disjoint from `prod_deps`.
    pub expl_deps: BTreeSet<String>,
}

/// Extracted static dependencies for a single [`RuleDecl`].
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct RuleDeps {
    /// Rule name.
    pub rule: String,
    /// Per written target dimension (tape name or [`STATE_DIM`]) dependency sets.
    pub targets: BTreeMap<String, TargetDeps>,
    /// Rule-level guard/precondition dimensions (`requires`, typestate pattern, refutable pats).
    pub guard_deps: BTreeSet<String>,
}

/// Extracted static dependency table for a [`CoreMachine`].
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct MachineDeps {
    /// Machine name.
    pub machine: String,
    /// Map from rule name to its static [`RuleDeps`].
    pub rules: BTreeMap<String, RuleDeps>,
}

#[derive(Debug, Clone, Default)]
struct VarOrigin {
    prod: BTreeSet<String>,
    expl: BTreeSet<String>,
}

type OriginMap = BTreeMap<u32, VarOrigin>;

/// Extracts static [`ProdDeps`](TargetDeps::prod_deps) and
/// [`ExplDeps`](TargetDeps::expl_deps) for every rule of `machine`.
#[must_use]
pub fn extract_machine_deps(machine: &CoreMachine) -> MachineDeps {
    let mut rules = BTreeMap::new();
    for rule in &machine.rules {
        rules.insert(rule.name.clone(), extract_rule_deps(machine, rule));
    }
    MachineDeps {
        machine: machine.name.clone(),
        rules,
    }
}

/// Extracts static [`ProdDeps`](TargetDeps::prod_deps) and
/// [`ExplDeps`](TargetDeps::expl_deps) for a single `rule` of `machine`.
#[must_use]
pub fn extract_rule_deps(machine: &CoreMachine, rule: &RuleDecl) -> RuleDeps {
    let mut origins: OriginMap = BTreeMap::new();
    let mut guard_deps: BTreeSet<String> = BTreeSet::new();

    let input_param_names: BTreeSet<&str> = rule
        .input
        .iter()
        .chain(&rule.extra_inputs)
        .map(|(name, _)| name.as_str())
        .collect();

    // 1. Pre-step tape binders in `rule.inputs`.
    for tape in &machine.tapes {
        if !input_param_names.contains(tape.name.as_str())
            && let Some(&id) = rule.inputs.get(&tape.name)
        {
            let mut origin = VarOrigin::default();
            origin.prod.insert(tape.name.clone());
            origins.insert(id, origin);
        }
    }

    // 2. Typestate `From` pattern: constrains rule firing and binds payload vars from STATE_DIM.
    if let Some(st) = &rule.state_trans {
        guard_deps.insert(STATE_DIM.to_owned());
        let mut state_origin = VarOrigin::default();
        state_origin.prod.insert(STATE_DIM.to_owned());
        bind_state_pat_origins(&st.from, &state_origin, &mut origins, &mut guard_deps);
    }

    // 3. Tape `before` patterns: bind vars from `diff.tape`; refutable patterns add guard_deps.
    for diff in &rule.diffs {
        let mut tape_origin = VarOrigin::default();
        tape_origin.prod.insert(diff.tape.clone());
        bind_pat_origins(&diff.pat, &tape_origin, &mut origins, &mut guard_deps);
        if pat_is_refutable(&diff.pat) {
            guard_deps.insert(diff.tape.clone());
        }
    }

    // 4. Atomic `where` clauses in declaration order.
    for clause in &rule.where_clauses {
        match clause {
            WhereClause::Let(pat, expr) => {
                let expr_origin = collect_expr_deps(expr, &origins);
                bind_pat_origins(pat, &expr_origin, &mut origins, &mut guard_deps);
                if pat_is_refutable(pat) {
                    guard_deps.extend(expr_origin.prod);
                    guard_deps.extend(expr_origin.expl);
                }
            }
            WhereClause::Requires(cond) => {
                let cond_origin = collect_expr_deps(cond, &origins);
                guard_deps.extend(cond_origin.prod);
                guard_deps.extend(cond_origin.expl);
            }
            WhereClause::Emit(_) => {}
        }
    }

    // 5. Written target dimensions: tape `after` RHS expressions and `state_trans.to`.
    let mut targets: BTreeMap<String, TargetDeps> = BTreeMap::new();
    for diff in &rule.diffs {
        if let Some(after) = &diff.after {
            let rhs = collect_expr_deps(after, &origins);
            let prod_deps = rhs.prod;
            let mut expl_deps = rhs.expl;
            expl_deps.extend(guard_deps.iter().cloned());
            expl_deps.retain(|d| !prod_deps.contains(d));
            targets.insert(
                diff.tape.clone(),
                TargetDeps {
                    prod_deps,
                    expl_deps,
                },
            );
        }
    }
    if let Some(st) = &rule.state_trans {
        let rhs = collect_expr_deps(&st.to, &origins);
        let prod_deps = rhs.prod;
        let mut expl_deps = rhs.expl;
        expl_deps.extend(guard_deps.iter().cloned());
        expl_deps.retain(|d| !prod_deps.contains(d));
        targets.insert(
            STATE_DIM.to_owned(),
            TargetDeps {
                prod_deps,
                expl_deps,
            },
        );
    }

    RuleDeps {
        rule: rule.name.clone(),
        targets,
        guard_deps,
    }
}

fn bind_state_pat_origins(
    sp: &StatePat,
    source: &VarOrigin,
    origins: &mut OriginMap,
    guard_deps: &mut BTreeSet<String>,
) {
    match sp {
        StatePat::Unit(_) => {}
        StatePat::Tuple(_, pats) => {
            for p in pats {
                bind_pat_origins(p, source, origins, guard_deps);
            }
        }
        StatePat::Struct(_, fields) => {
            for fp in fields {
                bind_field_pat_origins(fp, source, origins, guard_deps);
            }
        }
    }
}

fn bind_field_pat_origins(
    fp: &FieldPat,
    source: &VarOrigin,
    origins: &mut OriginMap,
    guard_deps: &mut BTreeSet<String>,
) {
    match fp {
        FieldPat::Named(_, p) => bind_pat_origins(p, source, origins, guard_deps),
        FieldPat::Shorthand(v) => {
            origins.insert(v.id, source.clone());
        }
        FieldPat::Rest => {}
    }
}

fn bind_pat_origins(
    pat: &Pat,
    source: &VarOrigin,
    origins: &mut OriginMap,
    guard_deps: &mut BTreeSet<String>,
) {
    match pat {
        Pat::Wild
        | Pat::Int(_)
        | Pat::BigZ(_)
        | Pat::U256(_)
        | Pat::Float(..)
        | Pat::Bool(_)
        | Pat::Str(_)
        | Pat::None
        | Pat::ListEmpty => {}
        Pat::Bind(v) => {
            origins.insert(v.id, source.clone());
        }
        Pat::EqVar(v) => {
            if let Some(prev) = origins.get(&v.id) {
                guard_deps.extend(prev.prod.iter().cloned());
                guard_deps.extend(prev.expl.iter().cloned());
            }
            guard_deps.extend(source.prod.iter().cloned());
            guard_deps.extend(source.expl.iter().cloned());
        }
        Pat::At(v, inner) => {
            origins.insert(v.id, source.clone());
            bind_pat_origins(inner, source, origins, guard_deps);
        }
        Pat::Or(a, b) | Pat::Tuple(a, b) => {
            bind_pat_origins(a, source, origins, guard_deps);
            bind_pat_origins(b, source, origins, guard_deps);
        }
        Pat::Some(p) | Pat::Ok(p) | Pat::Err(p) | Pat::ListSingle(p) => {
            bind_pat_origins(p, source, origins, guard_deps);
        }
        Pat::ListCons { head, tail } => {
            bind_pat_origins(head, source, origins, guard_deps);
            bind_pat_origins(tail, source, origins, guard_deps);
        }
        Pat::Ctor { args, .. } => {
            for a in args {
                bind_pat_origins(a, source, origins, guard_deps);
            }
        }
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
            for fp in fields {
                bind_field_pat_origins(fp, source, origins, guard_deps);
            }
        }
        Pat::Bits(bfs) => {
            for bf in bfs {
                if let BitField::Var { name, .. } = bf {
                    origins.insert(name.id, source.clone());
                }
            }
        }
    }
}

fn pat_is_refutable(pat: &Pat) -> bool {
    match pat {
        Pat::Wild | Pat::Bind(_) => false,
        Pat::At(_, inner) => pat_is_refutable(inner),
        Pat::Tuple(a, b) => pat_is_refutable(a) || pat_is_refutable(b),
        Pat::Struct { fields, .. } => fields.iter().any(|fp| match fp {
            FieldPat::Named(_, p) => pat_is_refutable(p),
            FieldPat::Shorthand(_) | FieldPat::Rest => false,
        }),
        Pat::Int(_)
        | Pat::BigZ(_)
        | Pat::U256(_)
        | Pat::Float(..)
        | Pat::Bool(_)
        | Pat::Str(_)
        | Pat::EqVar(_)
        | Pat::Or(..)
        | Pat::Some(_)
        | Pat::None
        | Pat::Ok(_)
        | Pat::Err(_)
        | Pat::Ctor { .. }
        | Pat::CtorStruct { .. }
        | Pat::Bits(_)
        | Pat::ListEmpty
        | Pat::ListSingle(_)
        | Pat::ListCons { .. } => true,
    }
}

fn collect_expr_deps(expr: &Expr, origins: &OriginMap) -> VarOrigin {
    let mut out = VarOrigin::default();
    match expr {
        Expr::Var(v, _) => {
            if let Some(o) = origins.get(&v.id) {
                out.prod.extend(o.prod.iter().cloned());
                out.expl.extend(o.expl.iter().cloned());
            }
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => {
            let c = collect_expr_deps(cond, origins);
            out.expl.extend(c.prod);
            out.expl.extend(c.expl);
            let t = collect_expr_deps(then_br, origins);
            out.prod.extend(t.prod);
            out.expl.extend(t.expl);
            let e = collect_expr_deps(else_br, origins);
            out.prod.extend(e.prod);
            out.expl.extend(e.expl);
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            let s = collect_expr_deps(scrutinee, origins);
            out.expl.extend(s.prod.iter().cloned());
            out.expl.extend(s.expl.iter().cloned());
            for (pat, body) in arms {
                let mut arm_origins = origins.clone();
                bind_pat_origins(pat, &s, &mut arm_origins, &mut out.expl);
                let b = collect_expr_deps(body, &arm_origins);
                out.prod.extend(b.prod);
                out.expl.extend(b.expl);
            }
        }
        Expr::Let {
            pat, value, body, ..
        } => {
            let v = collect_expr_deps(value, origins);
            let mut let_origins = origins.clone();
            bind_pat_origins(pat, &v, &mut let_origins, &mut out.expl);
            if pat_is_refutable(pat) {
                out.expl.extend(v.prod);
                out.expl.extend(v.expl);
            }
            let b = collect_expr_deps(body, &let_origins);
            out.prod.extend(b.prod);
            out.expl.extend(b.expl);
        }
        Expr::ListFold {
            list,
            init,
            acc_var,
            elem_var,
            body,
            ..
        } => {
            let l = collect_expr_deps(list, origins);
            let i = collect_expr_deps(init, origins);
            let mut combined = VarOrigin::default();
            combined.prod.extend(l.prod.iter().cloned());
            combined.prod.extend(i.prod.iter().cloned());
            combined.expl.extend(l.expl.iter().cloned());
            combined.expl.extend(i.expl.iter().cloned());
            out.prod.extend(combined.prod.iter().cloned());
            out.expl.extend(combined.expl.iter().cloned());
            let mut fold_origins = origins.clone();
            fold_origins.insert(acc_var.id, combined.clone());
            fold_origins.insert(elem_var.id, l);
            let b = collect_expr_deps(body, &fold_origins);
            out.prod.extend(b.prod);
            out.expl.extend(b.expl);
        }
        Expr::Quantifier {
            var, list_id, pred, ..
        } => {
            let list_o = origins.get(&list_id.id).cloned().unwrap_or_default();
            out.prod.extend(list_o.prod.iter().cloned());
            out.expl.extend(list_o.expl.iter().cloned());
            let mut q_origins = origins.clone();
            q_origins.insert(var.id, list_o);
            let p = collect_expr_deps(pred, &q_origins);
            out.prod.extend(p.prod);
            out.expl.extend(p.expl);
        }
        _ => {
            for_each_child(expr, &mut |child| {
                let c = collect_expr_deps(child, origins);
                out.prod.extend(c.prod);
                out.expl.extend(c.expl);
            });
        }
    }
    out
}

// ============================================================================
// Zero-Index Backward Thin Slicing
// ============================================================================

/// Configuration bounds for backward [`thin_slice`] traversal.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct ThinSliceOptions {
    /// Maximum backward traversal depth from the seed (`0` = only the seed's defining mutation).
    pub max_depth: usize,
    /// Hard cap on total slice nodes returned.
    pub max_nodes: usize,
    /// Whether to lazily expand explanatory/control dependencies (`ExplDeps`) in addition to
    /// producer dependencies (`ProdDeps`).
    pub include_explanatory: bool,
}

impl Default for ThinSliceOptions {
    fn default() -> Self {
        Self {
            max_depth: 16,
            max_nodes: 64,
            include_explanatory: false,
        }
    }
}

/// Classification of a dependency edge or reached node in a [`ThinSliceResult`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DepKind {
    /// Direct value-producing data dependency (`ProdDeps`).
    Producer,
    /// Control/guard explanatory dependency (`ExplDeps`).
    Explanatory,
}

/// A single mutation node in a backward thin slice.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SliceNode {
    /// Step index where `dim` was mutated (or `0` for initial state).
    pub step: usize,
    /// Dimension path (tape name, dotted field path, or [`STATE_DIM`]).
    pub dim: String,
    /// Fired rule name at `step` (`"kayo::init"`, `"kayo::crash"`, or rule name).
    pub rule: String,
    /// Value immediately before `step` (`None` at step `0`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub before_value: Option<Value>,
    /// Value immediately after `step`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub after_value: Option<Value>,
    /// Backward depth from the seed node (`0` for the seed's defining mutation).
    pub depth: usize,
    /// Dependency kind by which this node was reached.
    pub kind: DepKind,
    /// Producer dependency dimensions of `(rule, dim)`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub prod_deps: Vec<String>,
    /// Explanatory/control dependency dimensions of `(rule, dim)` (always reported as metadata so
    /// callers can lazily expand on demand).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub expl_deps: Vec<String>,
}

/// Directed dependency edge connecting a consumer slice node to a predecessor slice node.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SliceEdge {
    /// Consumer step index.
    pub from_step: usize,
    /// Consumer dimension path.
    pub from_dim: String,
    /// Predecessor step index.
    pub to_step: usize,
    /// Predecessor dimension path.
    pub to_dim: String,
    /// Edge classification (`Producer` or `Explanatory`).
    pub kind: DepKind,
}

/// Result of zero-index backward [`thin_slice`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ThinSliceResult {
    /// Machine name analyzed.
    pub machine: String,
    /// Seed step requested.
    pub seed_step: usize,
    /// Seed dimension requested.
    pub seed_dim: String,
    /// Whether `include_explanatory` was enabled.
    pub include_explanatory: bool,
    /// Whether traversal stopped early due to `max_depth` or `max_nodes`.
    pub truncated: bool,
    /// Reason for truncation, if any.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub truncation_reason: Option<String>,
    /// Ordered slice nodes discovered in BFS order from the seed's defining mutation backward.
    pub nodes: Vec<SliceNode>,
    /// Directed dependency edges (`consumer -> predecessor`).
    pub edges: Vec<SliceEdge>,
}

#[derive(Clone)]
struct DefiningMutation {
    step: usize,
    rule: String,
    before_value: Option<Value>,
    after_value: Option<Value>,
}

/// Per-trace cache for backward defining-mutation lookups and step 0 state.
#[derive(Default)]
struct SliceCache {
    step0: Option<NormalizedStep>,
    /// Exact `(from_step, dim)` memoization plus interval-covering entries per dimension:
    /// every `(def_step, queried_from_step, def)` entry proves `dim` did not mutate in
    /// `(def_step + 1)..=queried_from_step`, so any query `q` with `def_step <= q <= queried_from_step`
    /// resolves in O(1) without rescanning the trace.
    exact: BTreeMap<(usize, String), DefiningMutation>,
    intervals: BTreeMap<String, Vec<(usize, usize, DefiningMutation)>>,
}

impl SliceCache {
    fn step0(&mut self, engine: &mut TraceEngine) -> Result<&NormalizedStep, SlicingError> {
        if self.step0.is_none() {
            self.step0 = Some(engine.read_step(0)?);
        }
        self.step0
            .as_ref()
            .ok_or_else(|| SlicingError::Eval("step 0 cache unexpectedly empty".to_owned()))
    }

    fn lookup(&self, from_step: usize, dim_path: &str) -> Option<DefiningMutation> {
        if let Some(hit) = self.exact.get(&(from_step, dim_path.to_owned())) {
            return Some(hit.clone());
        }
        if let Some(ranges) = self.intervals.get(dim_path) {
            for (def_step, queried_step, def) in ranges {
                if *def_step <= from_step && from_step <= *queried_step {
                    return Some(def.clone());
                }
            }
        }
        None
    }

    fn insert(&mut self, from_step: usize, dim_path: &str, def: DefiningMutation) {
        self.exact
            .insert((from_step, dim_path.to_owned()), def.clone());
        self.intervals
            .entry(dim_path.to_owned())
            .or_default()
            .push((def.step, from_step, def));
    }
}

fn find_defining_mutation_cached(
    engine: &mut TraceEngine,
    cache: &mut SliceCache,
    from_step: usize,
    dim_path: &str,
) -> Result<DefiningMutation, SlicingError> {
    let total = usize::try_from(engine.total_steps()).unwrap_or(usize::MAX);
    if from_step >= total {
        return Err(SlicingError::StepOutOfRange {
            step: from_step,
            total_steps: total,
        });
    }
    if let Some(cached) = cache.lookup(from_step, dim_path) {
        return Ok(cached);
    }
    let watch = engine.watch(dim_path, from_step as u64, WatchDirection::Backward)?;
    let def = if watch.found
        && let Some(match_step) = watch.match_step
    {
        let step_usize = usize::try_from(match_step).unwrap_or(0);
        DefiningMutation {
            step: step_usize,
            rule: watch.rule.unwrap_or_default(),
            before_value: watch.before_value,
            after_value: watch.after_value,
        }
    } else {
        let step0 = cache.step0(engine)?;
        let after_value = resolve_itf_state_path(&step0.state_vars, dim_path).cloned();
        DefiningMutation {
            step: 0,
            rule: step0.rule.clone(),
            before_value: None,
            after_value,
        }
    };
    cache.insert(from_step, dim_path, def.clone());
    Ok(def)
}

/// Performs zero-index backward thin slicing from `(seed_step, seed_dim)` over `engine` using
/// [`TraceEngine::watch`] (`WatchDirection::Backward`) and static [`extract_machine_deps`].
///
/// Follows only `ProdDeps` by default; set `opts.include_explanatory = true` to also expand
/// `ExplDeps` (control/guard dependencies). Enforces hard `opts.max_depth` and `opts.max_nodes`
/// bounds.
///
/// # Errors
///
/// Returns [`SlicingError`] if `machine` is not found, `seed_step` is out of bounds, or reading
/// from `engine` fails.
pub fn thin_slice(
    engine: &mut TraceEngine,
    core: &CoreProgram,
    machine: &str,
    seed_step: usize,
    seed_dim: &str,
    opts: &ThinSliceOptions,
) -> Result<ThinSliceResult, SlicingError> {
    let core_machine = resolve_machine(core, machine)?;
    let machine_deps = extract_machine_deps(core_machine);
    let mut cache = SliceCache::default();
    thin_slice_with_deps_and_cache(
        engine,
        &core_machine.name,
        &machine_deps,
        &mut cache,
        seed_step,
        seed_dim,
        opts,
    )
}

fn thin_slice_with_deps_and_cache(
    engine: &mut TraceEngine,
    machine_name: &str,
    machine_deps: &MachineDeps,
    cache: &mut SliceCache,
    seed_step: usize,
    seed_dim: &str,
    opts: &ThinSliceOptions,
) -> Result<ThinSliceResult, SlicingError> {
    let total = usize::try_from(engine.total_steps()).unwrap_or(usize::MAX);
    if seed_step >= total {
        return Err(SlicingError::StepOutOfRange {
            step: seed_step,
            total_steps: total,
        });
    }

    let seed_def = find_defining_mutation_cached(engine, cache, seed_step, seed_dim)?;
    let mut nodes: Vec<SliceNode> = Vec::new();
    let mut edges: Vec<SliceEdge> = Vec::new();
    let mut visited: BTreeSet<(usize, String)> = BTreeSet::new();
    let mut truncated = false;
    let mut truncation_reason: Option<String> = None;

    let mut queue: VecDeque<(DefiningMutation, String, usize, DepKind)> = VecDeque::new();
    queue.push_back((seed_def, seed_dim.to_owned(), 0, DepKind::Producer));

    while let Some((def, dim, depth, kind)) = queue.pop_front() {
        if !visited.insert((def.step, dim.clone())) {
            continue;
        }
        if opts.max_nodes == 0 || nodes.len() >= opts.max_nodes {
            truncated = true;
            truncation_reason
                .get_or_insert_with(|| format!("max_nodes ({}) reached", opts.max_nodes));
            break;
        }

        let root_dim = root_dim_name(&dim);
        let target_deps = if def.step == 0 || def.rule.starts_with("kayo::") {
            TargetDeps::default()
        } else {
            machine_deps
                .rules
                .get(&def.rule)
                .and_then(|r| r.targets.get(root_dim))
                .cloned()
                .unwrap_or_default()
        };

        let prod_list: Vec<String> = target_deps.prod_deps.iter().cloned().collect();
        let expl_list: Vec<String> = target_deps.expl_deps.iter().cloned().collect();

        nodes.push(SliceNode {
            step: def.step,
            dim: dim.clone(),
            rule: def.rule.clone(),
            before_value: def.before_value,
            after_value: def.after_value,
            depth,
            kind,
            prod_deps: prod_list.clone(),
            expl_deps: expl_list.clone(),
        });

        if def.step == 0 {
            continue;
        }

        let mut next_deps: Vec<(String, DepKind)> = prod_list
            .into_iter()
            .map(|d| (d, DepKind::Producer))
            .collect();
        if opts.include_explanatory {
            next_deps.extend(expl_list.into_iter().map(|d| (d, DepKind::Explanatory)));
        }
        if next_deps.is_empty() {
            continue;
        }
        if depth >= opts.max_depth {
            truncated = true;
            truncation_reason
                .get_or_insert_with(|| format!("max_depth ({}) reached", opts.max_depth));
            continue;
        }

        for (dep_dim, dep_kind) in next_deps {
            let pred = find_defining_mutation_cached(engine, cache, def.step - 1, &dep_dim)?;
            edges.push(SliceEdge {
                from_step: def.step,
                from_dim: dim.clone(),
                to_step: pred.step,
                to_dim: dep_dim.clone(),
                kind: dep_kind,
            });
            if !visited.contains(&(pred.step, dep_dim.clone())) {
                queue.push_back((pred, dep_dim, depth + 1, dep_kind));
            }
        }
    }

    // Prune any edges whose target was not emitted (e.g. when `max_nodes` truncated traversal).
    let emitted: BTreeSet<(usize, &str)> =
        nodes.iter().map(|n| (n.step, n.dim.as_str())).collect();
    edges.retain(|e| {
        emitted.contains(&(e.from_step, e.from_dim.as_str()))
            && emitted.contains(&(e.to_step, e.to_dim.as_str()))
    });

    Ok(ThinSliceResult {
        machine: machine_name.to_owned(),
        seed_step,
        seed_dim: seed_dim.to_owned(),
        include_explanatory: opts.include_explanatory,
        truncated,
        truncation_reason,
        nodes,
        edges,
    })
}

// ============================================================================
// Dual Slicing (Impl vs Spec aligned on D0 FrontierEntry) & Map Conjuncts
// ============================================================================

/// Evaluation result for one top-level `&&` conjunct of a refinement `map` function.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConjunctResult {
    /// Zero-based index of the conjunct (left-to-right).
    pub conjunct_index: usize,
    /// Pretty-printed expression text of the conjunct.
    pub expr: String,
    /// Whether the conjunct evaluated to `true`.
    pub passed: bool,
    /// Evaluation error/refusal/fuel detail if the conjunct did not cleanly evaluate to a `Bool`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub eval_error: Option<String>,
    /// Impl dimensions referenced by this conjunct (used to seed backward [`thin_slice`]).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub impl_dims: Vec<String>,
    /// Spec dimensions referenced by this conjunct.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub spec_dims: Vec<String>,
}

/// Snapshot of one candidate specification state in a D0 frontier.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpecStateSnapshot {
    /// Human-readable Spec typestate variant tag (`""` for stateless machines).
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub state: String,
    /// Full canonical ADR-015 ITF JSON encoding of `kayo::state` (when stateful).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub state_value: Option<Value>,
    /// Spec tape values in canonical ADR-015 ITF JSON form.
    pub tapes: BTreeMap<String, Value>,
    /// Rule call names that reached this spec state.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub script: Vec<String>,
}

/// One aligned Impl <-> Spec frontier entry in a lockstep trace.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LockstepEntry {
    /// Implementation step index in the concrete trace.
    pub impl_step: usize,
    /// Implementation rule fired at `impl_step`.
    pub impl_rule: String,
    /// Implementation typestate variant tag at `impl_step` (`""` if stateless).
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub impl_state: String,
    /// Whether at least one Spec candidate matched this Impl step.
    pub matched: bool,
    /// Number of surviving Spec frontier states after this step (`0` at divergence).
    pub spec_frontier_size: usize,
    /// Surviving Spec frontier states at this step.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub spec_frontier: Vec<SpecStateSnapshot>,
    /// Optional human-readable alignment summary (e.g. stutter / spec step counts or divergence).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub note: Option<String>,
}

/// Comparison of one candidate Spec state against the Impl state at a step.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DualCandidateReport {
    /// Candidate Spec state snapshot.
    pub spec_candidate: SpecStateSnapshot,
    /// Whether every `map` conjunct passed for `(impl_state, spec_candidate)`.
    pub all_conjuncts_passed: bool,
    /// Per-conjunct evaluation results in left-to-right `&&` order.
    pub conjuncts: Vec<ConjunctResult>,
    /// Zero-based indices of failing conjuncts.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub failing_conjunct_indices: Vec<usize>,
}

/// Backward thin slice linked from a failing `map` conjunct back into the Impl trace.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FailingDimSlice {
    /// Index of the failing conjunct that referenced `dim`.
    pub conjunct_index: usize,
    /// Pretty-printed expression text of the failing conjunct.
    pub conjunct_expr: String,
    /// Impl dimension referenced by the failing conjunct.
    pub dim: String,
    /// Backward thin slice from `(step, dim)` in the Impl trace.
    pub slice: ThinSliceResult,
}

/// Result of [`dual_slice`]: Impl <-> Spec lockstep alignment, per-conjunct `map` pinpointing,
/// and backward [`ThinSliceResult`] blame on failing Impl dimensions.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DualSliceResult {
    /// Refinement name.
    pub refinement: String,
    /// Implementation machine name.
    pub impl_machine: String,
    /// Specification machine name.
    pub spec_machine: String,
    /// Refinement `map` function name.
    pub map_fn: String,
    /// Implementation trace step analyzed.
    pub step: usize,
    /// Step-by-step Impl <-> Spec lockstep alignment entries.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub lockstep: Vec<LockstepEntry>,
    /// Per-candidate Spec state comparison with individual `&&` conjunct verdicts.
    pub candidates: Vec<DualCandidateReport>,
    /// Backward thin slices for every Impl dimension referenced by a failing conjunct.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub impl_blame_slices: Vec<FailingDimSlice>,
}

struct OuterLet {
    pat: Pat,
    ty: Option<Box<TypeExpr>>,
    value: Expr,
    result_ty: CoreTy,
}

fn unwrap_lets_and_conjuncts(expr: &Expr) -> (Vec<OuterLet>, Vec<Expr>) {
    let mut lets = Vec::new();
    let mut cur = expr;
    while let Expr::Let {
        pat,
        ty,
        value,
        body,
        result_ty,
    } = cur
    {
        lets.push(OuterLet {
            pat: pat.clone(),
            ty: ty.clone(),
            value: (**value).clone(),
            result_ty: result_ty.clone(),
        });
        cur = body;
    }
    let mut conjuncts = Vec::new();
    flatten_and_conjuncts(cur, &mut conjuncts);
    (lets, conjuncts)
}

fn flatten_and_conjuncts(expr: &Expr, out: &mut Vec<Expr>) {
    if let Expr::Binary {
        op: BinOp::And,
        mode: BinaryMode::Logical,
        lhs,
        rhs,
        ..
    } = expr
    {
        flatten_and_conjuncts(lhs, out);
        flatten_and_conjuncts(rhs, out);
    } else {
        out.push(expr.clone());
    }
}

fn wrap_outer_lets(lets: &[OuterLet], inner: Expr) -> Expr {
    let mut acc = inner;
    for l in lets.iter().rev() {
        acc = Expr::Let {
            pat: l.pat.clone(),
            ty: l.ty.clone(),
            value: Box::new(l.value.clone()),
            body: Box::new(acc),
            result_ty: l.result_ty.clone(),
        };
    }
    acc
}

#[derive(Clone, Default)]
struct LocalParamInfo {
    impl_dims: BTreeSet<String>,
    spec_dims: BTreeSet<String>,
    alias: Option<(ParamSide, Vec<String>)>,
}

fn collect_param_dims_in_expr(
    expr: &Expr,
    impl_param_id: u32,
    spec_param_id: u32,
    local_dims: &BTreeMap<u32, LocalParamInfo>,
    impl_dims: &mut BTreeSet<String>,
    spec_dims: &mut BTreeSet<String>,
) {
    // Check direct or `let`-aliased field projection chains (`i.last.tapes.n`, `it.n`, `i.__state`).
    if let Some((side, dim)) = extract_projected_dim(expr, impl_param_id, spec_param_id, local_dims)
    {
        match side {
            ParamSide::Impl => {
                impl_dims.insert(dim);
            }
            ParamSide::Spec => {
                spec_dims.insert(dim);
            }
        }
        return;
    }
    match expr {
        Expr::Var(v, _) => {
            if let Some(info) = local_dims.get(&v.id) {
                impl_dims.extend(info.impl_dims.iter().cloned());
                spec_dims.extend(info.spec_dims.iter().cloned());
            }
        }
        Expr::Let {
            pat, value, body, ..
        } => {
            let mut vi = BTreeSet::new();
            let mut vs = BTreeSet::new();
            collect_param_dims_in_expr(
                value,
                impl_param_id,
                spec_param_id,
                local_dims,
                &mut vi,
                &mut vs,
            );
            let alias = extract_projection_chain(value, impl_param_id, spec_param_id, local_dims);
            let info = LocalParamInfo {
                impl_dims: vi,
                spec_dims: vs,
                alias,
            };
            let mut inner_locals = local_dims.clone();
            bind_pat_dim_map(pat, &info, &mut inner_locals);
            collect_param_dims_in_expr(
                body,
                impl_param_id,
                spec_param_id,
                &inner_locals,
                impl_dims,
                spec_dims,
            );
        }
        _ => {
            for_each_child(expr, &mut |child| {
                collect_param_dims_in_expr(
                    child,
                    impl_param_id,
                    spec_param_id,
                    local_dims,
                    impl_dims,
                    spec_dims,
                );
            });
        }
    }
}

#[derive(Clone, Copy)]
enum ParamSide {
    Impl,
    Spec,
}

fn extract_projection_chain(
    expr: &Expr,
    impl_param_id: u32,
    spec_param_id: u32,
    local_dims: &BTreeMap<u32, LocalParamInfo>,
) -> Option<(ParamSide, Vec<String>)> {
    let mut suffix: Vec<&str> = Vec::new();
    let mut cur = expr;
    while let Expr::Field { base, field, .. } = cur {
        suffix.push(field.as_str());
        cur = base;
    }
    let Expr::Var(v, _) = cur else {
        return None;
    };
    let (side, mut fields) = if v.id == impl_param_id {
        (ParamSide::Impl, Vec::new())
    } else if v.id == spec_param_id {
        (ParamSide::Spec, Vec::new())
    } else if let Some((s, base_fields)) = local_dims.get(&v.id).and_then(|i| i.alias.as_ref()) {
        (*s, base_fields.clone())
    } else {
        return None;
    };
    for f in suffix.into_iter().rev() {
        fields.push(f.to_owned());
    }
    Some((side, fields))
}

fn extract_projected_dim(
    expr: &Expr,
    impl_param_id: u32,
    spec_param_id: u32,
    local_dims: &BTreeMap<u32, LocalParamInfo>,
) -> Option<(ParamSide, String)> {
    let (side, fields) = extract_projection_chain(expr, impl_param_id, spec_param_id, local_dims)?;
    if fields.is_empty() {
        return None;
    }
    let refs: Vec<&str> = fields.iter().map(String::as_str).collect();
    let dim = match refs.as_slice() {
        ["last" | "first", "tapes", tape, rest @ ..] => {
            if rest.is_empty() {
                (*tape).to_owned()
            } else {
                format!("{tape}.{}", rest.join("."))
            }
        }
        ["last" | "first", "state", ..] | ["__state", ..] => STATE_DIM.to_owned(),
        ["last" | "first", "event", ..] => EVENTS_DIM.to_owned(),
        [tape, rest @ ..] if !matches!(*tape, "last" | "first" | "tapes") => {
            if rest.is_empty() {
                (*tape).to_owned()
            } else {
                format!("{tape}.{}", rest.join("."))
            }
        }
        _ => return None,
    };
    Some((side, dim))
}

fn bind_pat_dim_map(
    pat: &Pat,
    info: &LocalParamInfo,
    map: &mut BTreeMap<u32, LocalParamInfo>,
) {
    let dims_only = || LocalParamInfo {
        impl_dims: info.impl_dims.clone(),
        spec_dims: info.spec_dims.clone(),
        alias: None,
    };
    match pat {
        Pat::Bind(v) => {
            map.insert(v.id, info.clone());
        }
        Pat::At(v, inner) => {
            map.insert(v.id, info.clone());
            bind_pat_dim_map(inner, &dims_only(), map);
        }
        Pat::Or(a, b) | Pat::Tuple(a, b) => {
            let sub = dims_only();
            bind_pat_dim_map(a, &sub, map);
            bind_pat_dim_map(b, &sub, map);
        }
        Pat::Some(p) | Pat::Ok(p) | Pat::Err(p) | Pat::ListSingle(p) => {
            bind_pat_dim_map(p, &dims_only(), map);
        }
        Pat::ListCons { head, tail } => {
            let sub = dims_only();
            bind_pat_dim_map(head, &sub, map);
            bind_pat_dim_map(tail, &sub, map);
        }
        Pat::Ctor { args, .. } => {
            let sub = dims_only();
            for a in args {
                bind_pat_dim_map(a, &sub, map);
            }
        }
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
            let sub = dims_only();
            for fp in fields {
                match fp {
                    FieldPat::Named(_, p) => bind_pat_dim_map(p, &sub, map),
                    FieldPat::Shorthand(v) => {
                        map.insert(v.id, sub.clone());
                    }
                    FieldPat::Rest => {}
                }
            }
        }
        _ => {}
    }
}

struct CompiledConjunctInfo {
    probe_name: String,
    expr: String,
    impl_dims: Vec<String>,
    spec_dims: Vec<String>,
}

/// Pre-resealed per-conjunct probe program for a refinement `map` function, compiled once and
/// reused across every candidate Spec state in [`dual_slice`].
pub struct CompiledConjunctProbes {
    probe_core: CoreProgram,
    conjuncts: Vec<CompiledConjunctInfo>,
}

impl CompiledConjunctProbes {
    /// Extracts top-level `&&` conjuncts of `map_fn_name`, computes their referenced Impl/Spec
    /// dimensions, and reseals `core` once with one probe function per conjunct.
    ///
    /// # Errors
    ///
    /// Returns [`SlicingError`] if `map_fn_name` is missing, does not take two parameters, or
    /// resealing fails.
    pub fn prepare(core: &CoreProgram, map_fn_name: &str) -> Result<Self, SlicingError> {
        let map_fn = core
            .fns
            .iter()
            .find(|f| f.name == map_fn_name)
            .ok_or_else(|| SlicingError::UnknownFunction(map_fn_name.to_owned()))?;
        if map_fn.params.len() != 2 {
            return Err(SlicingError::Eval(format!(
                "map function `{map_fn_name}` expects 2 parameters, found {}",
                map_fn.params.len()
            )));
        }
        let impl_param_id = map_fn.params[0].id;
        let spec_param_id = map_fn.params[1].id;

        let (outer_lets, raw_conjuncts) = unwrap_lets_and_conjuncts(&map_fn.body);

        let mut local_dims: BTreeMap<u32, LocalParamInfo> = BTreeMap::new();
        for l in &outer_lets {
            let mut vi = BTreeSet::new();
            let mut vs = BTreeSet::new();
            collect_param_dims_in_expr(
                &l.value,
                impl_param_id,
                spec_param_id,
                &local_dims,
                &mut vi,
                &mut vs,
            );
            let alias =
                extract_projection_chain(&l.value, impl_param_id, spec_param_id, &local_dims);
            let info = LocalParamInfo {
                impl_dims: vi,
                spec_dims: vs,
                alias,
            };
            bind_pat_dim_map(&l.pat, &info, &mut local_dims);
        }

        let mut probe_fns = Vec::with_capacity(raw_conjuncts.len());
        let mut conjuncts = Vec::with_capacity(raw_conjuncts.len());
        for (idx, conj) in raw_conjuncts.iter().enumerate() {
            let probe_name = format!("__kayo_slice_conj_{idx}");
            let mut f = map_fn.clone();
            f.name.clone_from(&probe_name);
            f.origin = FnOrigin::Source;
            f.decreases = None;
            f.decreases_owner = None;
            f.body = wrap_outer_lets(&outer_lets, conj.clone());
            probe_fns.push(f);

            let mut impl_dims = BTreeSet::new();
            let mut spec_dims = BTreeSet::new();
            collect_param_dims_in_expr(
                conj,
                impl_param_id,
                spec_param_id,
                &local_dims,
                &mut impl_dims,
                &mut spec_dims,
            );
            conjuncts.push(CompiledConjunctInfo {
                probe_name,
                expr: pretty_expr(conj),
                impl_dims: impl_dims.into_iter().collect(),
                spec_dims: spec_dims.into_iter().collect(),
            });
        }

        let probe_core = core
            .try_reseal_without_smt_plan(|d| {
                d.tests.clear();
                d.modules.clear();
                d.decl_modules = super::core_ir::DeclModules::default();
                d.fns.extend(probe_fns);
            })
            .map_err(|e| {
                SlicingError::Eval(format!("failed to reseal conjunct probe program: {e}"))
            })?;

        Ok(Self {
            probe_core,
            conjuncts,
        })
    }

    /// Returns the resealed probe [`CoreProgram`] so callers can build a single reusable
    /// [`PreparedProgram`] across multiple candidate evaluations.
    #[must_use]
    pub const fn probe_core(&self) -> &CoreProgram {
        &self.probe_core
    }

    /// Evaluates every compiled conjunct using an already-constructed `prepared` program.
    #[must_use]
    pub fn eval_with_prepared(
        &self,
        prepared: &PreparedProgram<'_>,
        impl_arg: &Val,
        spec_arg: &Val,
        call_fuel: u64,
    ) -> Vec<ConjunctResult> {
        let limits = NormativeLimits {
            machine_steps: 256,
            call_depth: 64,
            call_fuel,
        };
        let mut results = Vec::with_capacity(self.conjuncts.len());
        for (idx, info) in self.conjuncts.iter().enumerate() {
            let outcome = prepared.eval_fn(
                &info.probe_name,
                vec![impl_arg.clone(), spec_arg.clone()],
                limits,
            );
            let (passed, eval_error) = match outcome {
                EvalOutcome::Finished(Val::Bool(b)) => (b, None),
                EvalOutcome::Finished(other) => (
                    false,
                    Some(format!("conjunct returned non-Bool value: {other:?}")),
                ),
                EvalOutcome::Refused(reason) => (false, Some(format!("refused: {reason}"))),
                EvalOutcome::Incomplete { reason } => (false, Some(format!("incomplete: {reason}"))),
                EvalOutcome::SoundnessFault { reason } => {
                    (false, Some(format!("soundness-fault: {reason}")))
                }
            };
            results.push(ConjunctResult {
                conjunct_index: idx,
                expr: info.expr.clone(),
                passed,
                eval_error,
                impl_dims: info.impl_dims.clone(),
                spec_dims: info.spec_dims.clone(),
            });
        }
        results
    }

    /// Evaluates every compiled conjunct against `(impl_arg, spec_arg)` with `call_fuel`.
    #[must_use]
    pub fn eval(&self, impl_arg: &Val, spec_arg: &Val, call_fuel: u64) -> Vec<ConjunctResult> {
        let prepared = PreparedProgram::new(&self.probe_core);
        self.eval_with_prepared(&prepared, impl_arg, spec_arg, call_fuel)
    }
}

/// Evaluates every top-level `&&` conjunct of `map_fn_name` individually against
/// `(impl_arg, spec_arg)` using `core_eval` with bounded fuel.
///
/// # Errors
///
/// Returns [`SlicingError`] if `map_fn_name` is missing, does not take two arguments, or probe
/// sealing fails.
pub fn eval_conjuncts(
    core: &CoreProgram,
    map_fn_name: &str,
    impl_arg: &Val,
    spec_arg: &Val,
) -> Result<Vec<ConjunctResult>, SlicingError> {
    eval_conjuncts_with_fuel(core, map_fn_name, impl_arg, spec_arg, DEFAULT_SLICE_EVAL_FUEL)
}

/// Same as [`eval_conjuncts`], with an explicit `call_fuel` cap.
///
/// # Errors
///
/// Returns [`SlicingError`] if `map_fn_name` is missing, does not take two arguments, or probe
/// sealing fails.
pub fn eval_conjuncts_with_fuel(
    core: &CoreProgram,
    map_fn_name: &str,
    impl_arg: &Val,
    spec_arg: &Val,
    call_fuel: u64,
) -> Result<Vec<ConjunctResult>, SlicingError> {
    let probes = CompiledConjunctProbes::prepare(core, map_fn_name)?;
    Ok(probes.eval(impl_arg, spec_arg, call_fuel))
}

/// Evaluates the refinement `map` conjuncts directly from concrete `(impl_tapes, impl_state)` and
/// `(spec_tapes, spec_state)` values, automatically wrapping them into `Trace<M>` or `M__Inst`
/// arguments matching the `map` function signature.
///
/// # Errors
///
/// Returns [`SlicingError`] if `refinement_name` or its `map` function is missing or evaluation
/// fails.
pub fn eval_refinement_conjuncts(
    core: &CoreProgram,
    refinement_name: &str,
    impl_tapes: &BTreeMap<String, Val>,
    impl_state: &Val,
    spec_tapes: &BTreeMap<String, Val>,
    spec_state: &Val,
) -> Result<Vec<ConjunctResult>, SlicingError> {
    let (impl_machine, spec_machine, map_fn) = resolve_refinement_parts(core, refinement_name)?;
    let [imp_param, spec_param] = map_fn.params.as_slice() else {
        return Err(SlicingError::Eval(format!(
            "refinement `{refinement_name}` map `{}` must take 2 parameters",
            map_fn.name
        )));
    };
    let impl_arg = build_map_argument(impl_machine, &imp_param.ty, impl_tapes, impl_state, Val::None);
    let spec_arg = build_map_argument(spec_machine, &spec_param.ty, spec_tapes, spec_state, Val::None);
    eval_conjuncts(core, &map_fn.name, &impl_arg, &spec_arg)
}

/// Aligns Impl step `step` against candidate Spec frontier entries, evaluates the refinement
/// `map` top-level `&&` conjuncts individually against `(impl_state, spec_candidate)`, and links
/// every failing conjunct's referenced Impl dimensions back through [`thin_slice`].
///
/// When `spec_candidates` is empty, automatically falls back to the last non-empty
/// `spec_frontier` recorded in `lockstep` at or before `step`.
///
/// # Errors
///
/// Returns [`SlicingError`] if the refinement, machines, or `map` function cannot be resolved,
/// `step` is out of bounds, or decoding/evaluation fails.
#[expect(
    clippy::too_many_lines,
    reason = "dual Impl/Spec candidate conjunct evaluation and linked thin-slice blame"
)]
pub fn dual_slice(
    engine: &mut TraceEngine,
    core: &CoreProgram,
    refinement_name: &str,
    step: usize,
    lockstep: &[LockstepEntry],
    spec_candidates: &[SpecStateSnapshot],
    slice_opts: &ThinSliceOptions,
) -> Result<DualSliceResult, SlicingError> {
    let total = usize::try_from(engine.total_steps()).unwrap_or(usize::MAX);
    if step >= total {
        return Err(SlicingError::StepOutOfRange {
            step,
            total_steps: total,
        });
    }
    let (impl_machine, spec_machine, map_fn) = resolve_refinement_parts(core, refinement_name)?;
    let [imp_param, spec_param] = map_fn.params.as_slice() else {
        return Err(SlicingError::Eval(format!(
            "refinement `{refinement_name}` map `{}` must take 2 parameters",
            map_fn.name
        )));
    };

    // Decode Impl state (and trace prefix if `map` expects `Trace<Impl>`).
    let impl_arg = if matches!(imp_param.ty, TypeExpr::Trace(_)) {
        let mut steps = Vec::with_capacity(step + 1);
        for s in 0..=step {
            let norm = engine.read_step(s as u64)?;
            let (tapes, st) = decode_step_state(core, impl_machine, &norm)?;
            let event = decode_first_event(core, impl_machine, &norm);
            steps.push(Val::step(StepVal {
                machine: impl_machine.name.clone(),
                tapes,
                state: st,
                event,
            }));
        }
        Val::List(steps.into())
    } else {
        let norm = engine.read_step(step as u64)?;
        let (tapes, st) = decode_step_state(core, impl_machine, &norm)?;
        build_map_argument(impl_machine, &imp_param.ty, &tapes, &st, Val::None)
    };

    let effective_candidates: Vec<SpecStateSnapshot> = if spec_candidates.is_empty() {
        lockstep
            .iter()
            .rev()
            .find(|e| e.impl_step <= step && !e.spec_frontier.is_empty())
            .map(|e| e.spec_frontier.clone())
            .unwrap_or_default()
    } else {
        spec_candidates.to_vec()
    };

    let mut candidate_reports = Vec::with_capacity(effective_candidates.len());
    let mut failing_dims_to_slice: Vec<(usize, String, String)> = Vec::new();
    let mut seen_blame: BTreeSet<(usize, String)> = BTreeSet::new();

    if !effective_candidates.is_empty() {
        let compiled_probes = CompiledConjunctProbes::prepare(core, &map_fn.name)?;
        let prepared_probes = PreparedProgram::new(compiled_probes.probe_core());

        for cand in effective_candidates {
            let (spec_tapes, spec_st) = decode_spec_snapshot(core, spec_machine, &cand)?;
            let spec_arg = build_map_argument(
                spec_machine,
                &spec_param.ty,
                &spec_tapes,
                &spec_st,
                Val::None,
            );
            let conjuncts = compiled_probes.eval_with_prepared(
                &prepared_probes,
                &impl_arg,
                &spec_arg,
                DEFAULT_SLICE_EVAL_FUEL,
            );
            let failing_conjunct_indices: Vec<usize> = conjuncts
                .iter()
                .filter(|c| !c.passed)
                .map(|c| c.conjunct_index)
                .collect();
            for c in conjuncts.iter().filter(|c| !c.passed) {
                for dim in &c.impl_dims {
                    if dim == EVENTS_DIM {
                        continue;
                    }
                    if seen_blame.insert((c.conjunct_index, dim.clone())) {
                        failing_dims_to_slice.push((c.conjunct_index, c.expr.clone(), dim.clone()));
                    }
                }
            }
            let all_conjuncts_passed = failing_conjunct_indices.is_empty();
            candidate_reports.push(DualCandidateReport {
                spec_candidate: cand,
                all_conjuncts_passed,
                conjuncts,
                failing_conjunct_indices,
            });
        }
    }

    let mut impl_blame_slices = Vec::with_capacity(failing_dims_to_slice.len());
    if !failing_dims_to_slice.is_empty() {
        let machine_deps = extract_machine_deps(impl_machine);
        let mut slice_cache = SliceCache::default();
        for (conjunct_index, conjunct_expr, dim) in failing_dims_to_slice {
            let slice = thin_slice_with_deps_and_cache(
                engine,
                &impl_machine.name,
                &machine_deps,
                &mut slice_cache,
                step,
                &dim,
                slice_opts,
            )?;
            impl_blame_slices.push(FailingDimSlice {
                conjunct_index,
                conjunct_expr,
                dim,
                slice,
            });
        }
    }

    Ok(DualSliceResult {
        refinement: refinement_name.to_owned(),
        impl_machine: impl_machine.name.clone(),
        spec_machine: spec_machine.name.clone(),
        map_fn: map_fn.name.clone(),
        step,
        lockstep: lockstep.to_vec(),
        candidates: candidate_reports,
        impl_blame_slices,
    })
}

fn build_map_argument(
    machine: &CoreMachine,
    ty: &TypeExpr,
    tapes: &BTreeMap<String, Val>,
    state: &Val,
    event: Val,
) -> Val {
    if matches!(ty, TypeExpr::Trace(_)) {
        return Val::List(
            vec![Val::step(StepVal {
                machine: machine.name.clone(),
                tapes: tapes.clone(),
                state: state.clone(),
                event,
            })]
            .into(),
        );
    }
    let mut fields = tapes.clone();
    if !machine.states.is_empty() {
        fields.insert("__state".to_owned(), state.clone());
    }
    Val::structure(format!("{}__Inst", machine.name), fields)
}

// ============================================================================
// O(1)-Depth Whyline: `why_value` and `why_not_rule`
// ============================================================================

/// Concrete value and immediate provenance of one dependency dimension before a defining step.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DepValue {
    /// Dimension name.
    pub dim: String,
    /// Value immediately before the defining step (`defining_step - 1`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub value: Option<Value>,
    /// Most recent step that produced this pre-step value (`0` if unchanged from init).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub defined_at_step: Option<usize>,
}

/// Result of O(1)-depth [`why_value`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WhyValueResult {
    /// Machine name.
    pub machine: String,
    /// Step queried by the caller.
    pub queried_step: usize,
    /// Dimension path queried by the caller.
    pub dim_path: String,
    /// Exact step that produced `dim_path`'s current value (`<= queried_step`; `0` if initial).
    pub defining_step: usize,
    /// Fired rule at `defining_step`.
    pub rule: String,
    /// Input arguments passed to `rule` at `defining_step`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub rule_inputs: Vec<Value>,
    /// Value immediately before `defining_step` (`None` at step `0`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub old_value: Option<Value>,
    /// Value immediately after `defining_step` (and still held at `queried_step`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub new_value: Option<Value>,
    /// Immediate producer dependencies (`ProdDeps`) and their pre-step values.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub prod_dep_values: Vec<DepValue>,
    /// Immediate explanatory/control dependencies (`ExplDeps`) and their pre-step values.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub expl_dep_values: Vec<DepValue>,
}

/// Explains why `dim_path` has its value at `step`: locates the exact defining step, fired rule,
/// old -> new value, and the immediate `ProdDeps` (and `ExplDeps`) values at `defining_step - 1`.
///
/// # Errors
///
/// Returns [`SlicingError`] if `machine` is unknown, `step` is out of range, or trace reading
/// fails.
pub fn why_value(
    engine: &mut TraceEngine,
    core: &CoreProgram,
    machine: &str,
    step: usize,
    dim_path: &str,
) -> Result<WhyValueResult, SlicingError> {
    let total = usize::try_from(engine.total_steps()).unwrap_or(usize::MAX);
    if step >= total {
        return Err(SlicingError::StepOutOfRange {
            step,
            total_steps: total,
        });
    }
    let core_machine = resolve_machine(core, machine)?;
    let machine_deps = extract_machine_deps(core_machine);
    let mut cache = SliceCache::default();

    let def = find_defining_mutation_cached(engine, &mut cache, step, dim_path)?;
    let def_norm = engine.read_step(def.step as u64)?;
    let prev_norm = if def.step > 0 {
        Some(engine.read_step((def.step - 1) as u64)?)
    } else {
        None
    };

    let root_dim = root_dim_name(dim_path);
    let target_deps = if def.step == 0 || def.rule.starts_with("kayo::") {
        TargetDeps::default()
    } else {
        machine_deps
            .rules
            .get(&def.rule)
            .and_then(|r| r.targets.get(root_dim))
            .cloned()
            .unwrap_or_default()
    };

    let mut prod_dep_values = Vec::with_capacity(target_deps.prod_deps.len());
    let mut expl_dep_values = Vec::with_capacity(target_deps.expl_deps.len());

    if let Some(prev) = &prev_norm {
        for dep in &target_deps.prod_deps {
            let val = resolve_itf_state_path(&prev.state_vars, dep).cloned();
            let defined_at =
                find_defining_mutation_cached(engine, &mut cache, def.step - 1, dep)?.step;
            prod_dep_values.push(DepValue {
                dim: dep.clone(),
                value: val,
                defined_at_step: Some(defined_at),
            });
        }
        for dep in &target_deps.expl_deps {
            let val = resolve_itf_state_path(&prev.state_vars, dep).cloned();
            let defined_at =
                find_defining_mutation_cached(engine, &mut cache, def.step - 1, dep)?.step;
            expl_dep_values.push(DepValue {
                dim: dep.clone(),
                value: val,
                defined_at_step: Some(defined_at),
            });
        }
    }

    Ok(WhyValueResult {
        machine: core_machine.name.clone(),
        queried_step: step,
        dim_path: dim_path.to_owned(),
        defining_step: def.step,
        rule: def.rule,
        rule_inputs: def_norm.inputs,
        old_value: def.before_value,
        new_value: def.after_value,
        prod_dep_values,
        expl_dep_values,
    })
}

/// Primary verdict explaining why a named rule was disabled (or enabled) at a step/state.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum WhyNotRuleVerdict {
    /// Named rule does not exist on the target machine.
    RuleNotFound,
    /// Rule's typestate `From` pattern did not match the actual machine state.
    StateMismatch {
        /// Pretty-printed expected typestate pattern.
        expected_state: String,
        /// Actual typestate value (ITF JSON).
        actual_state: Value,
    },
    /// Rule's pre-step pattern on a tape did not match the actual tape value.
    TapePatternMismatch {
        /// Tape name whose pattern failed to match.
        tape: String,
        /// Pretty-printed expected pattern.
        expected_pattern: String,
        /// Actual tape value (ITF JSON).
        actual_value: Value,
    },
    /// A `where { let pat = expr; }` clause failed to match or refused.
    LetPatternMismatch {
        /// Zero-based index into `where_clauses`.
        clause_index: usize,
        /// Pretty-printed pattern.
        pattern: String,
        /// Pretty-printed RHS expression.
        expr: String,
        /// Optional refusal or fuel-exhaustion detail.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        detail: Option<String>,
    },
    /// A specific top-level `&&` guard conjunct evaluated to `false` (or refused/exhausted fuel).
    GuardFalse {
        /// Zero-based index across flattened `&&` guard conjuncts of the rule.
        conjunct_index: usize,
        /// Pretty-printed expression text of the failing guard conjunct.
        expr: String,
        /// Actual tape, state, and pattern-bound values in scope.
        actual_bindings: BTreeMap<String, Value>,
        /// Optional evaluation error/fuel detail if the guard did not cleanly return `false`.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        eval_detail: Option<String>,
    },
    /// State pattern, tape patterns, and input-independent guards matched, but explicit input
    /// arguments are needed to evaluate remaining input-dependent guards.
    NeedsInputArgs {
        /// Input parameter names declared by the rule.
        required_params: Vec<String>,
    },
    /// State pattern, all tape patterns, and all guard conjuncts are satisfied.
    RuleEnabled,
}

/// Evaluation summary for one guard conjunct checked during [`why_not_rule`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GuardConjunctCheck {
    /// Zero-based index across all flattened `&&` guard conjuncts of the rule.
    pub conjunct_index: usize,
    /// Pretty-printed conjunct expression.
    pub expr: String,
    /// `Some(true)` if satisfied, `Some(false)` if false/refused, `None` if skipped.
    pub passed: Option<bool>,
    /// Optional detail (e.g. skipped due to missing input args, or fuel exhaustion).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
}

/// Full result of [`why_not_rule`] or [`why_not_rule_on_state`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WhyNotRuleResult {
    /// Machine name analyzed.
    pub machine: String,
    /// Step analyzed (`0` when invoked on an in-memory state).
    pub step: usize,
    /// Queried rule name.
    pub rule_name: String,
    /// Primary verdict explaining why the rule did or did not fire.
    pub verdict: WhyNotRuleVerdict,
    /// Per-conjunct check outcomes for every guard conjunct reached.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub guard_checks: Vec<GuardConjunctCheck>,
}

/// Evaluates `rule_name`'s typestate pattern, tape patterns, `let` bindings, and top-level `&&`
/// guard conjuncts against the actual state and tapes at `step` using `core_eval` with bounded
/// fuel.
///
/// # Errors
///
/// Returns [`SlicingError`] if `machine` is unknown, `step` is out of range, or decoding fails.
pub fn why_not_rule(
    engine: &mut TraceEngine,
    core: &CoreProgram,
    machine: &str,
    step: usize,
    rule_name: &str,
) -> Result<WhyNotRuleResult, SlicingError> {
    why_not_rule_with_args(engine, core, machine, step, rule_name, None)
}

/// Same as [`why_not_rule`], supplying optional ITF-encoded input arguments for callable rules.
///
/// # Errors
///
/// Returns [`SlicingError`] if `machine` is unknown, `step` is out of range, or decoding fails.
pub fn why_not_rule_with_args(
    engine: &mut TraceEngine,
    core: &CoreProgram,
    machine: &str,
    step: usize,
    rule_name: &str,
    raw_args: Option<&[Value]>,
) -> Result<WhyNotRuleResult, SlicingError> {
    let total = usize::try_from(engine.total_steps()).unwrap_or(usize::MAX);
    if step >= total {
        return Err(SlicingError::StepOutOfRange {
            step,
            total_steps: total,
        });
    }
    let core_machine = resolve_machine(core, machine)?;
    let norm = engine.read_step(step as u64)?;
    let (tapes, state) = decode_step_state(core, core_machine, &norm)?;

    let decoded_args = if let Some(args) = raw_args {
        if let Some(rule) = core_machine.rules.iter().find(|r| r.name == rule_name) {
            let params: Vec<(&str, &TypeExpr)> = rule
                .input
                .iter()
                .chain(&rule.extra_inputs)
                .map(|(n, ty)| (n.as_str(), ty))
                .collect();
            if params.len() != args.len() {
                return Err(SlicingError::Eval(format!(
                    "rule `{rule_name}` expects {} input arg(s), got {}",
                    params.len(),
                    args.len()
                )));
            }
            let mut vals = Vec::with_capacity(args.len());
            for ((pname, pty), raw) in params.into_iter().zip(args) {
                let v = decode_itf_value(core, pty, raw).map_err(|d| {
                    SlicingError::Eval(format!("failed to decode arg `{pname}`: {d}"))
                })?;
                vals.push(v);
            }
            Some(vals)
        } else {
            None
        }
    } else {
        None
    };

    let mut res = why_not_rule_on_state(
        core,
        &core_machine.name,
        &tapes,
        &state,
        rule_name,
        decoded_args.as_deref(),
    )?;
    res.step = step;
    Ok(res)
}

enum ClauseProbe {
    Let {
        clause_index: usize,
        probe_name: Option<String>,
        pat_str: String,
        expr_str: String,
    },
    Guard {
        conjunct_index: usize,
        probe_name: Option<String>,
        expr_str: String,
    },
}

struct WhyNotProbePlan {
    need_synthetic_state: bool,
    probe_state_name: String,
    state_probe_name: Option<String>,
    diff_probe_names: Vec<Option<String>>,
    probe_rules: Vec<RuleDecl>,
    clause_probes: Vec<ClauseProbe>,
}

fn state_pat_uses_eq_var(sp: &StatePat, vars: &BTreeSet<u32>) -> bool {
    if vars.is_empty() {
        return false;
    }
    match sp {
        StatePat::Unit(_) => false,
        StatePat::Tuple(_, pats) => pats.iter().any(|p| pat_uses_eq_var(p, vars)),
        StatePat::Struct(_, fields) => fields.iter().any(|fp| match fp {
            FieldPat::Named(_, p) => pat_uses_eq_var(p, vars),
            FieldPat::Shorthand(_) | FieldPat::Rest => false,
        }),
    }
}

fn pat_uses_eq_var(pat: &Pat, vars: &BTreeSet<u32>) -> bool {
    if vars.is_empty() {
        return false;
    }
    match pat {
        Pat::EqVar(v) => vars.contains(&v.id),
        Pat::At(_, inner)
        | Pat::Some(inner)
        | Pat::Ok(inner)
        | Pat::Err(inner)
        | Pat::ListSingle(inner) => pat_uses_eq_var(inner, vars),
        Pat::Or(a, b) | Pat::Tuple(a, b) => pat_uses_eq_var(a, vars) || pat_uses_eq_var(b, vars),
        Pat::ListCons { head, tail } => {
            pat_uses_eq_var(head, vars) || pat_uses_eq_var(tail, vars)
        }
        Pat::Ctor { args, .. } => args.iter().any(|a| pat_uses_eq_var(a, vars)),
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
            fields.iter().any(|fp| match fp {
                FieldPat::Named(_, p) => pat_uses_eq_var(p, vars),
                FieldPat::Shorthand(_) | FieldPat::Rest => false,
            })
        }
        _ => false,
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "builds probe RuleDecls for state, tape diffs, lets, and flattened guard conjuncts"
)]
fn build_why_not_probe_plan(
    core_machine: &CoreMachine,
    rule: &RuleDecl,
    param_list: &[(String, TypeExpr)],
    has_args: bool,
) -> WhyNotProbePlan {
    let input_param_ids: BTreeSet<u32> = param_list
        .iter()
        .filter_map(|(n, _)| rule.inputs.get(n).copied())
        .collect();

    let (need_synthetic_state, probe_state_name) = if core_machine.states.is_empty() {
        (false, String::new())
    } else if let Some(unit) = core_machine
        .states
        .iter()
        .find(|v| matches!(v.kind, VariantKind::Unit))
    {
        (false, unit.name.clone())
    } else {
        (true, "__KayoWhyNotProbeState".to_owned())
    };

    let probe_state_trans = rule.state_trans.as_ref().map(|st| StateTrans {
        from: st.from.clone(),
        to: Expr::QualCall {
            ns: core_machine.name.clone(),
            owner: Some(CtorOwner::MachineState),
            op: probe_state_name.clone(),
            builtin: None,
            target: QualTarget::Ctor {
                enum_name: core_machine.name.clone(),
                owner: CtorOwner::MachineState,
                variant: probe_state_name.clone(),
            },
            args: None,
            result_ty: CoreTy::MachineState(MachineRef::plain(core_machine.name.clone())),
        },
    });

    let read_only_diffs: Vec<TapeDiff> = rule
        .diffs
        .iter()
        .map(|d| TapeDiff {
            tape: d.tape.clone(),
            pat: d.pat.clone(),
            after: None,
        })
        .collect();

    let (probe_in, probe_extra) = if has_args {
        (rule.input.clone(), rule.extra_inputs.clone())
    } else {
        (None, Vec::new())
    };

    let mut probe_rules: Vec<RuleDecl> = Vec::new();
    let state_uses_input = rule
        .state_trans
        .as_ref()
        .is_some_and(|st| state_pat_uses_eq_var(&st.from, &input_param_ids));
    let state_probe_name = if probe_state_trans.is_some() && (has_args || !state_uses_input) {
        let pname = "__kayo_why_state".to_owned();
        probe_rules.push(RuleDecl {
            name: pname.clone(),
            inputs: rule.inputs.clone(),
            has_input_parens: true,
            input: probe_in.clone(),
            extra_inputs: probe_extra.clone(),
            state_trans: probe_state_trans.clone(),
            ret_ty: None,
            diffs: Vec::new(),
            where_clauses: Vec::new(),
            ret_expr: None,
            else_of: None,
        });
        Some(pname)
    } else {
        None
    };

    let mut diff_probe_names = Vec::with_capacity(read_only_diffs.len());
    let mut head_uses_input = state_uses_input;
    for idx in 0..read_only_diffs.len() {
        head_uses_input |= pat_uses_eq_var(&read_only_diffs[idx].pat, &input_param_ids);
        if has_args || !head_uses_input {
            let pname = format!("__kayo_why_diff_{idx}");
            probe_rules.push(RuleDecl {
                name: pname.clone(),
                inputs: rule.inputs.clone(),
                has_input_parens: true,
                input: probe_in.clone(),
                extra_inputs: probe_extra.clone(),
                state_trans: probe_state_trans.clone(),
                ret_ty: None,
                diffs: read_only_diffs[..=idx].to_vec(),
                where_clauses: Vec::new(),
                ret_expr: None,
                else_of: None,
            });
            diff_probe_names.push(Some(pname));
        } else {
            diff_probe_names.push(None);
        }
    }

    let mut clause_probes: Vec<ClauseProbe> = Vec::new();
    let mut prior_lets: Vec<WhereClause> = Vec::new();
    let mut tainted_ids: BTreeSet<u32> = input_param_ids;
    let mut conjunct_counter = 0_usize;

    for (wi, clause) in rule.where_clauses.iter().enumerate() {
        match clause {
            WhereClause::Let(pat, expr) => {
                let uses_input = head_uses_input
                    || expr_uses_any_var(expr, &tainted_ids)
                    || pat_uses_eq_var(pat, &tainted_ids);
                if uses_input {
                    collect_pat_var_ids(pat, &mut tainted_ids);
                }
                let can_run = has_args || !uses_input;
                let probe_name = if can_run {
                    let pname = format!("__kayo_why_let_{wi}");
                    let mut wcs = prior_lets.clone();
                    wcs.push(WhereClause::Let(pat.clone(), expr.clone()));
                    probe_rules.push(RuleDecl {
                        name: pname.clone(),
                        inputs: rule.inputs.clone(),
                        has_input_parens: true,
                        input: probe_in.clone(),
                        extra_inputs: probe_extra.clone(),
                        state_trans: probe_state_trans.clone(),
                        ret_ty: None,
                        diffs: read_only_diffs.clone(),
                        where_clauses: wcs,
                        ret_expr: None,
                        else_of: None,
                    });
                    Some(pname)
                } else {
                    None
                };
                if !uses_input || has_args {
                    prior_lets.push(WhereClause::Let(pat.clone(), expr.clone()));
                }
                clause_probes.push(ClauseProbe::Let {
                    clause_index: wi,
                    probe_name,
                    pat_str: pretty_pat(pat),
                    expr_str: pretty_expr(expr),
                });
            }
            WhereClause::Requires(cond) => {
                let mut conjs = Vec::new();
                flatten_and_conjuncts(cond, &mut conjs);
                for conj in conjs {
                    let cidx = conjunct_counter;
                    conjunct_counter += 1;
                    let uses_input = head_uses_input || expr_uses_any_var(&conj, &tainted_ids);
                    let can_run = has_args || !uses_input;
                    let probe_name = if can_run {
                        let pname = format!("__kayo_why_guard_{cidx}");
                        let mut wcs = prior_lets.clone();
                        wcs.push(WhereClause::Requires(conj.clone()));
                        probe_rules.push(RuleDecl {
                            name: pname.clone(),
                            inputs: rule.inputs.clone(),
                            has_input_parens: true,
                            input: probe_in.clone(),
                            extra_inputs: probe_extra.clone(),
                            state_trans: probe_state_trans.clone(),
                            ret_ty: None,
                            diffs: read_only_diffs.clone(),
                            where_clauses: wcs,
                            ret_expr: None,
                            else_of: None,
                        });
                        Some(pname)
                    } else {
                        None
                    };
                    clause_probes.push(ClauseProbe::Guard {
                        conjunct_index: cidx,
                        probe_name,
                        expr_str: pretty_expr(&conj),
                    });
                }
            }
            WhereClause::Emit(_) => {}
        }
    }

    WhyNotProbePlan {
        need_synthetic_state,
        probe_state_name,
        state_probe_name,
        diff_probe_names,
        probe_rules,
        clause_probes,
    }
}

/// Evaluates `rule_name`'s preconditions and individual `&&` guard conjuncts directly against an
/// in-memory `(tapes, state)` pair using `core_eval` with bounded fuel.
///
/// # Errors
///
/// Returns [`SlicingError`] if `machine` is unknown or probe program construction fails.
pub fn why_not_rule_on_state(
    core: &CoreProgram,
    machine: &str,
    tapes: &BTreeMap<String, Val>,
    state: &Val,
    rule_name: &str,
    input_args: Option<&[Val]>,
) -> Result<WhyNotRuleResult, SlicingError> {
    let core_machine = resolve_machine(core, machine)?;
    let Some(rule) = core_machine.rules.iter().find(|r| r.name == rule_name) else {
        return Ok(WhyNotRuleResult {
            machine: core_machine.name.clone(),
            step: 0,
            rule_name: rule_name.to_owned(),
            verdict: WhyNotRuleVerdict::RuleNotFound,
            guard_checks: Vec::new(),
        });
    };

    let param_list: Vec<(String, TypeExpr)> = rule
        .input
        .iter()
        .chain(&rule.extra_inputs)
        .cloned()
        .collect();
    let has_args = match input_args {
        Some(args) if args.len() == param_list.len() => true,
        Some(args) => {
            return Err(SlicingError::Eval(format!(
                "rule `{rule_name}` expects {} input arg(s), got {}",
                param_list.len(),
                args.len()
            )));
        }
        None => param_list.is_empty(),
    };
    let supplied_args: Vec<Val> = input_args.map_or_else(Vec::new, ToOwned::to_owned);

    let plan = build_why_not_probe_plan(core_machine, rule, &param_list, has_args);
    let machine_name = core_machine.name.clone();
    let need_synthetic_state = plan.need_synthetic_state;
    let probe_state_name = plan.probe_state_name;
    let probe_rules = plan.probe_rules;
    let probe_core = Box::new(
        core.try_reseal_without_smt_plan(|d| {
            d.tests.clear();
            d.modules.clear();
            d.decl_modules = super::core_ir::DeclModules::default();
            if let Some(m) = d.machines.iter_mut().find(|m| m.name == machine_name) {
                if need_synthetic_state {
                    m.states.push(VariantDecl {
                        name: probe_state_name,
                        is_terminal: false,
                        kind: VariantKind::Unit,
                    });
                }
                m.rules.extend(probe_rules);
            }
        })
        .map_err(|e| SlicingError::Eval(format!("failed to reseal why_not_rule probes: {e}")))?,
    );

    let prepared = Box::new(PreparedProgram::new(&probe_core));
    let limits = NormativeLimits {
        machine_steps: 256,
        call_depth: 64,
        call_fuel: DEFAULT_SLICE_EVAL_FUEL,
    };
    let base_session = Box::new(
        MachineSession::from_state(
            &prepared,
            &core_machine.name,
            tapes.clone(),
            state.clone(),
            limits,
        )
        .map_err(|e| {
            SlicingError::Eval(format!("failed to initialize why_not_rule session: {e:?}"))
        })?,
    );

    Ok(run_why_not_probes(
        &base_session,
        core_machine,
        rule,
        tapes,
        state,
        plan.state_probe_name.as_deref(),
        &plan.diff_probe_names,
        plan.clause_probes,
        &param_list,
        has_args,
        &supplied_args,
    ))
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "separated probe execution to keep stack frames small"
)]
fn run_why_not_probes(
    base_session: &MachineSession<'_>,
    core_machine: &CoreMachine,
    rule: &RuleDecl,
    tapes: &BTreeMap<String, Val>,
    state: &Val,
    state_probe_name: Option<&str>,
    diff_probe_names: &[Option<String>],
    clause_probes: Vec<ClauseProbe>,
    param_list: &[(String, TypeExpr)],
    has_args: bool,
    supplied_args: &[Val],
) -> WhyNotRuleResult {
    let rule_name = &rule.name;
    let probe_args = || {
        if has_args {
            supplied_args.to_vec()
        } else {
            Vec::new()
        }
    };
    let mut skipped_for_inputs = false;

    // 1. Check typestate `From` pattern.
    if let Some(st) = &rule.state_trans {
        if let Some(pname) = state_probe_name {
            let mut s = base_session.fork();
            if s.fire(pname, probe_args()).is_err() {
                return WhyNotRuleResult {
                    machine: core_machine.name.clone(),
                    step: 0,
                    rule_name: rule_name.clone(),
                    verdict: WhyNotRuleVerdict::StateMismatch {
                        expected_state: pretty_state_pat(&st.from),
                        actual_state: itf_value(state),
                    },
                    guard_checks: Vec::new(),
                };
            }
        } else {
            skipped_for_inputs = true;
        }
    }

    // 2. Check each tape `before` pattern in order.
    for (idx, maybe_pname) in diff_probe_names.iter().enumerate() {
        let Some(pname) = maybe_pname else {
            skipped_for_inputs = true;
            continue;
        };
        let mut s = base_session.fork();
        if s.fire(pname, probe_args()).is_err() {
            let diff = &rule.diffs[idx];
            let actual_val = tapes.get(&diff.tape).map_or(Value::Null, itf_value);
            return WhyNotRuleResult {
                machine: core_machine.name.clone(),
                step: 0,
                rule_name: rule_name.clone(),
                verdict: WhyNotRuleVerdict::TapePatternMismatch {
                    tape: diff.tape.clone(),
                    expected_pattern: pretty_pat(&diff.pat),
                    actual_value: actual_val,
                },
                guard_checks: Vec::new(),
            };
        }
    }

    // Collect readable bindings for GuardFalse diagnostics (tapes + state + pattern vars + args).
    let actual_bindings = collect_readable_bindings(rule, tapes, state, param_list, supplied_args);

    // 3. Evaluate `let` clauses and flattened `&&` guard conjuncts via `core_eval`.
    let mut guard_checks: Vec<GuardConjunctCheck> = Vec::new();
    let mut first_guard_fail: Option<(usize, String, Option<String>)> = None;

    for probe in clause_probes {
        match probe {
            ClauseProbe::Let {
                clause_index,
                probe_name,
                pat_str,
                expr_str,
            } => {
                let Some(pname) = probe_name else {
                    skipped_for_inputs = true;
                    continue;
                };
                let mut s = base_session.fork();
                match s.fire(&pname, probe_args()) {
                    Ok(_) => {}
                    Err(EvalOutcome::Refused(refusal_code))
                        if refusal_code == "input-rule-not-enabled" =>
                    {
                        if first_guard_fail.is_some() {
                            break;
                        }
                        return WhyNotRuleResult {
                            machine: core_machine.name.clone(),
                            step: 0,
                            rule_name: rule_name.clone(),
                            verdict: WhyNotRuleVerdict::LetPatternMismatch {
                                clause_index,
                                pattern: pat_str,
                                expr: expr_str,
                                detail: None,
                            },
                            guard_checks,
                        };
                    }
                    Err(other) => {
                        if first_guard_fail.is_some() {
                            break;
                        }
                        return WhyNotRuleResult {
                            machine: core_machine.name.clone(),
                            step: 0,
                            rule_name: rule_name.clone(),
                            verdict: WhyNotRuleVerdict::LetPatternMismatch {
                                clause_index,
                                pattern: pat_str,
                                expr: expr_str,
                                detail: Some(format!("{other:?}")),
                            },
                            guard_checks,
                        };
                    }
                }
            }
            ClauseProbe::Guard {
                conjunct_index,
                probe_name,
                expr_str,
            } => {
                let Some(pname) = probe_name else {
                    skipped_for_inputs = true;
                    guard_checks.push(GuardConjunctCheck {
                        conjunct_index,
                        expr: expr_str,
                        passed: None,
                        detail: Some("requires input arguments".to_owned()),
                    });
                    continue;
                };
                let mut s = base_session.fork();
                match s.fire(&pname, probe_args()) {
                    Ok(_) => {
                        guard_checks.push(GuardConjunctCheck {
                            conjunct_index,
                            expr: expr_str,
                            passed: Some(true),
                            detail: None,
                        });
                    }
                    Err(EvalOutcome::Refused(refusal_code))
                        if refusal_code == "input-rule-not-enabled" =>
                    {
                        guard_checks.push(GuardConjunctCheck {
                            conjunct_index,
                            expr: expr_str.clone(),
                            passed: Some(false),
                            detail: None,
                        });
                        if first_guard_fail.is_none() {
                            first_guard_fail = Some((conjunct_index, expr_str, None));
                        }
                    }
                    Err(other) => {
                        let detail = format!("{other:?}");
                        guard_checks.push(GuardConjunctCheck {
                            conjunct_index,
                            expr: expr_str.clone(),
                            passed: Some(false),
                            detail: Some(detail.clone()),
                        });
                        if first_guard_fail.is_none() {
                            first_guard_fail = Some((conjunct_index, expr_str, Some(detail)));
                        }
                    }
                }
            }
        }
    }

    let verdict = if let Some((conjunct_index, expr, eval_detail)) = first_guard_fail {
        WhyNotRuleVerdict::GuardFalse {
            conjunct_index,
            expr,
            actual_bindings,
            eval_detail,
        }
    } else if skipped_for_inputs || (!has_args && !param_list.is_empty()) {
        WhyNotRuleVerdict::NeedsInputArgs {
            required_params: param_list.iter().map(|(n, _)| n.clone()).collect(),
        }
    } else {
        WhyNotRuleVerdict::RuleEnabled
    };

    WhyNotRuleResult {
        machine: core_machine.name.clone(),
        step: 0,
        rule_name: rule_name.clone(),
        verdict,
        guard_checks,
    }
}

fn expr_uses_any_var(expr: &Expr, vars: &BTreeSet<u32>) -> bool {
    if vars.is_empty() {
        return false;
    }
    match expr {
        Expr::Var(v, _) => vars.contains(&v.id),
        Expr::Quantifier { list_id, pred, .. } => {
            vars.contains(&list_id.id) || expr_uses_any_var(pred, vars)
        }
        _ => {
            let mut found = false;
            for_each_child(expr, &mut |child| {
                if !found && expr_uses_any_var(child, vars) {
                    found = true;
                }
            });
            found
        }
    }
}

fn collect_pat_var_ids(pat: &Pat, out: &mut BTreeSet<u32>) {
    match pat {
        Pat::Bind(v) => {
            out.insert(v.id);
        }
        Pat::At(v, inner) => {
            out.insert(v.id);
            collect_pat_var_ids(inner, out);
        }
        Pat::Or(a, b) | Pat::Tuple(a, b) => {
            collect_pat_var_ids(a, out);
            collect_pat_var_ids(b, out);
        }
        Pat::Some(p) | Pat::Ok(p) | Pat::Err(p) | Pat::ListSingle(p) => {
            collect_pat_var_ids(p, out);
        }
        Pat::ListCons { head, tail } => {
            collect_pat_var_ids(head, out);
            collect_pat_var_ids(tail, out);
        }
        Pat::Ctor { args, .. } => {
            for a in args {
                collect_pat_var_ids(a, out);
            }
        }
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
            for fp in fields {
                match fp {
                    FieldPat::Named(_, p) => collect_pat_var_ids(p, out),
                    FieldPat::Shorthand(v) => {
                        out.insert(v.id);
                    }
                    FieldPat::Rest => {}
                }
            }
        }
        Pat::Bits(bfs) => {
            for bf in bfs {
                if let BitField::Var { name, .. } = bf {
                    out.insert(name.id);
                }
            }
        }
        _ => {}
    }
}

fn collect_readable_bindings(
    rule: &RuleDecl,
    tapes: &BTreeMap<String, Val>,
    state: &Val,
    param_list: &[(String, TypeExpr)],
    supplied_args: &[Val],
) -> BTreeMap<String, Value> {
    let mut bindings = BTreeMap::new();
    for (k, v) in tapes {
        bindings.insert(k.clone(), itf_value(v));
    }
    if *state != Val::Unit {
        bindings.insert(STATE_DIM.to_owned(), itf_value(state));
    }
    if let Some(st) = &rule.state_trans {
        extract_state_pat_bindings(&st.from, state, &mut bindings);
    }
    for diff in &rule.diffs {
        if let Some(tv) = tapes.get(&diff.tape) {
            extract_pat_bindings(&diff.pat, tv, &mut bindings);
        }
    }
    for ((pname, _), arg_v) in param_list.iter().zip(supplied_args) {
        bindings.insert(pname.clone(), itf_value(arg_v));
    }
    bindings
}

fn extract_state_pat_bindings(sp: &StatePat, state: &Val, out: &mut BTreeMap<String, Value>) {
    match (sp, state) {
        (StatePat::Tuple(_, pats), Val::Ctor(cv)) => {
            for (p, v) in pats.iter().zip(&cv.args) {
                extract_pat_bindings(p, v, out);
            }
        }
        (StatePat::Struct(_, fps), Val::CtorStruct(csv)) => {
            extract_field_pat_bindings(fps, &csv.fields, out);
        }
        _ => {}
    }
}

fn extract_field_pat_bindings(
    fps: &[FieldPat],
    fields: &BTreeMap<String, Val>,
    out: &mut BTreeMap<String, Value>,
) {
    for fp in fps {
        match fp {
            FieldPat::Named(name, p) => {
                if let Some(v) = fields.get(name) {
                    extract_pat_bindings(p, v, out);
                }
            }
            FieldPat::Shorthand(v) => {
                if let Some(val) = fields.get(&v.name_hint) {
                    out.insert(v.name_hint.clone(), itf_value(val));
                }
            }
            FieldPat::Rest => {}
        }
    }
}

fn extract_pat_bindings(pat: &Pat, val: &Val, out: &mut BTreeMap<String, Value>) {
    match (pat, val) {
        (Pat::Bind(v), val) => {
            out.insert(v.name_hint.clone(), itf_value(val));
        }
        (Pat::At(v, inner), val) => {
            out.insert(v.name_hint.clone(), itf_value(val));
            extract_pat_bindings(inner, val, out);
        }
        (Pat::Some(p), Val::Some(v)) | (Pat::Ok(p), Val::Ok(v)) | (Pat::Err(p), Val::Err(v)) => {
            extract_pat_bindings(p, v, out);
        }
        (Pat::Tuple(p1, p2), Val::Tuple(v1, v2)) => {
            extract_pat_bindings(p1, v1, out);
            extract_pat_bindings(p2, v2, out);
        }
        (Pat::Ctor { args, .. }, Val::Ctor(cv)) => {
            for (p, v) in args.iter().zip(&cv.args) {
                extract_pat_bindings(p, v, out);
            }
        }
        (Pat::CtorStruct { fields, .. }, Val::CtorStruct(csv)) => {
            extract_field_pat_bindings(fields, &csv.fields, out);
        }
        (Pat::Struct { fields, .. }, Val::Struct(sv)) => {
            extract_field_pat_bindings(fields, &sv.fields, out);
        }
        (Pat::ListSingle(p), Val::List(vs)) if vs.len() == 1 => {
            extract_pat_bindings(p, &vs[0], out);
        }
        (Pat::ListCons { head, tail }, Val::List(vs)) if !vs.is_empty() => {
            extract_pat_bindings(head, &vs[0], out);
            let rest = Val::List(vs[1..].to_vec().into());
            extract_pat_bindings(tail, &rest, out);
        }
        _ => {}
    }
}

// ============================================================================
// Core/Trace Resolution & Decoding Helpers
// ============================================================================

fn root_dim_name(dim_path: &str) -> &str {
    if dim_path == STATE_DIM || dim_path.starts_with("kayo::state.") {
        return STATE_DIM;
    }
    dim_path.split('.').next().unwrap_or(dim_path)
}

fn resolve_machine<'a>(core: &'a CoreProgram, name: &str) -> Result<&'a CoreMachine, SlicingError> {
    if let Some(exact) = core.machines.iter().find(|m| m.name == name) {
        return Ok(exact);
    }
    let mut matches = core.machines.iter().filter(|m| m.source_name() == name);
    if let (Some(only), None) = (matches.next(), matches.next()) {
        return Ok(only);
    }
    Err(SlicingError::UnknownMachine(name.to_owned()))
}

fn machine_type_name(ty: &TypeExpr) -> Option<&str> {
    match ty {
        TypeExpr::Named(name, _) => Some(name.as_str()),
        TypeExpr::MachineStates(inner, _) => machine_type_name(inner),
        _ => None,
    }
}

fn resolve_refinement_parts<'a>(
    core: &'a CoreProgram,
    refinement_name: &str,
) -> Result<(&'a CoreMachine, &'a CoreMachine, &'a FnDecl), SlicingError> {
    let r = core
        .refinements
        .iter()
        .find(|r| r.name == refinement_name)
        .ok_or_else(|| SlicingError::UnknownRefinement(refinement_name.to_owned()))?;
    let map_name = match &r.map_expr {
        Some(Expr::Const(name, _)) => name.as_str(),
        _ => return Err(SlicingError::MissingRefinementMap(refinement_name.to_owned())),
    };
    let map_fn = core
        .fns
        .iter()
        .find(|f| f.name == map_name)
        .ok_or_else(|| SlicingError::MissingRefinementMap(refinement_name.to_owned()))?;
    let imp_name = machine_type_name(&r.impl_ty)
        .ok_or_else(|| SlicingError::UnknownMachine(format!("{:?}", r.impl_ty)))?;
    let spec_name = machine_type_name(&r.spec_ty)
        .ok_or_else(|| SlicingError::UnknownMachine(format!("{:?}", r.spec_ty)))?;
    let imp_machine = resolve_machine(core, imp_name)?;
    let spec_machine = resolve_machine(core, spec_name)?;
    Ok((imp_machine, spec_machine, map_fn))
}

fn decode_step_state(
    core: &CoreProgram,
    machine: &CoreMachine,
    step: &NormalizedStep,
) -> Result<(BTreeMap<String, Val>, Val), SlicingError> {
    let mut tapes = BTreeMap::new();
    for tape in &machine.tapes {
        let raw = step.state_vars.get(&tape.name).ok_or_else(|| {
            SlicingError::Eval(format!(
                "missing tape `{}` at step {} for machine `{}`",
                tape.name, step.step, machine.name
            ))
        })?;
        let val = decode_itf_value(core, &tape.ty, raw).map_err(|d| {
            SlicingError::Eval(format!("failed to decode tape `{}`: {d}", tape.name))
        })?;
        tapes.insert(tape.name.clone(), val);
    }
    let state = if machine.states.is_empty() {
        Val::Unit
    } else {
        let raw_st = step.state_vars.get(STATE_DIM).ok_or_else(|| {
            SlicingError::Eval(format!(
                "missing `{STATE_DIM}` at step {} for stateful machine `{}`",
                step.step, machine.name
            ))
        })?;
        decode_itf_variant(core, &machine.name, &machine.states, (&[], &[]), raw_st).map_err(
            |d| SlicingError::Eval(format!("failed to decode `{STATE_DIM}`: {d}")),
        )?
    };
    Ok((tapes, state))
}

fn decode_first_event(core: &CoreProgram, machine: &CoreMachine, step: &NormalizedStep) -> Val {
    let Some(ev_ty) = &machine.emits else {
        return Val::None;
    };
    let Some(first) = step.events.first() else {
        return Val::None;
    };
    decode_itf_value(core, ev_ty, first).map_or(Val::None, |v| Val::Some(Box::new(v)))
}

fn decode_spec_snapshot(
    core: &CoreProgram,
    machine: &CoreMachine,
    snap: &SpecStateSnapshot,
) -> Result<(BTreeMap<String, Val>, Val), SlicingError> {
    let mut tapes = BTreeMap::new();
    for tape in &machine.tapes {
        let raw = snap.tapes.get(&tape.name).ok_or_else(|| {
            SlicingError::Eval(format!(
                "spec snapshot missing tape `{}` for machine `{}`",
                tape.name, machine.name
            ))
        })?;
        let val = decode_itf_value(core, &tape.ty, raw).map_err(|d| {
            SlicingError::Eval(format!("failed to decode spec tape `{}`: {d}", tape.name))
        })?;
        tapes.insert(tape.name.clone(), val);
    }
    let state = if machine.states.is_empty() {
        Val::Unit
    } else {
        let fallback = json!({ "tag": snap.state, "value": { "#tup": [] } });
        let raw_st = snap.state_value.as_ref().unwrap_or(&fallback);
        decode_itf_variant(core, &machine.name, &machine.states, (&[], &[]), raw_st).map_err(
            |d| SlicingError::Eval(format!("failed to decode spec state: {d}")),
        )?
    };
    Ok((tapes, state))
}

// ============================================================================
// Pretty-Printers for CoreExpr, Pat, and StatePat
// ============================================================================

/// Renders a [`CoreExpr`](Expr) into concise, deterministic Kayo-like expression text.
#[must_use]
#[expect(clippy::too_many_lines, reason = "exhaustive formatting over CoreExpr variants")]
pub fn pretty_expr(expr: &Expr) -> String {
    match expr {
        Expr::Unit(_) => "()".to_owned(),
        Expr::Int(n, _) => n.to_string(),
        Expr::BigInt(s, _) => s.clone(),
        Expr::Float(w, bits, _) => match w {
            super::core_ir::FloatWidth::F32 => {
                #[expect(clippy::cast_possible_truncation, reason = "F32 occupies low 32 bits")]
                let f = f32::from_bits(*bits as u32);
                format!("{f}f32")
            }
            super::core_ir::FloatWidth::F64 => format!("{}f64", f64::from_bits(*bits)),
        },
        Expr::Bool(b, _) => b.to_string(),
        Expr::Str(s, _) => format!("{s:?}"),
        Expr::Var(v, _) => v.name_hint.clone(),
        Expr::Const(c, _) => c.clone(),
        Expr::ConstParam { name, .. } => name.clone(),
        Expr::Coerce { value, ns, op, .. } => format!("{ns}::{op}({})", pretty_expr(value)),
        Expr::Tuple(a, b, _) => format!("({}, {})", pretty_expr(a), pretty_expr(b)),
        Expr::Quantifier {
            universal,
            var,
            list_id,
            pred,
            ..
        } => {
            let kw = if *universal { "forall" } else { "exists" };
            format!("{kw} {} in {}. {}", var.name_hint, list_id.name_hint, pretty_expr(pred))
        }
        Expr::Some(e, _) => format!("Some({})", pretty_expr(e)),
        Expr::None(_) => "None".to_owned(),
        Expr::Ok(e, _) => format!("Ok({})", pretty_expr(e)),
        Expr::Err(e, _) => format!("Err({})", pretty_expr(e)),
        Expr::MachineInit {
            machine, fields, ..
        } => format!("{machine}::init({{{}}})", fmt_named_exprs(fields)),
        Expr::MachineRun {
            machine, fields, ..
        } => format!("{machine}::run({{{}}})", fmt_named_exprs(fields)),
        Expr::ListFold {
            list,
            init,
            acc_var,
            elem_var,
            body,
            ..
        } => format!(
            "List::fold({}, {}, |{}, {}| {})",
            pretty_expr(list),
            pretty_expr(init),
            acc_var.name_hint,
            elem_var.name_hint,
            pretty_expr(body)
        ),
        Expr::QualCall { ns, op, args, .. } => match args {
            None => format!("{ns}::{op}"),
            Some(es) => format!("{ns}::{op}({})", fmt_expr_list(es)),
        },
        Expr::CtorStruct {
            enum_name,
            variant,
            fields,
            ..
        } => format!("{enum_name}::{variant} {{ {} }}", fmt_named_exprs(fields)),
        Expr::StructLit {
            name, base, fields, ..
        } => {
            let mut parts = Vec::new();
            if let Some(b) = base {
                parts.push(format!("..{}", pretty_expr(b)));
            }
            for (k, v) in fields {
                parts.push(format!("{k}: {}", pretty_expr(v)));
            }
            format!("new {name} {{ {} }}", parts.join(", "))
        }
        Expr::List(es, _) => format!("[{}]", fmt_expr_list(es)),
        Expr::ListCons { head, tail, .. } => {
            format!("[{}, {} @ ..]", pretty_expr(head), pretty_expr(tail))
        }
        Expr::Call { callee, args, .. } => format!("{callee}({})", fmt_expr_list(args)),
        Expr::MethodCall {
            base, method, args, ..
        } => format!("{}.{method}({})", pretty_expr(base), fmt_expr_list(args)),
        Expr::Field { base, field, .. } => format!("{}.{field}", pretty_expr(base)),
        Expr::Try(e, _, _) => format!("{}?", pretty_expr(e)),
        Expr::Assert { cond, rest, .. } => match rest {
            Some(r) => format!("assert({}). {}", pretty_expr(cond), pretty_expr(r)),
            None => format!("assert({})", pretty_expr(cond)),
        },
        Expr::Let {
            pat, value, body, ..
        } => format!(
            "let {} = {}; {}",
            pretty_pat(pat),
            pretty_expr(value),
            pretty_expr(body)
        ),
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => format!(
            "if {} {{ {} }} else {{ {} }}",
            pretty_expr(cond),
            pretty_expr(then_br),
            pretty_expr(else_br)
        ),
        Expr::Match {
            scrutinee, arms, ..
        } => {
            let mut s = format!("match {} {{ ", pretty_expr(scrutinee));
            for (i, (p, b)) in arms.iter().enumerate() {
                if i > 0 {
                    s.push_str(", ");
                }
                let _ = write!(s, "{} => {}", pretty_pat(p), pretty_expr(b));
            }
            s.push_str(" }");
            s
        }
        Expr::TemporalMatch { trace, .. } => format!("match {} {{ ... }}", pretty_expr(trace)),
        Expr::Unary { op, expr, .. } => {
            let sym = match op {
                UnOp::Not => "!",
                UnOp::Neg => "-",
            };
            format!("{sym}{}", pretty_expr(expr))
        }
        Expr::Binary { op, lhs, rhs, .. } => {
            let sym = match op {
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::Mul => "*",
                BinOp::Div => "/",
                BinOp::Rem => "%",
                BinOp::BitAnd => "&",
                BinOp::BitOr => "|",
                BinOp::BitXor => "^",
                BinOp::Shl => "<<",
                BinOp::Shr => ">>",
                BinOp::Concat => "++",
                BinOp::Eq => "==",
                BinOp::Ne => "!=",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                BinOp::And => "&&",
                BinOp::Or => "||",
                BinOp::Implies => "==>",
            };
            format!("{} {sym} {}", pretty_expr(lhs), pretty_expr(rhs))
        }
        Expr::IsPat { expr, pat, .. } => format!("{} is {}", pretty_expr(expr), pretty_pat(pat)),
    }
}

fn fmt_expr_list(es: &[Expr]) -> String {
    es.iter().map(pretty_expr).collect::<Vec<_>>().join(", ")
}

fn fmt_named_exprs(fields: &[(String, Expr)]) -> String {
    fields
        .iter()
        .map(|(k, v)| format!("{k}: {}", pretty_expr(v)))
        .collect::<Vec<_>>()
        .join(", ")
}

/// Renders a [`Pat`] into concise Kayo-like pattern text.
#[must_use]
pub fn pretty_pat(pat: &Pat) -> String {
    match pat {
        Pat::Wild => "_".to_owned(),
        Pat::Int(n) => n.to_string(),
        Pat::BigZ(n) => n.to_string(),
        Pat::U256(n) => n.to_dec_string(),
        Pat::Float(w, bits) => match w {
            super::core_ir::FloatWidth::F32 => {
                #[expect(clippy::cast_possible_truncation, reason = "F32 occupies low 32 bits")]
                let f = f32::from_bits(*bits as u32);
                format!("{f}f32")
            }
            super::core_ir::FloatWidth::F64 => format!("{}f64", f64::from_bits(*bits)),
        },
        Pat::Bool(b) => b.to_string(),
        Pat::Str(s) => format!("{s:?}"),
        Pat::Bind(v) | Pat::EqVar(v) => v.name_hint.clone(),
        Pat::At(v, inner) => format!("{} @ {}", v.name_hint, pretty_pat(inner)),
        Pat::Or(a, b) => format!("{} | {}", pretty_pat(a), pretty_pat(b)),
        Pat::Some(p) => format!("Some({})", pretty_pat(p)),
        Pat::None => "None".to_owned(),
        Pat::Ok(p) => format!("Ok({})", pretty_pat(p)),
        Pat::Err(p) => format!("Err({})", pretty_pat(p)),
        Pat::Tuple(a, b) => format!("({}, {})", pretty_pat(a), pretty_pat(b)),
        Pat::Ctor {
            enum_name,
            variant,
            args,
            ..
        } => {
            if args.is_empty() {
                format!("{enum_name}::{variant}")
            } else {
                let ps = args.iter().map(pretty_pat).collect::<Vec<_>>().join(", ");
                format!("{enum_name}::{variant}({ps})")
            }
        }
        Pat::CtorStruct {
            enum_name,
            variant,
            fields,
            ..
        } => format!("{enum_name}::{variant} {{ {} }}", fmt_field_pats(fields)),
        Pat::Struct { name, fields } => match name {
            Some(n) => format!("{n} {{ {} }}", fmt_field_pats(fields)),
            None => format!("{{ {} }}", fmt_field_pats(fields)),
        },
        Pat::Bits(bfs) => {
            let items: Vec<String> = bfs
                .iter()
                .map(|bf| match bf {
                    BitField::Lit { value, width } => format!("{value}:{width}"),
                    BitField::Var { name, width } => format!("{}:{width}", name.name_hint),
                })
                .collect();
            format!("bits![{}]", items.join(", "))
        }
        Pat::ListEmpty => "[]".to_owned(),
        Pat::ListSingle(p) => format!("[{}]", pretty_pat(p)),
        Pat::ListCons { head, tail } => format!("[{}, {} @ ..]", pretty_pat(head), pretty_pat(tail)),
    }
}

fn fmt_field_pats(fields: &[FieldPat]) -> String {
    fields
        .iter()
        .map(|fp| match fp {
            FieldPat::Named(k, p) => format!("{k}: {}", pretty_pat(p)),
            FieldPat::Shorthand(v) => v.name_hint.clone(),
            FieldPat::Rest => "..".to_owned(),
        })
        .collect::<Vec<_>>()
        .join(", ")
}

/// Renders a [`StatePat`] into concise Kayo-like typestate pattern text.
#[must_use]
pub fn pretty_state_pat(sp: &StatePat) -> String {
    match sp {
        StatePat::Unit(s) => s.clone(),
        StatePat::Tuple(s, pats) => {
            let ps = pats.iter().map(pretty_pat).collect::<Vec<_>>().join(", ");
            format!("{s}({ps})")
        }
        StatePat::Struct(s, fields) => format!("{s} {{ {} }}", fmt_field_pats(fields)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::core_eval::{MachineTraceRecorder, TraceAction};
    use crate::lang::core_ir::IntWidth;
    use crate::lang::elaborate_spec;
    use crate::lang::itf_replay::{ReplayAction, ReplayItfMeta, export_replay_itf_json};
    use crate::lang::kayotrc::{KayotrcWriteInput, write_kayotrc_bytes};

    const fn u64v(n: i128) -> Val {
        Val::Int(IntWidth::U64, n)
    }

    const SLICE_SPEC: &str = "
        machine Pipeline {
            tapes {
                a: U64,
                b: U64,
                out: U64,
                gate: U64,
                flag: Bool,
            }
            states { Idle, Running, Done, }
            rule boot(): Idle -> Running {
                gate: _ => 1,
            }
            rule set_a(v: U64): Running -> Running {
                a: _ => v,
            }
            rule set_b(v: U64): Running -> Running {
                b: _ => v,
            }
            rule combine(): Running -> Running {
                a: av,
                b: bv,
                out: _ => av + bv,
                flag: _ => if av > 10 { true } else { false },
            } where {
                requires gate > 0 && av < 100;
            }
            rule finish(): Running -> Done {
                out: o,
            } where {
                requires o >= 20 && gate == 1;
            }
        }
    ";

    fn build_pipeline_engines() -> (CoreProgram, Vec<TraceEngine>) {
        let core = elaborate_spec(SLICE_SPEC).expect("elaborate pipeline spec");
        let init_tapes = BTreeMap::from([
            ("a".to_owned(), u64v(0)),
            ("b".to_owned(), u64v(0)),
            ("out".to_owned(), u64v(0)),
            ("gate".to_owned(), u64v(0)),
            ("flag".to_owned(), Val::Bool(false)),
        ]);
        let actions = vec![
            ReplayAction::invoke("boot", vec![]),            // step 1: gate=1, Running
            ReplayAction::invoke("set_a", vec![u64v(12)]),    // step 2: a=12
            ReplayAction::invoke("set_b", vec![u64v(5)]),     // step 3: b=5
            ReplayAction::invoke("combine", vec![]),          // step 4: out=17, flag=true
        ];
        let trace_actions: Vec<TraceAction<'_>> =
            actions.iter().map(ReplayAction::to_trace_action).collect();
        let recorder = MachineTraceRecorder::record(
            &core,
            "Pipeline",
            init_tapes.clone(),
            &trace_actions,
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        );
        let meta = ReplayItfMeta::from_run(
            &core,
            "Pipeline",
            init_tapes,
            None,
            NormativeLimits::DEFAULT,
            actions,
            BTreeMap::new(),
        )
        .expect("meta");
        let itf = export_replay_itf_json(&recorder, &meta);
        let ktrc_bytes =
            write_kayotrc_bytes(&KayotrcWriteInput::from_recorder_and_meta(&recorder, &meta))
                .expect("ktrc");

        let engines = vec![
            TraceEngine::from_itf_json(itf).expect("itf engine"),
            TraceEngine::from_ktrc_bytes(ktrc_bytes).expect("ktrc engine"),
        ];
        (core, engines)
    }

    #[test]
    fn static_deps_separate_prod_deps_from_expl_deps() {
        let core = elaborate_spec(SLICE_SPEC).expect("spec");
        let machine = resolve_machine(&core, "Pipeline").expect("machine");
        let deps = extract_machine_deps(machine);
        let combine = deps.rules.get("combine").expect("combine rule");

        // `out: _ => av + bv` has ProdDeps={a, b}, while `gate` and `kayo::state` are ExplDeps only.
        let out_deps = combine.targets.get("out").expect("out target");
        assert_eq!(
            out_deps.prod_deps,
            BTreeSet::from(["a".to_owned(), "b".to_owned()])
        );
        assert!(out_deps.expl_deps.contains("gate"));
        assert!(out_deps.expl_deps.contains(STATE_DIM));
        assert!(!out_deps.expl_deps.contains("a"));
        assert!(!out_deps.expl_deps.contains("b"));

        // `flag: _ => if av > 10 { true } else { false }` reads `av` ONLY in `if` condition!
        let flag_deps = combine.targets.get("flag").expect("flag target");
        assert!(flag_deps.prod_deps.is_empty());
        assert!(flag_deps.expl_deps.contains("a"));
        assert!(flag_deps.expl_deps.contains("gate"));
        assert!(flag_deps.expl_deps.contains(STATE_DIM));
    }

    #[test]
    fn thin_slice_walks_prod_deps_and_lazily_expands_expl_deps_on_itf_and_ktrc() {
        let (core, mut engines) = build_pipeline_engines();

        for engine in &mut engines {
            // Default thin slice (ProdDeps only) from (step 4, "out"):
            // Should visit (4, out) -> (2, a), (3, b) and NOT pull in (1, gate) or (1, kayo::state).
            let thin = thin_slice(
                engine,
                &core,
                "Pipeline",
                4,
                "out",
                &ThinSliceOptions::default(),
            )
            .expect("thin slice");
            assert!(!thin.truncated);
            let coords: BTreeSet<(usize, String)> =
                thin.nodes.iter().map(|n| (n.step, n.dim.clone())).collect();
            assert_eq!(
                coords,
                BTreeSet::from([
                    (4, "out".to_owned()),
                    (2, "a".to_owned()),
                    (3, "b".to_owned()),
                ])
            );
            // Explanatory deps are still advertised on the seed node for lazy expansion!
            assert!(thin.nodes[0].expl_deps.contains(&"gate".to_owned()));

            // With include_explanatory = true, `(1, "gate")` and `(1, "kayo::state")` appear!
            let full = thin_slice(
                engine,
                &core,
                "Pipeline",
                4,
                "out",
                &ThinSliceOptions {
                    include_explanatory: true,
                    ..ThinSliceOptions::default()
                },
            )
            .expect("explanatory slice");
            let full_coords: BTreeSet<(usize, String)> =
                full.nodes.iter().map(|n| (n.step, n.dim.clone())).collect();
            assert!(full_coords.contains(&(1, "gate".to_owned())));
            assert!(full_coords.contains(&(1, STATE_DIM.to_owned())));

            // Hard bound `max_nodes = 2` truncates deterministically with ZERO dangling edges.
            let capped = thin_slice(
                engine,
                &core,
                "Pipeline",
                4,
                "out",
                &ThinSliceOptions {
                    max_depth: 10,
                    max_nodes: 2,
                    include_explanatory: false,
                },
            )
            .expect("capped slice");
            assert!(capped.truncated);
            assert_eq!(capped.nodes.len(), 2);
            let capped_coords: BTreeSet<(usize, &str)> = capped
                .nodes
                .iter()
                .map(|n| (n.step, n.dim.as_str()))
                .collect();
            for e in &capped.edges {
                assert!(
                    capped_coords.contains(&(e.from_step, e.from_dim.as_str()))
                        && capped_coords.contains(&(e.to_step, e.to_dim.as_str())),
                    "dangling SliceEdge {e:?} not in emitted nodes {capped_coords:?}"
                );
            }

            // Roundtrip JSON serialization check for WP3 compatibility.
            let json = serde_json::to_string(&thin).expect("serialize");
            let back: ThinSliceResult = serde_json::from_str(&json).expect("deserialize");
            assert_eq!(thin, back);
        }
    }

    #[test]
    fn why_value_explains_defining_step_and_immediate_prod_deps() {
        let (core, mut engines) = build_pipeline_engines();
        for engine in &mut engines {
            let why = why_value(engine, &core, "Pipeline", 4, "out").expect("why_value");
            assert_eq!(why.defining_step, 4);
            assert_eq!(why.rule, "combine");
            assert_eq!(why.old_value, Some(json!({ "#bigint": "0" })));
            assert_eq!(why.new_value, Some(json!({ "#bigint": "17" })));
            let prod_map: BTreeMap<&str, (&Option<Value>, Option<usize>)> = why
                .prod_dep_values
                .iter()
                .map(|d| (d.dim.as_str(), (&d.value, d.defined_at_step)))
                .collect();
            assert_eq!(prod_map["a"], (&Some(json!({ "#bigint": "12" })), Some(2)));
            assert_eq!(prod_map["b"], (&Some(json!({ "#bigint": "5" })), Some(3)));

            // Roundtrip JSON check.
            let round: WhyValueResult =
                serde_json::from_str(&serde_json::to_string(&why).expect("ser")).expect("de");
            assert_eq!(why, round);
        }
    }

    #[test]
    fn why_not_rule_distinguishes_not_found_state_mismatch_guard_conjunct_and_enabled() {
        let (core, mut engines) = build_pipeline_engines();
        let engine = &mut engines[0];

        // 1. RuleNotFound
        let nf = why_not_rule(engine, &core, "Pipeline", 4, "nonexistent").expect("not found");
        assert_eq!(nf.verdict, WhyNotRuleVerdict::RuleNotFound);

        // 2. StateMismatch: at step 0 state is `Idle`, while `finish` expects `Running`.
        let sm = why_not_rule(engine, &core, "Pipeline", 0, "finish").expect("state mismatch");
        assert!(
            matches!(
                &sm.verdict,
                WhyNotRuleVerdict::StateMismatch { expected_state, .. } if expected_state == "Running"
            ),
            "{sm:?}"
        );

        // 3. GuardFalse: at step 4 state is `Running`, `out == 17`, `gate == 1`.
        // `finish` has `requires o >= 20 && gate == 1;` -> conjunct 0 (`o >= 20`) fails, conjunct 1 passes!
        let gf = why_not_rule(engine, &core, "Pipeline", 4, "finish").expect("guard false");
        match &gf.verdict {
            WhyNotRuleVerdict::GuardFalse {
                conjunct_index,
                expr,
                actual_bindings,
                ..
            } => {
                assert_eq!(*conjunct_index, 0);
                assert!(expr.contains("20"), "{expr}");
                assert_eq!(actual_bindings.get("o"), Some(&json!({ "#bigint": "17" })));
                assert_eq!(actual_bindings.get("gate"), Some(&json!({ "#bigint": "1" })));
            }
            other => panic!("expected GuardFalse, got {other:?}"),
        }
        assert_eq!(gf.guard_checks.len(), 2);
        assert_eq!(gf.guard_checks[0].passed, Some(false));
        assert_eq!(gf.guard_checks[1].passed, Some(true));

        // 4. RuleEnabled: at step 4, `combine` is enabled (`gate == 1 > 0 && av == 12 < 100`).
        let en = why_not_rule(engine, &core, "Pipeline", 4, "combine").expect("enabled");
        assert_eq!(en.verdict, WhyNotRuleVerdict::RuleEnabled);
        assert_eq!(en.guard_checks.len(), 2);
        assert!(en.guard_checks.iter().all(|c| c.passed == Some(true)));

        // Roundtrip JSON check.
        let round: WhyNotRuleResult =
            serde_json::from_str(&serde_json::to_string(&gf).expect("ser")).expect("de");
        assert_eq!(gf, round);
    }

    #[test]
    #[expect(clippy::too_many_lines, reason = "end-to-end dual_slice conjunct and blame test")]
    fn dual_slice_pinpoints_failing_map_conjunct_and_links_impl_thin_slice() {
        let src = "
            abi CounterAbi { rule bump(d: U64); }
            machine Spec : CounterAbi {
                tapes { n: U64, ok: Bool }
                rule bump(d: U64) { n: v => v + d, ok: _ => true }
            }
            machine Impl : CounterAbi {
                tapes { n: U64, bias: U64, ok: Bool }
                rule bump(d: U64) {
                    n: v => v + d + bias,
                    bias: b => b,
                    ok: _ => true,
                }
            }
            fn agree(i: Trace<Impl>, s: Trace<Spec>) -> Bool {
                i.last.tapes.ok == s.last.tapes.ok && i.last.tapes.n == s.last.tapes.n
            }
            refinement BuggyRef : Impl => Spec {
                map = agree;
                observes = { bump };
            }
        ";
        let core = elaborate_spec(src).expect("elaborate");
        let init_tapes = BTreeMap::from([
            ("n".to_owned(), u64v(0)),
            ("bias".to_owned(), u64v(1)),
            ("ok".to_owned(), Val::Bool(true)),
        ]);
        let actions = vec![ReplayAction::invoke("bump", vec![u64v(4)])];
        let trace_actions: Vec<TraceAction<'_>> =
            actions.iter().map(ReplayAction::to_trace_action).collect();
        let rec = MachineTraceRecorder::record(
            &core,
            "Impl",
            init_tapes.clone(),
            &trace_actions,
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        );
        let meta = ReplayItfMeta::from_run(
            &core,
            "Impl",
            init_tapes,
            None,
            NormativeLimits::DEFAULT,
            actions,
            BTreeMap::new(),
        )
        .expect("meta");
        let mut engine =
            TraceEngine::from_itf_json(export_replay_itf_json(&rec, &meta)).expect("engine");

        let spec_cand = SpecStateSnapshot {
            state: String::new(),
            state_value: None,
            tapes: BTreeMap::from([
                ("n".to_owned(), json!({ "#bigint": "4" })),
                ("ok".to_owned(), json!(true)),
            ]),
            script: vec!["bump".to_owned()],
        };
        let lockstep = vec![
            LockstepEntry {
                impl_step: 0,
                impl_rule: "kayo::init".to_owned(),
                impl_state: String::new(),
                matched: true,
                spec_frontier_size: 1,
                spec_frontier: vec![SpecStateSnapshot {
                    state: String::new(),
                    state_value: None,
                    tapes: BTreeMap::from([
                        ("n".to_owned(), json!({ "#bigint": "0" })),
                        ("ok".to_owned(), json!(true)),
                    ]),
                    script: Vec::new(),
                }],
                note: Some("initial".to_owned()),
            },
            LockstepEntry {
                impl_step: 1,
                impl_rule: "bump".to_owned(),
                impl_state: String::new(),
                matched: false,
                spec_frontier_size: 0,
                spec_frontier: Vec::new(),
                note: Some("diverged: n".to_owned()),
            },
        ];

        let res = dual_slice(
            &mut engine,
            &core,
            "BuggyRef",
            1,
            &lockstep,
            &[spec_cand],
            &ThinSliceOptions::default(),
        )
        .expect("dual slice");

        assert_eq!(res.candidates.len(), 1);
        let cand_rep = &res.candidates[0];
        assert!(!cand_rep.all_conjuncts_passed);
        assert_eq!(cand_rep.conjuncts.len(), 2);
        // Conjunct 0 (`ok == ok`) passed; conjunct 1 (`n == n`) failed!
        assert!(cand_rep.conjuncts[0].passed);
        assert!(!cand_rep.conjuncts[1].passed);
        assert_eq!(cand_rep.failing_conjunct_indices, vec![1]);
        assert_eq!(cand_rep.conjuncts[1].impl_dims, vec!["n".to_owned()]);

        // Linked thin slice traces failing Impl dim `n` back to step 1 (`bump`) and step 0 (`n`, `bias`).
        assert_eq!(res.impl_blame_slices.len(), 1);
        assert_eq!(res.impl_blame_slices[0].dim, "n");
        let blame_dims: BTreeSet<String> = res.impl_blame_slices[0]
            .slice
            .nodes
            .iter()
            .map(|n| n.dim.clone())
            .collect();
        assert!(blame_dims.contains("n"));
        assert!(blame_dims.contains("bias"));

        // Roundtrip JSON check.
        let round: DualSliceResult =
            serde_json::from_str(&serde_json::to_string(&res).expect("ser")).expect("de");
        assert_eq!(res, round);
    }

    #[test]
    fn why_not_rule_reports_tape_pattern_mismatch_and_input_arg_guards() {
        let src = "
            machine Guarded {
                tapes { todo: U64, limit: U64 }
                rule reset() { todo: 0 => 0, limit: _ => 10 }
                rule add(delta: U64) {
                    todo: t => t + delta,
                } where {
                    requires limit > 0 && delta <= limit;
                }
            }
        ";
        let core = elaborate_spec(src).expect("elaborate guarded");
        let tapes = BTreeMap::from([
            ("todo".to_owned(), u64v(3)),
            ("limit".to_owned(), u64v(5)),
        ]);

        // TapePatternMismatch: `reset` expects `todo: 0` while `todo == 3`.
        let tm = why_not_rule_on_state(&core, "Guarded", &tapes, &Val::Unit, "reset", None)
            .expect("tape mismatch");
        assert!(
            matches!(
                &tm.verdict,
                WhyNotRuleVerdict::TapePatternMismatch { tape, expected_pattern, .. }
                    if tape == "todo" && expected_pattern == "0"
            ),
            "{tm:?}"
        );

        // Without input args: conjunct 0 (`limit > 0`) runs and passes, conjunct 1 needs `delta`.
        let needs = why_not_rule_on_state(&core, "Guarded", &tapes, &Val::Unit, "add", None)
            .expect("needs args");
        assert!(
            matches!(
                &needs.verdict,
                WhyNotRuleVerdict::NeedsInputArgs { required_params }
                    if required_params == &vec!["delta".to_owned()]
            ),
            "{needs:?}"
        );
        assert_eq!(needs.guard_checks.len(), 2);
        assert_eq!(needs.guard_checks[0].passed, Some(true));
        assert_eq!(needs.guard_checks[1].passed, None);

        // With input arg `delta = 9 > limit(5)`: conjunct 1 fails!
        let gf = why_not_rule_on_state(
            &core,
            "Guarded",
            &tapes,
            &Val::Unit,
            "add",
            Some(&[u64v(9)]),
        )
        .expect("guard false with arg");
        match &gf.verdict {
            WhyNotRuleVerdict::GuardFalse {
                conjunct_index,
                actual_bindings,
                ..
            } => {
                assert_eq!(*conjunct_index, 1);
                assert_eq!(actual_bindings.get("delta"), Some(&json!({ "#bigint": "9" })));
            }
            other => panic!("expected GuardFalse on conjunct 1, got {other:?}"),
        }

        // With input arg `delta = 4 <= limit(5)`: rule is enabled!
        let ok = why_not_rule_on_state(
            &core,
            "Guarded",
            &tapes,
            &Val::Unit,
            "add",
            Some(&[u64v(4)]),
        )
        .expect("enabled with arg");
        assert_eq!(ok.verdict, WhyNotRuleVerdict::RuleEnabled);
    }

    #[test]
    fn thin_slice_follows_where_let_chains_and_enforces_max_depth() {
        let src = "
            machine Chain {
                tapes { a: U64, b: U64, c: U64, noise: U64 }
                rule set_a(v: U64) { a: _ => v }
                rule set_noise(v: U64) { noise: _ => v }
                rule step_b() {
                    a: av,
                    b: _ => doubled,
                } where {
                    requires noise > 0;
                    let doubled = av + av;
                }
                rule step_c() {
                    b: bv,
                    c: _ => bv + 1,
                }
            }
        ";
        let core = elaborate_spec(src).expect("chain");
        let init = BTreeMap::from([
            ("a".to_owned(), u64v(0)),
            ("b".to_owned(), u64v(0)),
            ("c".to_owned(), u64v(0)),
            ("noise".to_owned(), u64v(0)),
        ]);
        let actions = vec![
            ReplayAction::invoke("set_noise", vec![u64v(7)]), // step 1
            ReplayAction::invoke("set_a", vec![u64v(3)]),     // step 2
            ReplayAction::invoke("step_b", vec![]),           // step 3: b = 6
            ReplayAction::invoke("step_c", vec![]),           // step 4: c = 7
        ];
        let t_actions: Vec<TraceAction<'_>> =
            actions.iter().map(ReplayAction::to_trace_action).collect();
        let rec = MachineTraceRecorder::record(
            &core,
            "Chain",
            init.clone(),
            &t_actions,
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        );
        let meta = ReplayItfMeta::from_run(
            &core,
            "Chain",
            init,
            None,
            NormativeLimits::DEFAULT,
            actions,
            BTreeMap::new(),
        )
        .expect("meta");
        let mut engine =
            TraceEngine::from_itf_json(export_replay_itf_json(&rec, &meta)).expect("engine");

        // Full ProdDeps chain: (4, c) -> (3, b) -> (2, a), skipping (1, noise).
        let full = thin_slice(&mut engine, &core, "Chain", 4, "c", &ThinSliceOptions::default())
            .expect("full chain");
        assert!(!full.truncated);
        let dims: Vec<(usize, &str)> = full.nodes.iter().map(|n| (n.step, n.dim.as_str())).collect();
        assert_eq!(dims, vec![(4, "c"), (3, "b"), (2, "a")]);

        // max_depth = 1 stops after (4, c) -> (3, b).
        let shallow = thin_slice(
            &mut engine,
            &core,
            "Chain",
            4,
            "c",
            &ThinSliceOptions {
                max_depth: 1,
                max_nodes: 64,
                include_explanatory: false,
            },
        )
        .expect("shallow");
        assert!(shallow.truncated);
        let sdims: Vec<(usize, &str)> =
            shallow.nodes.iter().map(|n| (n.step, n.dim.as_str())).collect();
        assert_eq!(sdims, vec![(4, "c"), (3, "b")]);
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "regression tests for H1 EqVar input params and H2 guard-vs-let verdict order"
    )]
    fn why_not_rule_handles_eq_var_input_param_and_preserves_earlier_guard_false() {
        use crate::lang::core_ir::VarId;

        // [H1] Rule whose `before` tape pattern uses `Pat::EqVar` referencing an input parameter.
        let src_eq = "
            machine Matcher {
                tapes { x: U64 }
                rule match_input(target: U64) { x: v => v + 1 }
            }
        ";
        let base_eq = elaborate_spec(src_eq).expect("elaborate matcher");
        let param_id = base_eq.machines[0].rules[0].inputs["target"];
        let core_eq = base_eq
            .try_reseal_without_smt_plan(|d| {
                d.machines[0].rules[0].diffs[0].pat = Pat::EqVar(VarId {
                    id: param_id,
                    name_hint: "target".to_owned(),
                });
                d.machines[0].rules[0].diffs[0].after = Some(Expr::Int(
                    1,
                    CoreTy::Int(IntWidth::U64),
                ));
            })
            .expect("reseal eq_var input rule");
        let tapes_eq = BTreeMap::from([("x".to_owned(), u64v(7))]);

        // Without input args: MUST return NeedsInputArgs, NOT false TapePatternMismatch!
        let no_args =
            why_not_rule_on_state(&core_eq, "Matcher", &tapes_eq, &Val::Unit, "match_input", None)
                .expect("no args");
        assert!(
            matches!(
                &no_args.verdict,
                WhyNotRuleVerdict::NeedsInputArgs { required_params }
                    if required_params == &vec!["target".to_owned()]
            ),
            "expected NeedsInputArgs, got {no_args:?}"
        );

        // With input args: probe declares `rule.input`, fires with supplied args, and matches core_eval.
        let with_args = why_not_rule_on_state(
            &core_eq,
            "Matcher",
            &tapes_eq,
            &Val::Unit,
            "match_input",
            Some(&[u64v(7)]),
        )
        .expect("with args");
        assert!(
            matches!(
                with_args.verdict,
                WhyNotRuleVerdict::RuleEnabled | WhyNotRuleVerdict::TapePatternMismatch { .. }
            ),
            "unexpected verdict with supplied args: {with_args:?}"
        );

        // Also test `WhereClause::Let` depending on an input param with matching vs mismatching arg.
        let src_let_eq = "
            machine LetMatcher {
                tapes { x: U64 }
                rule check(target: U64) {
                    x: v => v,
                } where {
                    let Option::Some(y) = if target == v { Option::Some(v) } else { Option::None };
                }
            }
        ";
        let core_let = elaborate_spec(src_let_eq).expect("elaborate let matcher");
        let no_arg_let =
            why_not_rule_on_state(&core_let, "LetMatcher", &tapes_eq, &Val::Unit, "check", None)
                .expect("let no args");
        assert!(matches!(
            no_arg_let.verdict,
            WhyNotRuleVerdict::NeedsInputArgs { .. }
        ));
        let match_let = why_not_rule_on_state(
            &core_let,
            "LetMatcher",
            &tapes_eq,
            &Val::Unit,
            "check",
            Some(&[u64v(7)]),
        )
        .expect("let matching arg");
        assert_eq!(match_let.verdict, WhyNotRuleVerdict::RuleEnabled);
        let mismatch_let = why_not_rule_on_state(
            &core_let,
            "LetMatcher",
            &tapes_eq,
            &Val::Unit,
            "check",
            Some(&[u64v(99)]),
        )
        .expect("let mismatching arg");
        assert!(matches!(
            mismatch_let.verdict,
            WhyNotRuleVerdict::LetPatternMismatch { clause_index: 0, .. }
        ));

        // [H2] Later failing `WhereClause::Let` must NOT overwrite an earlier `GuardFalse` verdict!
        let src_h2 = "
            machine OrderCheck {
                tapes { ready: Bool, opt: Option<U64>, out: U64 }
                rule go() {
                    out: _ => v,
                } where {
                    requires ready;
                    let Option::Some(v) = opt;
                }
            }
        ";
        let core_h2 = elaborate_spec(src_h2).expect("elaborate order check");
        let tapes_h2 = BTreeMap::from([
            ("ready".to_owned(), Val::Bool(false)),
            ("opt".to_owned(), Val::None),
            ("out".to_owned(), u64v(0)),
        ]);
        let res_h2 = why_not_rule_on_state(&core_h2, "OrderCheck", &tapes_h2, &Val::Unit, "go", None)
            .expect("h2");
        assert!(
            matches!(
                &res_h2.verdict,
                WhyNotRuleVerdict::GuardFalse { conjunct_index: 0, .. }
            ),
            "earlier failing guard must win over later LetPatternMismatch, got {res_h2:?}"
        );
    }

    #[test]
    fn eval_conjuncts_tracks_let_bound_projection_aliases_for_impl_and_spec_dims() {
        // [M2] `let il = i.last; let it = il.tapes; it.bal == ...` must extract `bal`!
        let src = "
            machine Impl { tapes { bal: U64, ok: Bool } }
            machine Spec { tapes { bal: U64, ok: Bool } }
            fn agree(i: Trace<Impl>, s: Trace<Spec>) -> Bool {
                let il = i.last;
                let it = il.tapes;
                let st = s.last.tapes;
                it.ok == st.ok && it.bal == st.bal
            }
            refinement AliasRef : Impl => Spec { map = agree; observes = {}; }
        ";
        let core = elaborate_spec(src).expect("elaborate alias ref");
        let imp_tapes = BTreeMap::from([
            ("bal".to_owned(), u64v(11)),
            ("ok".to_owned(), Val::Bool(true)),
        ]);
        let spec_tapes = BTreeMap::from([
            ("bal".to_owned(), u64v(10)),
            ("ok".to_owned(), Val::Bool(true)),
        ]);
        let conjs = eval_refinement_conjuncts(
            &core,
            "AliasRef",
            &imp_tapes,
            &Val::Unit,
            &spec_tapes,
            &Val::Unit,
        )
        .expect("eval conjuncts");
        assert_eq!(conjs.len(), 2);
        assert!(conjs[0].passed);
        assert_eq!(conjs[0].impl_dims, vec!["ok".to_owned()]);
        assert_eq!(conjs[0].spec_dims, vec!["ok".to_owned()]);
        assert!(!conjs[1].passed);
        assert_eq!(conjs[1].impl_dims, vec!["bal".to_owned()]);
        assert_eq!(conjs[1].spec_dims, vec!["bal".to_owned()]);
    }

    #[test]
    fn compiled_conjunct_probes_reuse_single_reseal_across_multiple_candidates() {
        let src = "
            abi CAbi { rule bump(d: U64); }
            machine Spec : CAbi {
                tapes { n: U64, ok: Bool }
                rule bump(d: U64) { n: v => v + d, ok: _ => true }
            }
            machine Impl : CAbi {
                tapes { n: U64, ok: Bool }
                rule bump(d: U64) { n: v => v + d + 1, ok: _ => true }
            }
            fn agree(i: Trace<Impl>, s: Trace<Spec>) -> Bool {
                i.last.tapes.ok == s.last.tapes.ok && i.last.tapes.n == s.last.tapes.n
            }
            refinement MultiCand : Impl => Spec { map = agree; observes = { bump }; }
        ";
        let core = elaborate_spec(src).expect("spec");
        let init_tapes = BTreeMap::from([
            ("n".to_owned(), u64v(0)),
            ("ok".to_owned(), Val::Bool(true)),
        ]);
        let actions = vec![ReplayAction::invoke("bump", vec![u64v(3)])];
        let trace_actions: Vec<TraceAction<'_>> =
            actions.iter().map(ReplayAction::to_trace_action).collect();
        let rec = MachineTraceRecorder::record(
            &core,
            "Impl",
            init_tapes.clone(),
            &trace_actions,
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        );
        let meta = ReplayItfMeta::from_run(
            &core,
            "Impl",
            init_tapes,
            None,
            NormativeLimits::DEFAULT,
            actions,
            BTreeMap::new(),
        )
        .expect("meta");
        let mut engine =
            TraceEngine::from_itf_json(export_replay_itf_json(&rec, &meta)).expect("engine");

        let cands = vec![
            SpecStateSnapshot {
                state: String::new(),
                state_value: None,
                tapes: BTreeMap::from([
                    ("n".to_owned(), json!({ "#bigint": "3" })),
                    ("ok".to_owned(), json!(true)),
                ]),
                script: vec!["bump".to_owned()],
            },
            SpecStateSnapshot {
                state: String::new(),
                state_value: None,
                tapes: BTreeMap::from([
                    ("n".to_owned(), json!({ "#bigint": "4" })),
                    ("ok".to_owned(), json!(true)),
                ]),
                script: vec!["bump".to_owned()],
            },
        ];
        let res = dual_slice(
            &mut engine,
            &core,
            "MultiCand",
            1,
            &[],
            &cands,
            &ThinSliceOptions::default(),
        )
        .expect("dual slice multi");
        assert_eq!(res.candidates.len(), 2);
        assert!(!res.candidates[0].all_conjuncts_passed);
        assert!(res.candidates[1].all_conjuncts_passed);
        assert_eq!(res.impl_blame_slices.len(), 1);
    }
}
