#![forbid(unsafe_code)]
//! Hierarchical pure `machine` elaboration: sub-machine tape classification, encapsulation
//! (`private-submachine-tape`), per-parent-state finite-state typestate dataflow
//! (`wrong-submachine-state`), pure sub-machine calls, one-shot `effect` `handle`, and
//! `Pool<M>` / `Map<K, M>` pure combinator lowering.

use super::instances::{initialized, is_source_name, lower_pat, matches_machine, submachine};
use super::synth::{
    classify_and_synthesize_tape, ensure_effect_handled_rule_synthesized,
    ensure_machine_synthesized, ensure_pool_synthesized,
};
use super::{SubmachineContext, TapeKind, rule_is_guarded, state_enum_name};
use crate::lang::ast::{
    Expr, FieldPat, Pat, RuleDecl, StateExpr, StatePat, TypeExpr, VariantKind, WhereClause,
};
use crate::lang::check::state_pat_name;
use crate::lang::core_ir::CoreTape;
use crate::lang::span::{LangError, Span};
use crate::lang::stage::StageMachine as CoreMachine;
use crate::lang::typed_ir::{
    StateSet, Ty, TypeTable, machine_of_pool_repr, machine_repr_name, pool_repr_name,
};
use std::collections::{BTreeMap, BTreeSet};

/// Tracks variable kinds (`SubMachine`, `PoolSubMachine`, `OptSubMachine`, tuples, etc.)
/// and finite-state typestate sets (`var -> possible state names`) during rule checking/lowering.
#[derive(Clone, Default)]
struct RuleEnv {
    kinds: BTreeMap<String, TapeKind>,
    states: BTreeMap<String, BTreeSet<String>>,
    /// For `Option<SubMachine>` / `Option<Tuple(...)>`, the state sets carried inside `Some(...)`.
    opt_states: BTreeMap<String, Vec<Option<BTreeSet<String>>>>,
}

impl RuleEnv {
    /// A binder named `v` shadows whatever `v` tracked.
    fn unbind(&mut self, v: &str) {
        self.kinds.remove(v);
        self.states.remove(v);
        self.opt_states.remove(v);
    }
}

#[derive(Clone)]
struct LoweredExpr {
    expr: Expr,
    kind: TapeKind,
    /// When `kind` is `SubMachine`, its resulting state set (if stateful).
    state: Option<BTreeSet<String>>,
    /// When `kind` is `Tuple(elems)` / `OptTuple(elems)` / `OptSubMachine`, per-element state sets.
    elem_states: Vec<Option<BTreeSet<String>>>,
}

impl LoweredExpr {
    fn plain(expr: Expr, ty: TypeExpr) -> Self {
        Self {
            expr,
            kind: TapeKind::Plain(ty),
            state: None,
            elem_states: Vec::new(),
        }
    }

    fn submachine(expr: Expr, mname: String, state: Option<BTreeSet<String>>) -> Self {
        Self {
            expr,
            kind: TapeKind::SubMachine(mname),
            state,
            elem_states: Vec::new(),
        }
    }

    fn unknown(expr: Expr) -> Self {
        Self {
            expr,
            kind: TapeKind::Unknown,
            state: None,
            elem_states: Vec::new(),
        }
    }

    /// `self`, the lowered `source`, with the machine or pool type of `source` where this pass lost
    /// track of the value: it may be in any state.
    fn tracked(mut self, source: &Expr, ctx: &SubmachineContext<'_>) -> Self {
        if matches!(self.kind, TapeKind::Plain(_) | TapeKind::Unknown)
            && let Some(kind) = checked_kind(source, ctx)
        {
            self.kind = kind;
            self.state = checked_states(source, ctx).cloned();
            self.elem_states = Vec::new();
        }
        self
    }

    /// `self`, the lowered `source`, without the states that the checked type of `source` excludes.
    ///
    /// This pass knows the states in which a rule finds its tapes, and the checker knows what the
    /// conditions, patterns and signatures around `source` leave. Where the two exclude each other,
    /// `source` is never evaluated, and it has the states of its type.
    fn narrowed(self, source: &Expr, ctx: &SubmachineContext<'_>) -> Self {
        let Some(checked) = checked_states(source, ctx) else {
            return self;
        };
        let mut out = self.tracked(source, ctx);
        if matches!(out.kind, TapeKind::SubMachine(_)) {
            let known = out.state.as_ref().map(|s| s & checked);
            let known = known.filter(|s| !s.is_empty());
            out.state = Some(known.unwrap_or_else(|| checked.clone()));
        }
        out
    }

    /// Result of an operation this pass does not model: `Plain` only when the checked type of
    /// `source` holds no trackable sub-machine.
    fn opaque(source: &Expr, expr: Expr, ctx: &SubmachineContext<'_>) -> Self {
        let plain = ctx
            .own_args
            .expr(source, ctx.types)
            .is_some_and(|t| matches!(type_to_kind(&t, ctx), TapeKind::Plain(_)));
        if plain {
            Self::plain(expr, TypeExpr::Unit)
        } else {
            Self::unknown(expr)
        }
    }
}

/// The states that the checked type of `source` admits, when it is a machine and they are not all.
fn checked_states<'t>(
    source: &Expr,
    ctx: &SubmachineContext<'t>,
) -> Option<&'t BTreeSet<String>> {
    match ctx.types.expr(source)? {
        Ty::Machine(_, _, StateSet::Exact(states)) => Some(states),
        _ => None,
    }
}

/// Kind of the checked type of `source` when it is a machine or a pool.
fn checked_kind(source: &Expr, ctx: &SubmachineContext<'_>) -> Option<TapeKind> {
    if !matches!(ctx.types.expr(source)?, Ty::Machine(..) | Ty::Pool(_)) {
        return None;
    }
    let kind = type_to_kind(&ctx.own_args.expr(source, ctx.types)?, ctx);
    (!matches!(kind, TapeKind::Plain(_))).then_some(kind)
}

/// Post-state of a sub-machine tape after committing `le`: an untracked (`None`) state set on a
/// stateful sub-machine is ⊤, never the entry state.
fn committed_sub_state(
    kind: Option<&TapeKind>,
    le_state: Option<BTreeSet<String>>,
    ctx: &SubmachineContext<'_>,
) -> Option<BTreeSet<String>> {
    let Some(TapeKind::SubMachine(mname)) = kind else {
        return None;
    };
    le_state.or_else(|| {
        ctx.machines
            .get(mname)
            .filter(|m| !m.states.is_empty())
            .map(all_machine_states)
    })
}

pub(crate) fn state_expr_targets(se: &StateExpr, out: &mut BTreeSet<String>) {
    match se {
        StateExpr::Unit(s) | StateExpr::Tuple(s, _) | StateExpr::Struct(s, _) => {
            out.insert(s.clone());
        }
        StateExpr::If {
            then_st, else_st, ..
        } => {
            state_expr_targets(then_st, out);
            state_expr_targets(else_st, out);
        }
        StateExpr::Match { arms, .. } => {
            for (_, st) in arms {
                state_expr_targets(st, out);
            }
        }
    }
}

/// States of a machine after its rule `r` is called by name on a machine value, or `None` when `r`
/// keeps the state.
///
/// The call also takes the `else` arm of a failing clause, except in a rule that returns a value.
pub(crate) fn call_targets(r: &RuleDecl) -> Option<BTreeSet<String>> {
    let trans = r.state_trans.as_ref()?;
    let mut targets = BTreeSet::new();
    state_expr_targets(&trans.to, &mut targets);
    if r.ret_ty.as_ref().is_some_and(|t| !matches!(t, TypeExpr::Unit)) {
        return Some(targets);
    }
    for clause in &r.where_clauses {
        let (WhereClause::RequiresElse(_, arm, _) | WhereClause::LetElse(_, _, arm, _)) = clause
        else {
            continue;
        };
        let mut goto = false;
        for item in &arm.items {
            if let crate::lang::ast::ElseItem::Goto(to, _) = item {
                goto = true;
                state_expr_targets(to, &mut targets);
            }
        }
        if !goto {
            targets.insert(state_pat_name(&trans.from).to_owned());
        }
    }
    Some(targets)
}

fn all_machine_states(m: &CoreMachine) -> BTreeSet<String> {
    m.states.iter().map(|v| v.name.clone()).collect()
}

fn non_terminal_states(m: &CoreMachine) -> BTreeSet<String> {
    m.states
        .iter()
        .filter(|v| !v.is_terminal)
        .map(|v| v.name.clone())
        .collect()
}

/// States in which `parent` finds its tape `tape`, a sub-machine `mname`, on its first step: those of
/// the written type, or else the first declared state. The checker holds every `init` to them.
fn initial_sub_state(
    parent: &CoreMachine,
    tape: &str,
    mname: &str,
    ctx: &SubmachineContext<'_>,
) -> Option<BTreeSet<String>> {
    let first = ctx.machines.get(mname)?.states.first()?;
    let owner = parent.template.as_ref().unwrap_or(&parent.name);
    let written = ctx.types.tape_states.get(&(owner.clone(), tape.to_owned()));
    Some(written.cloned().unwrap_or_else(|| BTreeSet::from([first.name.clone()])))
}

/// Validate and lower a sealed [`CoreMachine`] that may hold sub-machines, `Map<K, M>`,
/// `Pool<M>`, pure sub-machine calls, or `handle ... with Eff => h` expressions.
#[expect(
    clippy::too_many_lines,
    reason = "per-parent-state fixed-point typestate + pure lowering"
)]
pub(crate) fn elaborate_hierarchical_machine(
    machine: &mut CoreMachine,
    span: Span,
    ctx: &mut SubmachineContext<'_>,
) -> Result<bool, LangError> {
    // 1. Classify every tape and synthesize required M__Inst / Pool__M types.
    let mut tape_kinds: BTreeMap<String, TapeKind> = BTreeMap::new();
    let mut has_hierarchy = false;
    let mut lowered_tapes: Vec<CoreTape> = Vec::with_capacity(machine.tapes.len());
    for t in &machine.tapes {
        let (kind, lowered_ty) = classify_and_synthesize_tape(&t.ty, span, ctx)?;
        if !matches!(kind, TapeKind::Plain(_)) {
            has_hierarchy = true;
        }
        tape_kinds.insert(t.name.clone(), kind);
        lowered_tapes.push(CoreTape {
            name: t.name.clone(),
            readonly: t.readonly,
            ty: lowered_ty,
        });
    }

    // Check if any rule contains HandleEffect or Pool:: calls even without sub-machine tapes
    let rules_need_lowering =
        has_hierarchy || machine.rules.iter().any(|r| rule_uses_submachine_constructs(r, ctx.types));

    if !rules_need_lowering {
        return Ok(false);
    }

    let raw_tapes = machine.tapes.clone();
    machine.tapes = lowered_tapes;

    // 2. Per-parent-state finite-state typestate fixed-point:
    //    `parent_state_entry[parent_st][sub_tape] = possible sub-machine states on entry`.
    let init_parent_st = machine
        .states
        .first()
        .map_or_else(String::new, |v| v.name.clone());
    let mut base_sub_states: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (tname, kind) in &tape_kinds {
        if let TapeKind::SubMachine(mname) = kind
            && let Some(st) = initial_sub_state(machine, tname, mname, ctx)
        {
            base_sub_states.insert(tname.clone(), st);
        }
    }

    let mut parent_entry: BTreeMap<String, BTreeMap<String, BTreeSet<String>>> = BTreeMap::new();
    parent_entry.insert(init_parent_st.clone(), base_sub_states);

    // Strictly monotone fixed-point loop over the finite lattice
    // `parent_states × sub_tapes × 2^(sub_states)` (guaranteed to converge).
    let mut final_rules: Vec<RuleDecl>;
    loop {
        let mut next_entry = parent_entry.clone();
        let mut lowered_rules = Vec::with_capacity(machine.rules.len());
        let mut progressed = false;

        for rule in &machine.rules {
            let from_st = rule
                .state_trans
                .as_ref()
                .map_or_else(String::new, |st| state_pat_name(&st.from).to_owned());
            let Some(entry_sub) = parent_entry.get(&from_st).cloned() else {
                // Parent state not yet reachable in this iteration; keep rule unlowered until reached.
                lowered_rules.push(rule.clone());
                continue;
            };
            let (new_rule, edges) = check_and_lower_rule(
                &machine.name,
                rule,
                &raw_tapes,
                &tape_kinds,
                &entry_sub,
                ctx,
            )?;
            lowered_rules.push(new_rule);

            // Propagate post-rule (and post-twin) sub-machine states to every target parent state
            for edge in edges {
                for tgt in edge.targets {
                    let slot = next_entry.entry(tgt).or_default();
                    for (tname, sts) in &edge.post_sub {
                        let cur = slot.entry(tname.clone()).or_default();
                        let before_len = cur.len();
                        cur.extend(sts.iter().cloned());
                        if cur.len() > before_len {
                            progressed = true;
                        }
                    }
                }
            }
        }
        let discovered_new_state = next_entry.len() > parent_entry.len();
        final_rules = lowered_rules;
        if !progressed && !discovered_new_state {
            break;
        }
        parent_entry = next_entry;
    }

    // Ensure any unreachable-state rules (e.g. error tests with unreachable states) are still
    // checked/lowered with conservative all-states entry!
    for (idx, rule) in machine.rules.iter().enumerate() {
        *ctx.fresh_counter = 0;
        let from_st = rule
            .state_trans
            .as_ref()
            .map_or_else(String::new, |st| state_pat_name(&st.from).to_owned());
        if !parent_entry.contains_key(&from_st) {
            let mut conservative = BTreeMap::new();
            for (tname, kind) in &tape_kinds {
                if let TapeKind::SubMachine(mname) = kind
                    && let Some(m) = ctx.machines.get(mname)
                    && !m.states.is_empty()
                {
                    conservative.insert(tname.clone(), all_machine_states(m));
                }
            }
            let (new_rule, _) = check_and_lower_rule(
                &machine.name,
                rule,
                &raw_tapes,
                &tape_kinds,
                &conservative,
                ctx,
            )?;
            final_rules[idx] = new_rule;
        }
    }

    machine.rules = final_rules;
    Ok(true)
}

fn rule_uses_submachine_constructs(r: &RuleDecl, types: &TypeTable) -> bool {
    let check_e = |e: &Expr| expr_uses_submachine_constructs(e, types);
    let check_p = |p: &Pat| matches_machine(p, types);
    let in_state = match r.state_trans.as_ref().map(|st| &st.from) {
        Some(StatePat::Tuple(_, ps)) => ps.iter().any(check_p),
        Some(StatePat::Struct(_, fs)) => fs
            .iter()
            .any(|f| matches!(f, FieldPat::Named(_, p) if check_p(p))),
        Some(StatePat::Unit(_)) | None => false,
    };
    in_state
        || r.diffs
            .iter()
            .any(|d| check_p(&d.pat) || d.after.as_ref().is_some_and(check_e))
        || r.where_clauses.iter().any(|wc| match wc {
            WhereClause::Requires(e, _) | WhereClause::Emit(e, _) => check_e(e),
            WhereClause::Let(p, e, _) => check_p(p) || check_e(e),
            WhereClause::RequiresElse(e, arm, _) => {
                check_e(e) || else_arm_uses_submachine(arm, &check_e, &check_p)
            }
            WhereClause::LetElse(p, e, arm, _) => {
                check_p(p) || check_e(e) || else_arm_uses_submachine(arm, &check_e, &check_p)
            }
        })
        || r.ret_expr.as_ref().is_some_and(check_e)
        || r.state_trans.as_ref().is_some_and(|st| state_expr_any(&st.to, &check_e, &check_p))
}

fn else_arm_uses_submachine(
    arm: &crate::lang::ast::ElseArm,
    check_e: &impl Fn(&Expr) -> bool,
    check_p: &impl Fn(&Pat) -> bool,
) -> bool {
    use crate::lang::ast::ElseItem;
    arm.items.iter().any(|item| match item {
        ElseItem::Let(p, e, _) => check_p(p) || check_e(e),
        ElseItem::Emit(e, _) | ElseItem::Update(_, e, _) => check_e(e),
        ElseItem::Goto(st, _) => state_expr_any(st, check_e, check_p),
    })
}

/// `true` when `check_e` holds for a payload, condition or scrutinee of `se`, or `check_p` for the
/// pattern of an arm.
fn state_expr_any(
    se: &StateExpr,
    check_e: &impl Fn(&Expr) -> bool,
    check_p: &impl Fn(&Pat) -> bool,
) -> bool {
    match se {
        StateExpr::Unit(_) => false,
        StateExpr::Tuple(_, es) => es.iter().any(check_e),
        StateExpr::Struct(_, fs) => fs.iter().any(|(_, e)| check_e(e)),
        StateExpr::If {
            cond,
            then_st,
            else_st,
        } => {
            check_e(cond)
                || state_expr_any(then_st, check_e, check_p)
                || state_expr_any(else_st, check_e, check_p)
        }
        StateExpr::Match { scrutinee, arms } => {
            check_e(scrutinee)
                || arms
                    .iter()
                    .any(|(p, st)| check_p(p) || state_expr_any(st, check_e, check_p))
        }
    }
}

/// Parent states a lowered rule or one of its else twins can enter, with the sub-machine states
/// it leaves on each sub-machine tape.
struct Edge {
    targets: BTreeSet<String>,
    post_sub: BTreeMap<String, BTreeSet<String>>,
}

/// Lower an else arm's expressions in a branch of the rule environment at the clause. `edge`
/// starts as the twin leaving every tape unchanged in the source state; the arm's tape updates
/// and target state refine it.
fn lower_else_arm(
    arm: &crate::lang::ast::ElseArm,
    env: &RuleEnv,
    tape_kinds: &BTreeMap<String, TapeKind>,
    mut edge: Edge,
    ctx: &mut SubmachineContext<'_>,
) -> Result<(crate::lang::ast::ElseArm, Edge), LangError> {
    use crate::lang::ast::ElseItem;
    let mut branch = env.clone();
    let mut items = Vec::with_capacity(arm.items.len());
    for item in &arm.items {
        items.push(match item {
            ElseItem::Let(pat, val, sp) => {
                let le = lower_expr(val, None, &branch, ctx)?;
                bind_pat_env(pat, &le.kind, le.state, &le.elem_states, &mut branch, ctx);
                ElseItem::Let(lowered_pat(pat, ctx), le.expr, *sp)
            }
            ElseItem::Emit(e, sp) => ElseItem::Emit(lower_expr(e, None, &branch, ctx)?.expr, *sp),
            ElseItem::Update(tape, e, sp) => {
                let kind = tape_kinds.get(tape);
                let le = lower_expr(e, kind, &branch, ctx)?;
                if let Some(sts) = committed_sub_state(kind, le.state, ctx) {
                    edge.post_sub.insert(tape.clone(), sts);
                }
                let expr = prune_terminal_pool(le.expr, kind, e.span(), ctx);
                ElseItem::Update(tape.clone(), expr, *sp)
            }
            ElseItem::Goto(st, sp) => {
                edge.targets.clear();
                state_expr_targets(st, &mut edge.targets);
                ElseItem::Goto(lower_state_expr(st, &branch, ctx)?, *sp)
            }
        });
    }
    let arm = crate::lang::ast::ElseArm {
        name: arm.name.clone(),
        items,
        span: arm.span,
    };
    Ok((arm, edge))
}

/// Auto-prune terminal instances before committing a `Pool<M>` tape.
fn prune_terminal_pool(
    expr: Expr,
    kind: Option<&TapeKind>,
    span: Span,
    ctx: &SubmachineContext<'_>,
) -> Expr {
    if let Some(TapeKind::PoolSubMachine(mname)) = kind
        && ctx
            .machines
            .get(mname)
            .is_some_and(|sm| sm.states.iter().any(|s| s.is_terminal))
    {
        return Expr::Call {
            explicit_type_args: Vec::new(),
            callee: format!("{}__prune", pool_repr_name(mname)),
            args: vec![expr],
            span,
        };
    }
    expr
}

fn expr_uses_submachine_constructs(e: &Expr, types: &TypeTable) -> bool {
    crate::lang::ast::expr_any(e, &|x| {
        matches!(x, Expr::HandleEffect { .. })
            || matches!(x, Expr::QualCall { ns, .. } if ns == "Pool")
            || matches!(x, Expr::QualCall { ns, op, .. } if ns == "Map" && op == "map_step")
            || matches!(types.expr(x), Some(Ty::Machine(..) | Ty::Pool(_)))
            || match x {
                Expr::Match { arms, .. } => arms.iter().any(|(p, _)| matches_machine(p, types)),
                Expr::Let { pat, .. } | Expr::IsPat { pat, .. } => matches_machine(pat, types),
                _ => false,
            }
    })
}

#[expect(
    clippy::large_stack_frames,
    clippy::too_many_lines,
    reason = "typestate rule lowering constructs full RuleDecl AST including else arms"
)]
fn check_and_lower_rule(
    _m_name: &str,
    rule: &RuleDecl,
    raw_tapes: &[CoreTape],
    tape_kinds: &BTreeMap<String, TapeKind>,
    entry_sub: &BTreeMap<String, BTreeSet<String>>,
    ctx: &mut SubmachineContext<'_>,
) -> Result<(RuleDecl, Vec<Edge>), LangError> {
    let mut env = RuleEnv::default();
    let from_st = rule
        .state_trans
        .as_ref()
        .map_or_else(String::new, |st| state_pat_name(&st.from).to_owned());
    let twin_edge = || Edge {
        targets: BTreeSet::from([from_st.clone()]),
        post_sub: entry_sub.clone(),
    };
    let mut edges = Vec::new();

    // 1. Bind all tapes by tape name
    for t in raw_tapes {
        if let Some(k) = tape_kinds.get(&t.name) {
            env.kinds.insert(t.name.clone(), k.clone());
        }
        if let Some(sts) = entry_sub.get(&t.name) {
            env.states.insert(t.name.clone(), sts.clone());
        }
    }

    // 2. Bind rule input parameters (rejecting tape shadowing on sub-machine tapes)
    for (pname, pty) in rule.input.iter().chain(rule.extra_inputs.iter()) {
        if tape_kinds.contains_key(pname) {
            return Err(LangError::refusal(
                "shadowed-tape",
                rule.span,
                format!("rule parameter `{pname}` shadows tape `{pname}`"),
            ));
        }
        let kind = type_to_kind(pty, ctx);
        env.kinds.insert(pname.clone(), kind);
    }

    // 3. Bind tape diff patterns (also lowering state patterns on sub-machine tapes!)
    let mut new_rule = rule.clone();
    match new_rule.state_trans.as_mut().map(|st| &mut st.from) {
        Some(StatePat::Tuple(_, ps)) => {
            for p in ps {
                *p = lowered_pat(p, ctx);
            }
        }
        Some(StatePat::Struct(_, fs)) => {
            for f in fs {
                if let FieldPat::Named(_, p) = f {
                    *p = lowered_pat(p, ctx);
                }
            }
        }
        Some(StatePat::Unit(_)) | None => {}
    }
    for d in &mut new_rule.diffs {
        if let Some(tk) = tape_kinds.get(&d.tape).cloned() {
            let st_opt = entry_sub.get(&d.tape).cloned();
            if let TapeKind::SubMachine(ref mname) = tk
                && let Some((lowered_pat, narrowed_st)) =
                    try_lower_submachine_diff_pat(&d.pat, mname, ctx)
            {
                d.pat = lowered_pat;
                env.states.insert(d.tape.clone(), narrowed_st.clone());
                if let Pat::At(v, _, _) = &d.pat {
                    env.kinds.insert(v.clone(), tk.clone());
                    env.states.insert(v.clone(), narrowed_st);
                }
                continue;
            }
            bind_pat_env(&d.pat, &tk, st_opt, &[], &mut env, ctx);
            d.pat = lowered_pat(&d.pat, ctx);
        }
    }

    // 4. Lower `where_clauses` top-to-bottom
    let mut new_where = Vec::with_capacity(new_rule.where_clauses.len());
    for wc in &new_rule.where_clauses {
        match wc {
            WhereClause::Requires(e, wsp) => {
                let le = lower_expr(e, None, &env, ctx)?;
                new_where.push(WhereClause::Requires(le.expr, *wsp));
            }
            WhereClause::Emit(e, wsp) => {
                let le = lower_expr(e, None, &env, ctx)?;
                new_where.push(WhereClause::Emit(le.expr, *wsp));
            }
            WhereClause::Let(pat, val, wsp) => {
                let le = lower_expr(val, None, &env, ctx)?;
                bind_pat_env(pat, &le.kind, le.state, &le.elem_states, &mut env, ctx);
                new_where.push(WhereClause::Let(lowered_pat(pat, ctx), le.expr, *wsp));
            }
            WhereClause::RequiresElse(e, arm, wsp) => {
                let le = lower_expr(e, None, &env, ctx)?;
                let (arm, edge) = lower_else_arm(arm, &env, tape_kinds, twin_edge(), ctx)?;
                edges.push(edge);
                new_where.push(WhereClause::RequiresElse(le.expr, arm, *wsp));
            }
            WhereClause::LetElse(pat, val, arm, wsp) => {
                let le = lower_expr(val, None, &env, ctx)?;
                let (arm, edge) = lower_else_arm(arm, &env, tape_kinds, twin_edge(), ctx)?;
                edges.push(edge);
                bind_pat_env(pat, &le.kind, le.state, &le.elem_states, &mut env, ctx);
                new_where.push(WhereClause::LetElse(lowered_pat(pat, ctx), le.expr, arm, *wsp));
            }
        }
    }
    new_rule.where_clauses = new_where;

    // 5. Lower tape diff `after` expressions & collect post-rule sub-machine states
    let mut post_sub = entry_sub.clone();
    for d in &mut new_rule.diffs {
        let expected_kind = tape_kinds.get(&d.tape);
        if let Some(after) = &d.after {
            let le = lower_expr(after, expected_kind, &env, ctx)?;
            let expr = prune_terminal_pool(le.expr, expected_kind, after.span(), ctx);
            if let Some(sts) = committed_sub_state(expected_kind, le.state, ctx) {
                post_sub.insert(d.tape.clone(), sts);
            }
            d.after = Some(expr);
        }
    }

    // 6. Lower `ret_expr` & `state_trans.to`
    if let Some(ret) = &new_rule.ret_expr {
        let le = lower_expr(ret, None, &env, ctx)?;
        new_rule.ret_expr = Some(le.expr);
    }
    if let Some(st) = &mut new_rule.state_trans {
        st.to = lower_state_expr(&st.to, &env, ctx)?;
    }

    let mut targets = BTreeSet::new();
    if let Some(st) = &rule.state_trans {
        state_expr_targets(&st.to, &mut targets);
    } else {
        targets.insert(from_st);
    }
    edges.push(Edge { targets, post_sub });
    Ok((new_rule, edges))
}

fn try_lower_submachine_diff_pat(
    pat: &Pat,
    mname: &str,
    ctx: &SubmachineContext<'_>,
) -> Option<(Pat, BTreeSet<String>)> {
    let m = ctx.machines.get(mname)?;
    if m.states.is_empty() {
        return None;
    }
    let state_enum = state_enum_name(mname, ctx.machines);
    let inst_name = machine_repr_name(mname);
    match pat {
        Pat::Ctor {
            enum_name,
            variant,
            args,
            span,
        } if is_source_name(enum_name, mname, ctx.machines) => {
            let mut s = BTreeSet::new();
            s.insert(variant.clone());
            let payload_tys = m.states.iter().find(|st| st.name == *variant).and_then(|st| {
                match &st.kind {
                    VariantKind::Tuple(tys) => Some(tys.as_slice()),
                    _ => None,
                }
            });
            let lowered_args = args
                .iter()
                .enumerate()
                .map(|(i, arg)| {
                    lower_submachine_payload_pat(arg, payload_tys.and_then(|tys| tys.get(i)), ctx)
                })
                .collect();
            let inner = Pat::Ctor {
                enum_name: state_enum,
                variant: variant.clone(),
                args: lowered_args,
                span: *span,
            };
            let struct_pat = Pat::Struct {
                name: Some(inst_name),
                fields: vec![FieldPat::Named("__state".to_owned(), inner), FieldPat::Rest],
                span: *span,
            };
            Some((struct_pat, s))
        }
        Pat::CtorStruct {
            enum_name,
            variant,
            fields,
            span,
        } if is_source_name(enum_name, mname, ctx.machines) => {
            let mut s = BTreeSet::new();
            s.insert(variant.clone());
            let payload_fields = m.states.iter().find(|st| st.name == *variant).and_then(|st| {
                match &st.kind {
                    VariantKind::Struct(fs) => Some(fs.as_slice()),
                    _ => None,
                }
            });
            let lowered_fields = fields
                .iter()
                .map(|f| match f {
                    FieldPat::Named(fname, fpat) => {
                        let fty = payload_fields
                            .and_then(|fs| fs.iter().find(|fd| fd.name == *fname))
                            .map(|fd| &fd.ty);
                        FieldPat::Named(
                            fname.clone(),
                            lower_submachine_payload_pat(fpat, fty, ctx),
                        )
                    }
                    FieldPat::Shorthand(fname) => FieldPat::Shorthand(fname.clone()),
                    FieldPat::Rest => FieldPat::Rest,
                })
                .collect();
            let inner = Pat::CtorStruct {
                enum_name: state_enum,
                variant: variant.clone(),
                fields: lowered_fields,
                span: *span,
            };
            let struct_pat = Pat::Struct {
                name: Some(inst_name),
                fields: vec![FieldPat::Named("__state".to_owned(), inner), FieldPat::Rest],
                span: *span,
            };
            Some((struct_pat, s))
        }
        Pat::At(var, inner, span) => {
            let (lp, s) = try_lower_submachine_diff_pat(inner, mname, ctx)?;
            Some((Pat::At(var.clone(), Box::new(lp), *span), s))
        }
        _ => None,
    }
}

fn lower_submachine_payload_pat(
    pat: &Pat,
    ty: Option<&TypeExpr>,
    ctx: &SubmachineContext<'_>,
) -> Pat {
    if let Some(ty) = ty {
        if let TypeExpr::MachineStates(inner, _) = ty {
            return lower_submachine_payload_pat(pat, Some(inner), ctx);
        }
        match type_to_kind(ty, ctx) {
            TapeKind::SubMachine(inner_m) => {
                if let Some((lp, _)) = try_lower_submachine_diff_pat(pat, &inner_m, ctx) {
                    return lp;
                }
                match pat {
                    Pat::Or(a, b, span) => {
                        return Pat::Or(
                            Box::new(lower_submachine_payload_pat(a, Some(ty), ctx)),
                            Box::new(lower_submachine_payload_pat(b, Some(ty), ctx)),
                            *span,
                        );
                    }
                    Pat::At(v, inner, span) => {
                        return Pat::At(
                            v.clone(),
                            Box::new(lower_submachine_payload_pat(inner, Some(ty), ctx)),
                            *span,
                        );
                    }
                    _ => {}
                }
            }
            TapeKind::OptSubMachine(_) | TapeKind::OptTuple(_) => match (pat, ty) {
                (Pat::Some(inner, span), TypeExpr::Option(inner_ty)) => {
                    return Pat::Some(
                        Box::new(lower_submachine_payload_pat(inner, Some(inner_ty), ctx)),
                        *span,
                    );
                }
                (Pat::At(v, inner, span), _) => {
                    return Pat::At(
                        v.clone(),
                        Box::new(lower_submachine_payload_pat(inner, Some(ty), ctx)),
                        *span,
                    );
                }
                (Pat::Or(a, b, span), _) => {
                    return Pat::Or(
                        Box::new(lower_submachine_payload_pat(a, Some(ty), ctx)),
                        Box::new(lower_submachine_payload_pat(b, Some(ty), ctx)),
                        *span,
                    );
                }
                _ => {}
            },
            TapeKind::Tuple(_) => match (pat, ty) {
                (Pat::Tuple(a, b, more, span), TypeExpr::Tuple(ta, tb, _)) => {
                    return Pat::Tuple(
                        Box::new(lower_submachine_payload_pat(a, Some(ta), ctx)),
                        Box::new(lower_submachine_payload_pat(b, Some(tb), ctx)),
                        *more,
                        *span,
                    );
                }
                (Pat::TupleList(ps, span), TypeExpr::Tuple(..)) => {
                    let mut tys = Vec::new();
                    flatten_tuple_ty(ty, &mut tys);
                    let lowered = ps
                        .iter()
                        .enumerate()
                        .map(|(i, p)| lower_submachine_payload_pat(p, tys.get(i), ctx))
                        .collect();
                    return Pat::TupleList(lowered, *span);
                }
                (Pat::At(v, inner, span), _) => {
                    return Pat::At(
                        v.clone(),
                        Box::new(lower_submachine_payload_pat(inner, Some(ty), ctx)),
                        *span,
                    );
                }
                (Pat::Or(a, b, span), _) => {
                    return Pat::Or(
                        Box::new(lower_submachine_payload_pat(a, Some(ty), ctx)),
                        Box::new(lower_submachine_payload_pat(b, Some(ty), ctx)),
                        *span,
                    );
                }
                _ => {}
            },
            _ => {}
        }
    }
    lowered_pat(pat, ctx)
}

fn type_to_kind(ty: &TypeExpr, ctx: &SubmachineContext<'_>) -> TapeKind {
    match ty {
        TypeExpr::MachineStates(inner, _) => type_to_kind(inner, ctx),
        TypeExpr::Named(m, args) => {
            if let Some(m) = submachine(m, args, ctx.machines) {
                return TapeKind::SubMachine(m);
            }
            if let Some(pool_m) = machine_of_pool_repr(m)
                && ctx.machines.contains_key(pool_m)
            {
                return TapeKind::PoolSubMachine(pool_m.to_owned());
            }
            TapeKind::Plain(ty.clone())
        }
        TypeExpr::Map(k, v) => {
            if let TypeExpr::Named(m, args) = v.as_ref()
                && let Some(m) = submachine(m, args, ctx.machines)
            {
                return TapeKind::MapSubMachine((**k).clone(), m);
            }
            TapeKind::Plain(ty.clone())
        }
        TypeExpr::Pool(inner) => {
            if let TypeExpr::Named(m, args) = inner.as_ref()
                && let Some(m) = submachine(m, args, ctx.machines)
            {
                return TapeKind::PoolSubMachine(m);
            }
            TapeKind::Plain(ty.clone())
        }
        TypeExpr::Option(inner) => match type_to_kind(inner, ctx) {
            TapeKind::SubMachine(m) => TapeKind::OptSubMachine(m),
            TapeKind::Tuple(es) => TapeKind::OptTuple(es),
            _ => TapeKind::Plain(ty.clone()),
        },
        TypeExpr::Tuple(..) => {
            let mut elems = Vec::new();
            flatten_tuple_ty(ty, &mut elems);
            let ks: Vec<TapeKind> = elems.iter().map(|t| type_to_kind(t, ctx)).collect();
            if ks.iter().any(|k| !matches!(k, TapeKind::Plain(_))) {
                TapeKind::Tuple(ks)
            } else {
                TapeKind::Plain(ty.clone())
            }
        }
        _ => TapeKind::Plain(ty.clone()),
    }
}

fn flatten_tuple_ty(ty: &TypeExpr, out: &mut Vec<TypeExpr>) {
    if let TypeExpr::Tuple(a, b, more) = ty {
        out.push((**a).clone());
        if *more {
            flatten_tuple_ty(b, out);
        } else {
            out.push((**b).clone());
        }
    } else {
        out.push(ty.clone());
    }
}

fn flatten_tuple_pat<'a>(pat: &'a Pat, expected_len: usize, out: &mut Vec<&'a Pat>) {
    if expected_len > 1
        && let Pat::Tuple(a, b, _, _) = pat
    {
        out.push(a.as_ref());
        flatten_tuple_pat(b.as_ref(), expected_len - 1, out);
    } else {
        out.push(pat);
    }
}

fn bind_pat_env(
    pat: &Pat,
    kind: &TapeKind,
    state: Option<BTreeSet<String>>,
    elem_states: &[Option<BTreeSet<String>>],
    env: &mut RuleEnv,
    ctx: &SubmachineContext<'_>,
) {
    match pat {
        Pat::Var(v, _) => {
            env.kinds.insert(v.clone(), kind.clone());
            if let Some(st) = state {
                env.states.insert(v.clone(), st);
            } else {
                env.states.remove(v);
            }
            if elem_states.is_empty() {
                env.opt_states.remove(v);
            } else {
                env.opt_states.insert(v.clone(), elem_states.to_vec());
            }
        }
        Pat::At(v, inner, _) => {
            let state = narrowed_state(inner, kind).or(state);
            bind_pat_env(
                &Pat::Var(v.clone(), Span::default()),
                kind,
                state.clone(),
                elem_states,
                env,
                ctx,
            );
            bind_pat_env(inner, kind, state, elem_states, env, ctx);
        }
        Pat::Tuple(..) => {
            if let TapeKind::Tuple(ks) = kind {
                let mut pats = Vec::new();
                flatten_tuple_pat(pat, ks.len(), &mut pats);
                for (i, p) in pats.into_iter().enumerate() {
                    if let Some(k) = ks.get(i) {
                        let st = elem_states.get(i).cloned().flatten();
                        bind_pat_env(p, k, st, &[], env, ctx);
                    }
                }
            } else {
                unbind_pat_env(pat, env);
            }
        }
        Pat::Some(inner, _) => match kind {
            TapeKind::OptSubMachine(mname) => {
                let st = elem_states.first().cloned().flatten().or_else(|| {
                    ctx.machines
                        .get(mname)
                        .filter(|m| !m.states.is_empty())
                        .map(all_machine_states)
                });
                bind_pat_env(
                    inner,
                    &TapeKind::SubMachine(mname.clone()),
                    st,
                    &[],
                    env,
                    ctx,
                );
            }
            TapeKind::OptTuple(ks) => {
                bind_pat_env(
                    inner,
                    &TapeKind::Tuple(ks.clone()),
                    None,
                    elem_states,
                    env,
                    ctx,
                );
            }
            _ => unbind_pat_env(pat, env),
        },
        _ => unbind_pat_env(pat, env),
    }
}

fn lower_state_expr(
    se: &StateExpr,
    env: &RuleEnv,
    ctx: &mut SubmachineContext<'_>,
) -> Result<StateExpr, LangError> {
    match se {
        StateExpr::Unit(s) => Ok(StateExpr::Unit(s.clone())),
        StateExpr::Tuple(s, es) => {
            let mut nes = Vec::with_capacity(es.len());
            for e in es {
                nes.push(lower_expr(e, None, env, ctx)?.expr);
            }
            Ok(StateExpr::Tuple(s.clone(), nes))
        }
        StateExpr::Struct(s, fs) => {
            let mut nfs = Vec::with_capacity(fs.len());
            for (k, e) in fs {
                nfs.push((k.clone(), lower_expr(e, None, env, ctx)?.expr));
            }
            Ok(StateExpr::Struct(s.clone(), nfs))
        }
        StateExpr::If {
            cond,
            then_st,
            else_st,
        } => Ok(StateExpr::If {
            cond: Box::new(lower_expr(cond, None, env, ctx)?.expr),
            then_st: Box::new(lower_state_expr(then_st, env, ctx)?),
            else_st: Box::new(lower_state_expr(else_st, env, ctx)?),
        }),
        StateExpr::Match { scrutinee, arms } => {
            let ns = lower_expr(scrutinee, None, env, ctx)?;
            let mut narms = Vec::with_capacity(arms.len());
            for (pat, arm_st) in arms {
                let mut aenv = env.clone();
                bind_pat_env(
                    pat,
                    &ns.kind,
                    ns.state.clone(),
                    &ns.elem_states,
                    &mut aenv,
                    ctx,
                );
                narms.push((lowered_pat(pat, ctx), lower_state_expr(arm_st, &aenv, ctx)?));
            }
            Ok(StateExpr::Match {
                scrutinee: Box::new(ns.expr),
                arms: narms,
            })
        }
    }
}

fn lower_expr(
    expr: &Expr,
    expected: Option<&TapeKind>,
    env: &RuleEnv,
    ctx: &mut SubmachineContext<'_>,
) -> Result<LoweredExpr, LangError> {
    Ok(lower_untyped(expr, expected, env, ctx)?.narrowed(expr, ctx))
}

#[expect(
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "checks typestate/encapsulation and lowers pure sub-machine expressions"
)]
fn lower_untyped(
    expr: &Expr,
    expected: Option<&TapeKind>,
    env: &RuleEnv,
    ctx: &mut SubmachineContext<'_>,
) -> Result<LoweredExpr, LangError> {
    let sp = expr.span();
    match expr {
        Expr::Var(v, _) => {
            let Some(kind) = env.kinds.get(v).cloned() else {
                return Ok(LoweredExpr::opaque(expr, expr.clone(), ctx));
            };
            let state = env.states.get(v).cloned();
            let elem_states = env.opt_states.get(v).cloned().unwrap_or_default();
            Ok(LoweredExpr {
                expr: expr.clone(),
                kind,
                state,
                elem_states,
            })
        }

        // Private sub-machine tape encapsulation check!
        Expr::Field { base, field, span } => {
            let lb = lower_expr(base, None, env, ctx)?;
            if let TapeKind::SubMachine(mname) = &lb.kind {
                return Err(LangError::refusal(
                    "private-submachine-tape",
                    *span,
                    format!(
                        "cannot access private tape `.{field}` on sub-machine `{mname}` directly; call a rule instead"
                    ),
                ));
            }
            Ok(LoweredExpr::unknown(Expr::Field {
                base: Box::new(lb.expr),
                field: field.clone(),
                span: *span,
            }))
        }

        // `sub is SubMachine::StatePat` -> `sub.__state is SubMachine__State::StatePat`
        Expr::IsPat {
            expr: inner,
            pat,
            span,
        } => {
            let li = lower_expr(inner, None, env, ctx)?.tracked(inner, ctx);
            if let TapeKind::SubMachine(mname) = &li.kind
                && let Some(new_pat) = rewrite_submachine_state_pat(pat, mname, ctx.machines)
            {
                return Ok(LoweredExpr::plain(
                    Expr::IsPat {
                        expr: Box::new(Expr::Field {
                            base: Box::new(li.expr),
                            field: "__state".to_owned(),
                            span: *span,
                        }),
                        pat: new_pat,
                        span: *span,
                    },
                    TypeExpr::Bool,
                ));
            }
            Ok(LoweredExpr::plain(
                Expr::IsPat {
                    expr: Box::new(li.expr),
                    pat: lowered_pat(pat, ctx),
                    span: *span,
                },
                TypeExpr::Bool,
            ))
        }

        // `SubMachine::init({ ... })` inside a rule (e.g. `Pool::spawn(pr, Projectile::init({ ... }))`)
        Expr::MachineInit {
            machine,
            fields,
            span,
            ..
        } => {
            let machine = &initialized(expr, machine, ctx.types, &ctx.own_args, ctx.machines);
            if let Some(m) = ctx.machines.get(machine).cloned() {
                ensure_machine_synthesized(machine, ctx);
                let mut struct_fields = Vec::new();
                let mut init_st = None;
                if let Some(first_st) = m.states.first() {
                    struct_fields.push((
                        "__state".to_owned(),
                        Expr::QualCall {
                            explicit_type_args: Vec::new(),
                            ns: state_enum_name(machine, ctx.machines),
                            op: first_st.name.clone(),
                            args: None,
                            span: *span,
                        },
                    ));
                    let mut s = BTreeSet::new();
                    s.insert(first_st.name.clone());
                    init_st = Some(s);
                }
                for (fname, fexpr) in fields {
                    let fexp = lower_expr(fexpr, None, env, ctx)?;
                    struct_fields.push((fname.clone(), fexp.expr));
                }
                return Ok(LoweredExpr::submachine(
                    Expr::StructLit {
                        explicit_type_args: Vec::new(),
                        name: machine_repr_name(machine),
                        base: None,
                        fields: struct_fields,
                        span: *span,
                    },
                    machine.clone(),
                    init_st,
                ));
            }
            Ok(LoweredExpr::opaque(expr, expr.clone(), ctx))
        }

        // Pure sub-machine rule call `sub.rule(args...)` or `sub.run()`
        Expr::MethodCall {
            base,
            method,
            args,
            span,
        } => {
            let lb = lower_expr(base, None, env, ctx)?.tracked(base, ctx);
            if let TapeKind::SubMachine(mname) = &lb.kind {
                return lower_submachine_call(
                    &lb.expr,
                    mname,
                    lb.state.as_ref(),
                    method,
                    args,
                    None,
                    *span,
                    env,
                    ctx,
                );
            }
            let mut nargs = Vec::with_capacity(args.len());
            for a in args {
                nargs.push(lower_expr(a, None, env, ctx)?.expr);
            }
            let call = Expr::MethodCall {
                base: Box::new(lb.expr),
                method: method.clone(),
                args: nargs,
                span: *span,
            };
            Ok(LoweredExpr::opaque(expr, call, ctx))
        }

        // One-shot effect handler `handle c.step_instr(args) with BusMem => b`
        Expr::HandleEffect {
            expr: inner,
            handlers,
            span,
        } => {
            let Expr::MethodCall {
                base, method, args, ..
            } = inner.as_ref()
            else {
                return Err(LangError::refusal(
                    "effect-handler-mismatch",
                    *span,
                    "`handle <expr> with ...` expects a sub-machine rule call like `c.step_instr()`",
                ));
            };
            let lb = lower_expr(base, None, env, ctx)?.tracked(base, ctx);
            let TapeKind::SubMachine(mname) = &lb.kind else {
                return Err(LangError::refusal(
                    "effect-handler-mismatch",
                    *span,
                    "`handle <expr> with ...` receiver must be a sub-machine value",
                ));
            };
            let mut lowered_handlers: Vec<(String, String, LoweredExpr)> =
                Vec::with_capacity(handlers.len());
            for (eff_name, hexpr) in handlers {
                let lh = lower_expr(hexpr, None, env, ctx)?.tracked(hexpr, ctx);
                let TapeKind::SubMachine(hmname) = &lh.kind else {
                    return Err(LangError::refusal(
                        "effect-handler-mismatch",
                        hexpr.span(),
                        format!("handler for effect `{eff_name}` must be a sub-machine value"),
                    ));
                };
                lowered_handlers.push((eff_name.clone(), hmname.clone(), lh));
            }
            lower_submachine_call(
                &lb.expr,
                mname,
                lb.state.as_ref(),
                method,
                args,
                Some(&lowered_handlers),
                *span,
                env,
                ctx,
            )
        }

        // Pool::* & Map::get / Map::map_step on sub-machine collections
        Expr::QualCall {
            explicit_type_args,
            ns,
            op,
            args: Some(args),
            span,
        } => {
            let checked;
            let expected = if ns == "Pool" && op == "empty" && expected.is_none() {
                checked = checked_kind(expr, ctx);
                checked.as_ref()
            } else {
                expected
            };
            let mut out = lower_qual_call(ns, op, args, expected, *span, env, ctx)?;
            if let Expr::QualCall {
                ns: out_ns,
                op: out_op,
                explicit_type_args: out_args,
                ..
            } = &mut out.expr
                && out_ns == ns
                && out_op == op
            {
                out_args.clone_from(explicit_type_args);
            }
            Ok(if matches!(out.kind, TapeKind::Plain(_)) {
                LoweredExpr::opaque(expr, out.expr, ctx)
            } else {
                out
            })
        }

        // `match (scrutinee) { ... }`: supports sub-machine state matching AND Option<SubMachine> narrowing!
        Expr::Match {
            scrutinee,
            arms,
            span,
        } => lower_match(scrutinee, arms, expected, *span, env, ctx),

        Expr::Let {
            pat,
            ty,
            value,
            body,
            span,
        } => {
            let exp_val = ty.as_deref().map(|t| type_to_kind(t, ctx));
            let lv = lower_expr(value, exp_val.as_ref(), env, ctx)?;
            let mut inner = env.clone();
            bind_pat_env(pat, &lv.kind, lv.state, &lv.elem_states, &mut inner, ctx);
            let lb = lower_expr(body, expected, &inner, ctx)?;
            Ok(LoweredExpr {
                expr: Expr::Let {
                    pat: lowered_pat(pat, ctx),
                    ty: ty
                        .clone()
                        .map(|t| Box::new(lower_type_for_submachines(&t, ctx))),
                    value: Box::new(lv.expr),
                    body: Box::new(lb.expr),
                    span: *span,
                },
                kind: lb.kind,
                state: lb.state,
                elem_states: lb.elem_states,
            })
        }

        Expr::If {
            cond,
            then_br,
            else_br,
            span,
        } => {
            let lc = lower_expr(cond, None, env, ctx)?;
            let lt = lower_expr(then_br, expected, env, ctx)?;
            let le = lower_expr(else_br, expected, env, ctx)?;
            let (merged_kind, merged_state, merged_elems) =
                join_branch_abstractions(lt.kind, lt.state, lt.elem_states, le.kind, le.state, le.elem_states);
            Ok(LoweredExpr {
                expr: Expr::If {
                    cond: Box::new(lc.expr),
                    then_br: Box::new(lt.expr),
                    else_br: Box::new(le.expr),
                    span: *span,
                },
                kind: merged_kind,
                state: merged_state,
                elem_states: merged_elems,
            })
        }

        Expr::Tuple(a, b, flat, span) => {
            let la = lower_expr(a, None, env, ctx)?;
            let lb = lower_expr(b, None, env, ctx)?;
            let mut ks = vec![la.kind.clone()];
            let mut sts = vec![la.state.clone()];
            let right_is_tail = *flat;
            if right_is_tail && let TapeKind::Tuple(mut rks) = lb.kind {
                ks.append(&mut rks);
                if lb.elem_states.is_empty() {
                    sts.resize(ks.len(), None);
                } else {
                    sts.extend(lb.elem_states);
                }
            } else {
                ks.push(lb.kind);
                sts.push(lb.state);
            }
            let kind = if ks.iter().any(|k| !matches!(k, TapeKind::Plain(_))) {
                TapeKind::Tuple(ks)
            } else {
                TapeKind::Plain(TypeExpr::Unit)
            };
            Ok(LoweredExpr {
                expr: Expr::Tuple(Box::new(la.expr), Box::new(lb.expr), *flat, *span),
                kind,
                state: None,
                elem_states: sts,
            })
        }

        Expr::ListFold {
            list,
            init,
            acc_var,
            acc_span,
            elem_var,
            elem_span,
            body,
            explicit_type_args,
            span,
        } => {
            let ll = lower_expr(list, None, env, ctx)?;
            let li = lower_expr(init, None, env, ctx)?;
            let mut acc_kind = li.kind.clone();
            let mut acc_state = li.state.clone();
            let mut acc_elems = li.elem_states.clone();
            let mut final_body_expr;
            loop {
                let mut inner = env.clone();
                inner.unbind(acc_var);
                inner.unbind(elem_var);
                inner.kinds.insert(acc_var.clone(), acc_kind.clone());
                if let Some(st) = &acc_state {
                    inner.states.insert(acc_var.clone(), st.clone());
                }
                if !acc_elems.is_empty() {
                    inner.opt_states.insert(acc_var.clone(), acc_elems.clone());
                }
                let lb = lower_expr(body, Some(&li.kind), &inner, ctx)?;
                final_body_expr = lb.expr;
                let (next_kind, next_state, next_elems) = join_branch_abstractions(
                    acc_kind.clone(),
                    acc_state.clone(),
                    acc_elems.clone(),
                    lb.kind,
                    lb.state,
                    lb.elem_states,
                );
                if next_kind == acc_kind && next_state == acc_state && next_elems == acc_elems {
                    break;
                }
                acc_kind = next_kind;
                acc_state = next_state;
                acc_elems = next_elems;
            }
            Ok(LoweredExpr {
                expr: Expr::ListFold {
                    explicit_type_args: explicit_type_args.clone(),
                    list: Box::new(ll.expr),
                    init: Box::new(li.expr),
                    acc_var: acc_var.clone(),
                    acc_span: *acc_span,
                    elem_var: elem_var.clone(),
                    elem_span: *elem_span,
                    body: Box::new(final_body_expr),
                    span: *span,
                },
                kind: acc_kind,
                state: acc_state,
                elem_states: acc_elems,
            })
        }

        Expr::Binary { op, lhs, rhs, span } => {
            let l = lower_expr(lhs, None, env, ctx)?;
            let r = lower_expr(rhs, None, env, ctx)?;
            Ok(LoweredExpr::plain(
                Expr::Binary {
                    op: *op,
                    lhs: Box::new(l.expr),
                    rhs: Box::new(r.expr),
                    span: *span,
                },
                TypeExpr::Unit,
            ))
        }
        Expr::Unary { op, expr: x, span } => {
            let lx = lower_expr(x, None, env, ctx)?;
            Ok(LoweredExpr::plain(
                Expr::Unary {
                    op: *op,
                    expr: Box::new(lx.expr),
                    span: *span,
                },
                TypeExpr::Unit,
            ))
        }
        Expr::Some(x, span) => {
            let lx = lower_expr(x, None, env, ctx)?;
            let kind = match lx.kind {
                TapeKind::SubMachine(m) => TapeKind::OptSubMachine(m),
                TapeKind::Tuple(ks) => TapeKind::OptTuple(ks),
                TapeKind::Plain(_) => TapeKind::Plain(TypeExpr::Unit),
                TapeKind::Unknown
                | TapeKind::MapSubMachine(..)
                | TapeKind::PoolSubMachine(_)
                | TapeKind::OptSubMachine(_)
                | TapeKind::OptTuple(_) => TapeKind::Unknown,
            };
            Ok(LoweredExpr {
                expr: Expr::Some(Box::new(lx.expr), *span),
                kind,
                state: None,
                elem_states: if lx.state.is_some() {
                    vec![lx.state]
                } else {
                    lx.elem_states
                },
            })
        }
        Expr::Ok(x, span) => Ok(LoweredExpr::plain(
            Expr::Ok(Box::new(lower_expr(x, None, env, ctx)?.expr), *span),
            TypeExpr::Unit,
        )),
        Expr::Err(x, span) => Ok(LoweredExpr::plain(
            Expr::Err(Box::new(lower_expr(x, None, env, ctx)?.expr), *span),
            TypeExpr::Unit,
        )),
        Expr::Try(x, span) => {
            let lx = lower_expr(x, None, env, ctx)?;
            let source = expr;
            let expr = Expr::Try(Box::new(lx.expr), *span);
            Ok(match lx.kind {
                TapeKind::OptSubMachine(m) => LoweredExpr::submachine(
                    expr,
                    m,
                    lx.elem_states.into_iter().next().flatten(),
                ),
                TapeKind::OptTuple(ks) => LoweredExpr {
                    expr,
                    kind: TapeKind::Tuple(ks),
                    state: None,
                    elem_states: lx.elem_states,
                },
                TapeKind::Plain(_) => LoweredExpr::opaque(source, expr, ctx),
                TapeKind::Unknown
                | TapeKind::SubMachine(_)
                | TapeKind::MapSubMachine(..)
                | TapeKind::PoolSubMachine(_)
                | TapeKind::Tuple(_) => LoweredExpr::unknown(expr),
            })
        }
        Expr::Discard(x, span) => Ok(LoweredExpr::plain(
            Expr::Discard(Box::new(lower_expr(x, None, env, ctx)?.expr), *span),
            TypeExpr::Unit,
        )),
        Expr::List(es, span) => {
            let mut nes = Vec::with_capacity(es.len());
            for e in es {
                nes.push(lower_expr(e, None, env, ctx)?.expr);
            }
            Ok(LoweredExpr::plain(Expr::List(nes, *span), TypeExpr::Unit))
        }
        Expr::ListCons { head, tail, span } => Ok(LoweredExpr::plain(
            Expr::ListCons {
                head: Box::new(lower_expr(head, None, env, ctx)?.expr),
                tail: Box::new(lower_expr(tail, None, env, ctx)?.expr),
                span: *span,
            },
            TypeExpr::Unit,
        )),
        Expr::Call {
            callee,
            explicit_type_args,
            args,
            span,
        } => {
            let mut nargs = Vec::with_capacity(args.len());
            for a in args {
                nargs.push(lower_expr(a, None, env, ctx)?.expr);
            }
            Ok(LoweredExpr::unknown(Expr::Call {
                explicit_type_args: explicit_type_args.clone(),
                callee: callee.clone(),
                args: nargs,
                span: *span,
            }))
        }
        Expr::StructLit {
            explicit_type_args,
            name,
            base,
            fields,
            span,
        } => {
            let nb = match base {
                Some(b) => Some(Box::new(lower_expr(b, None, env, ctx)?.expr)),
                None => None,
            };
            let mut nfs = Vec::with_capacity(fields.len());
            for (k, v) in fields {
                nfs.push((k.clone(), lower_expr(v, None, env, ctx)?.expr));
            }
            Ok(LoweredExpr::plain(
                Expr::StructLit {
                    explicit_type_args: explicit_type_args.clone(),
                    name: name.clone(),
                    base: nb,
                    fields: nfs,
                    span: *span,
                },
                TypeExpr::Named(name.clone(), Vec::new()),
            ))
        }
        Expr::CtorStruct {
            enum_name,
            variant,
            explicit_type_args,
            fields,
            span,
        } => {
            let mut nfs = Vec::with_capacity(fields.len());
            for (k, v) in fields {
                nfs.push((k.clone(), lower_expr(v, None, env, ctx)?.expr));
            }
            Ok(LoweredExpr::plain(
                Expr::CtorStruct {
                    enum_name: enum_name.clone(),
                    variant: variant.clone(),
                    explicit_type_args: explicit_type_args.clone(),
                    fields: nfs,
                    span: *span,
                },
                TypeExpr::Named(enum_name.clone(), Vec::new()),
            ))
        }
        Expr::Assert { cond, rest, span } => {
            let lc = lower_expr(cond, None, env, ctx)?;
            let Some(r) = rest else {
                return Ok(LoweredExpr::plain(
                    Expr::Assert {
                        cond: Box::new(lc.expr),
                        rest: None,
                        span: *span,
                    },
                    TypeExpr::Unit,
                ));
            };
            let lr = lower_expr(r, expected, env, ctx)?;
            Ok(LoweredExpr {
                expr: Expr::Assert {
                    cond: Box::new(lc.expr),
                    rest: Some(Box::new(lr.expr)),
                    span: *span,
                },
                kind: lr.kind,
                state: lr.state,
                elem_states: lr.elem_states,
            })
        }
        Expr::Lambda { params, body, span } => {
            let mut inner = env.clone();
            for p in params {
                unbind_pat_env(p, &mut inner);
            }
            let lb = lower_expr(body, None, &inner, ctx)?;
            Ok(LoweredExpr::plain(
                Expr::Lambda {
                    params: params.clone(),
                    body: Box::new(lb.expr),
                    span: *span,
                },
                TypeExpr::Unit,
            ))
        }
        Expr::Forall {
            var,
            list_id,
            pred,
            span,
        }
        | Expr::Exists {
            var,
            list_id,
            pred,
            span,
        } => {
            let mut inner = env.clone();
            inner.unbind(var);
            let lp = lower_expr(pred, None, &inner, ctx)?.expr;
            let (var, list_id, pred, span) = (var.clone(), list_id.clone(), Box::new(lp), *span);
            Ok(LoweredExpr::plain(
                if matches!(expr, Expr::Forall { .. }) {
                    Expr::Forall {
                        var,
                        list_id,
                        pred,
                        span,
                    }
                } else {
                    Expr::Exists {
                        var,
                        list_id,
                        pred,
                        span,
                    }
                },
                TypeExpr::Bool,
            ))
        }
        Expr::Pipe { lhs, rhs, span } => Ok(LoweredExpr::unknown(Expr::Pipe {
            lhs: Box::new(lower_expr(lhs, None, env, ctx)?.expr),
            rhs: Box::new(lower_expr(rhs, None, env, ctx)?.expr),
            span: *span,
        })),
        Expr::TupleList(es, span) => {
            let mut nes = Vec::with_capacity(es.len());
            for e in es {
                nes.push(lower_expr(e, None, env, ctx)?.expr);
            }
            Ok(LoweredExpr::unknown(Expr::TupleList(nes, *span)))
        }
        Expr::Unit(_)
        | Expr::Int(..)
        | Expr::BigInt(..)
        | Expr::Float(..)
        | Expr::Bool(..)
        | Expr::Str(..)
        | Expr::None(_)
        | Expr::QualCall { args: None, .. } => Ok(LoweredExpr::plain(expr.clone(), TypeExpr::Unit)),
        Expr::Unconstrained(..) | Expr::MachineRun { .. } | Expr::TemporalMatch { .. } => {
            let _ = sp;
            Ok(LoweredExpr::unknown(expr.clone()))
        }
    }
}

/// Remove every binder of `pat` from `env`, so that a pattern binder shadows any tracked
/// sub-machine variable of the same name.
fn unbind_pat_env(pat: &Pat, env: &mut RuleEnv) {
    let mut names = Vec::new();
    let _ = crate::lang::usefulness::collect_binders(pat, &mut names, &mut false, &|_| Ok(()));
    for n in names {
        env.unbind(&n);
    }
}

#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "validates typestate and lowers direct or effect-handled sub-machine call"
)]
fn lower_submachine_call(
    base_expr: &Expr,
    mname: &str,
    cur_state: Option<&BTreeSet<String>>,
    method: &str,
    args: &[Expr],
    handlers: Option<&[(String, String, LoweredExpr)]>,
    span: Span,
    env: &RuleEnv,
    ctx: &mut SubmachineContext<'_>,
) -> Result<LoweredExpr, LangError> {
    let Some(m) = ctx.machines.get(mname).cloned() else {
        return Err(LangError::refusal(
            "unknown-submachine-rule",
            span,
            format!("unknown sub-machine `{mname}`"),
        ));
    };
    ensure_machine_synthesized(mname, ctx);
    check_effect_row(&m, handlers, span, ctx)?;

    // `.run()` is autonomous quiescence only when the machine declares no rule named `run`;
    // a declared `rule run` is dispatched like every other rule (same resolution as typecheck).
    if method == "run"
        && args.is_empty()
        && handlers.is_none()
        && !m.rules.iter().any(|r| r.name == "run")
    {
        let all_st = if m.states.is_empty() {
            None
        } else {
            Some(all_machine_states(&m))
        };
        return Ok(LoweredExpr::submachine(
            Expr::Call {
                explicit_type_args: Vec::new(),
                callee: super::synth::quiesce_fn_name(mname),
                args: vec![base_expr.clone()],
                span,
            },
            mname.to_owned(),
            all_st,
        ));
    }

    let Some(rule) = m.rules.iter().find(|r| r.name == method).cloned() else {
        return Err(LangError::refusal(
            "unknown-submachine-rule",
            span,
            format!("sub-machine `{mname}` has no rule `{method}`"),
        ));
    };

    // Finite-state typestate check (fail-closed: unknown `cur_state` defaults to ⊤ = all states!).
    let mut next_sub_state: Option<BTreeSet<String>> = None;
    if !m.states.is_empty()
        && let Some(st) = &rule.state_trans
    {
        let req_from = state_pat_name(&st.from);
        let fallback_all;
        let poss = if let Some(s) = cur_state {
            s
        } else {
            fallback_all = all_machine_states(&m);
            &fallback_all
        };
        if poss.len() != 1 || !poss.contains(req_from) {
            return Err(LangError::refusal(
                "wrong-submachine-state",
                span,
                format!(
                    "calling `{mname}::{method}` requires state `{req_from}`, but sub-machine may be in {poss:?}"
                ),
            ));
        }
        next_sub_state = call_targets(&rule);
    } else if !m.states.is_empty() {
        next_sub_state = cur_state.cloned();
    }

    let mut lowered_args = Vec::with_capacity(args.len() + 4);
    lowered_args.push(base_expr.clone());

    if let Some(hs) = handlers {
        let pairs: Vec<(String, String)> = hs
            .iter()
            .map(|(eff, hm, _)| (eff.clone(), hm.clone()))
            .collect();
        let (fn_name, guarded, has_ret) =
            ensure_effect_handled_rule_synthesized(mname, method, &pairs, span, ctx)?;
        for (_, _, lh) in hs {
            lowered_args.push(lh.expr.clone());
        }
        for a in args {
            lowered_args.push(lower_expr(a, None, env, ctx)?.expr);
        }
        let call = Expr::Call {
            explicit_type_args: Vec::new(),
            callee: fn_name,
            args: lowered_args,
            span,
        };
        let mut ks = vec![TapeKind::SubMachine(mname.to_owned())];
        let mut elem_sts = vec![next_sub_state];
        for (_, hm, lh) in hs {
            ks.push(TapeKind::SubMachine(hm.clone()));
            elem_sts.push(lh.state.clone());
        }
        if has_ret {
            ks.push(TapeKind::Plain(
                rule.ret_ty.clone().unwrap_or(TypeExpr::Unit),
            ));
            elem_sts.push(None);
        }
        let kind = if guarded {
            TapeKind::OptTuple(ks)
        } else {
            TapeKind::Tuple(ks)
        };
        return Ok(LoweredExpr {
            expr: call,
            kind,
            state: None,
            elem_states: elem_sts,
        });
    }

    for a in args {
        lowered_args.push(lower_expr(a, None, env, ctx)?.expr);
    }
    let call = Expr::Call {
        explicit_type_args: Vec::new(),
        callee: format!("{mname}__call_{method}"),
        args: lowered_args,
        span,
    };
    let guarded = rule_is_guarded(&rule);
    let has_ret = rule
        .ret_ty
        .as_ref()
        .is_some_and(|t| !matches!(t, TypeExpr::Unit));
    match (guarded, has_ret) {
        (false, false) => Ok(LoweredExpr::submachine(
            call,
            mname.to_owned(),
            next_sub_state,
        )),
        (false, true) => Ok(LoweredExpr {
            expr: call,
            kind: TapeKind::Tuple(vec![
                TapeKind::SubMachine(mname.to_owned()),
                TapeKind::Plain(rule.ret_ty.unwrap_or(TypeExpr::Unit)),
            ]),
            state: None,
            elem_states: vec![next_sub_state, None],
        }),
        (true, false) => Ok(LoweredExpr {
            expr: call,
            kind: TapeKind::OptSubMachine(mname.to_owned()),
            state: None,
            elem_states: vec![next_sub_state],
        }),
        (true, true) => Ok(LoweredExpr {
            expr: call,
            kind: TapeKind::OptTuple(vec![
                TapeKind::SubMachine(mname.to_owned()),
                TapeKind::Plain(rule.ret_ty.unwrap_or(TypeExpr::Unit)),
            ]),
            state: None,
            elem_states: vec![next_sub_state, None],
        }),
    }
}

#[expect(
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "lowers Pool::* and Map::* sub-machine combinators"
)]
fn lower_qual_call(
    ns: &str,
    op: &str,
    args: &[Expr],
    expected: Option<&TapeKind>,
    span: Span,
    env: &RuleEnv,
    ctx: &mut SubmachineContext<'_>,
) -> Result<LoweredExpr, LangError> {
    match (ns, op) {
        ("Pool", "empty") if args.is_empty() => {
            if let Some(TapeKind::PoolSubMachine(mname)) = expected {
                ensure_pool_synthesized(mname, ctx);
                return Ok(LoweredExpr {
                    expr: Expr::Call {
                        explicit_type_args: Vec::new(),
                        callee: format!("{}__empty", pool_repr_name(mname)),
                        args: Vec::new(),
                        span,
                    },
                    kind: TapeKind::PoolSubMachine(mname.clone()),
                    state: None,
                    elem_states: Vec::new(),
                });
            }
            Ok(LoweredExpr::plain(
                Expr::QualCall {
                    explicit_type_args: Vec::new(),
                    ns: ns.to_owned(),
                    op: op.to_owned(),
                    args: Some(Vec::new()),
                    span,
                },
                TypeExpr::Unit,
            ))
        }
        ("Pool", "spawn") if args.len() == 2 => {
            let lp = lower_expr(&args[0], None, env, ctx)?.tracked(&args[0], ctx);
            let le = lower_expr(&args[1], None, env, ctx)?;
            if let TapeKind::PoolSubMachine(mname) = &lp.kind {
                check_spawn_not_terminal(mname, &le, args[1].span(), ctx)?;
                ensure_pool_synthesized(mname, ctx);
                return Ok(LoweredExpr {
                    expr: Expr::Call {
                        explicit_type_args: Vec::new(),
                        callee: format!("{}__spawn", pool_repr_name(mname)),
                        args: vec![lp.expr, le.expr],
                        span,
                    },
                    kind: TapeKind::PoolSubMachine(mname.clone()),
                    state: None,
                    elem_states: Vec::new(),
                });
            }
            Ok(LoweredExpr::plain(
                Expr::QualCall {
                    explicit_type_args: Vec::new(),
                    ns: ns.to_owned(),
                    op: op.to_owned(),
                    args: Some(vec![lp.expr, le.expr]),
                    span,
                },
                TypeExpr::Unit,
            ))
        }
        ("Pool", "len") if args.len() == 1 => {
            let lp = lower_expr(&args[0], None, env, ctx)?.tracked(&args[0], ctx);
            if matches!(lp.kind, TapeKind::PoolSubMachine(_)) {
                return Ok(LoweredExpr::plain(
                    Expr::QualCall {
                        explicit_type_args: Vec::new(),
                        ns: "List".to_owned(),
                        op: "len".to_owned(),
                        args: Some(vec![Expr::QualCall {
                            explicit_type_args: Vec::new(),
                            ns: "Map".to_owned(),
                            op: "entries".to_owned(),
                            args: Some(vec![Expr::Field {
                                base: Box::new(lp.expr),
                                field: "items".to_owned(),
                                span,
                            }]),
                            span,
                        }]),
                        span,
                    },
                    TypeExpr::U64,
                ));
            }
            Ok(LoweredExpr::plain(
                Expr::QualCall {
                    explicit_type_args: Vec::new(),
                    ns: ns.to_owned(),
                    op: op.to_owned(),
                    args: Some(vec![lp.expr]),
                    span,
                },
                TypeExpr::U64,
            ))
        }
        ("Pool", "entries") if args.len() == 1 => {
            let lp = lower_expr(&args[0], None, env, ctx)?.tracked(&args[0], ctx);
            if matches!(lp.kind, TapeKind::PoolSubMachine(_)) {
                return Ok(LoweredExpr::plain(
                    Expr::QualCall {
                        explicit_type_args: Vec::new(),
                        ns: "Map".to_owned(),
                        op: "entries".to_owned(),
                        args: Some(vec![Expr::Field {
                            base: Box::new(lp.expr),
                            field: "items".to_owned(),
                            span,
                        }]),
                        span,
                    },
                    TypeExpr::Unit,
                ));
            }
            Ok(LoweredExpr::plain(
                Expr::QualCall {
                    explicit_type_args: Vec::new(),
                    ns: ns.to_owned(),
                    op: op.to_owned(),
                    args: Some(vec![lp.expr]),
                    span,
                },
                TypeExpr::Unit,
            ))
        }
        ("Pool" | "Map", "map_step") if args.len() == 2 => {
            let lc = lower_expr(&args[0], None, env, ctx)?.tracked(&args[0], ctx);
            let is_pool = ns == "Pool";
            let (mname, coll_kind) = match &lc.kind {
                TapeKind::PoolSubMachine(m) if is_pool => (m.clone(), lc.kind.clone()),
                TapeKind::MapSubMachine(_, m) if !is_pool => (m.clone(), lc.kind.clone()),
                _ => {
                    return Err(LangError::refusal(
                        "unknown-submachine-rule",
                        span,
                        format!("`{ns}::map_step` requires a `Pool<M>` or `Map<K, M>` collection"),
                    ));
                }
            };
            let Expr::Lambda { params, body, .. } = &args[1] else {
                return Err(LangError::refusal(
                    "unknown-submachine-rule",
                    span,
                    format!("`{ns}::map_step` expects a 2-parameter lambda `|k, elem| ...`"),
                ));
            };
            if params.len() != 2 {
                return Err(LangError::refusal(
                    "unknown-submachine-rule",
                    span,
                    format!("`{ns}::map_step` lambda must take `(key, elem)`"),
                ));
            }
            let k_var = match &params[0] {
                Pat::Var(k, _) => k.clone(),
                _ => ctx.fresh("mk"),
            };
            let el_var = match &params[1] {
                Pat::Var(e, _) => e.clone(),
                _ => ctx.fresh("mel"),
            };
            let mut inner_env = env.clone();
            for p in params {
                unbind_pat_env(p, &mut inner_env);
            }
            inner_env
                .kinds
                .insert(el_var.clone(), TapeKind::SubMachine(mname.clone()));
            if let Some(m) = ctx.machines.get(&mname)
                && !m.states.is_empty()
            {
                let elem_states = if is_pool {
                    // Pool<M> guarantees every member is in a non-terminal state!
                    non_terminal_states(m)
                } else {
                    all_machine_states(m)
                };
                inner_env.states.insert(el_var.clone(), elem_states);
            }
            let lbody = lower_expr(body, None, &inner_env, ctx)?;
            let body_returns_pair = matches!(lbody.kind, TapeKind::Tuple(ref ks) if ks.len() == 2);

            let pool_var = ctx.fresh("ms_pool");
            let acc_var = ctx.fresh("ms_acc");
            let acc_m = ctx.fresh("ms_m");
            let acc_out = ctx.fresh("ms_out");
            let pair_var = ctx.fresh("ms_kv");
            let next_el = ctx.fresh("ms_nel");
            let el_out = ctx.fresh("ms_elout");

            let insert_el = Expr::QualCall {
                explicit_type_args: Vec::new(),
                ns: "Map".to_owned(),
                op: "insert".to_owned(),
                args: Some(vec![
                    Expr::Var(acc_m.clone(), span),
                    Expr::Var(k_var.clone(), span),
                    Expr::Var(next_el.clone(), span),
                ]),
                span,
            };
            let next_map_expr = if is_pool {
                Expr::If {
                    cond: Box::new(Expr::Unary {
                        op: crate::lang::ast::UnOp::Not,
                        expr: Box::new(Expr::Call {
                            explicit_type_args: Vec::new(),
                            callee: format!("{mname}__is_terminal"),
                            args: vec![Expr::Var(next_el.clone(), span)],
                            span,
                        }),
                        span,
                    }),
                    then_br: Box::new(insert_el),
                    else_br: Box::new(Expr::Var(acc_m.clone(), span)),
                    span,
                }
            } else {
                insert_el
            };

            let fold_step = if body_returns_pair {
                Expr::Let {
                    pat: Pat::Tuple(
                        Box::new(Pat::Var(acc_m, span)),
                        Box::new(Pat::Var(acc_out.clone(), span)),
                        false,
                        span,
                    ),
                    ty: None,
                    value: Box::new(Expr::Var(acc_var.clone(), span)),
                    body: Box::new(Expr::Let {
                        pat: Pat::Tuple(
                            Box::new(Pat::Var(k_var.clone(), span)),
                            Box::new(Pat::Var(el_var, span)),
                            false,
                            span,
                        ),
                        ty: None,
                        value: Box::new(Expr::Var(pair_var.clone(), span)),
                        body: Box::new(Expr::Let {
                            pat: Pat::Tuple(
                                Box::new(Pat::Var(next_el, span)),
                                Box::new(Pat::Var(el_out.clone(), span)),
                                false,
                                span,
                            ),
                            ty: None,
                            value: Box::new(lbody.expr),
                            body: Box::new(Expr::Tuple(
                                Box::new(next_map_expr),
                                Box::new(Expr::QualCall {
                                    explicit_type_args: Vec::new(),
                                    ns: "List".to_owned(),
                                    op: "push".to_owned(),
                                    args: Some(vec![
                                        Expr::Var(acc_out, span),
                                        Expr::Tuple(
                                            Box::new(Expr::Var(k_var, span)),
                                            Box::new(Expr::Var(el_out, span)),
                                            false,
                                            span,
                                        ),
                                    ]),
                                    span,
                                }),
                                false,
                                span,
                            )),
                            span,
                        }),
                        span,
                    }),
                    span,
                }
            } else {
                // Body returned only `next_el` (Unit-return rule): push `(k, ())`
                Expr::Let {
                    pat: Pat::Tuple(
                        Box::new(Pat::Var(acc_m, span)),
                        Box::new(Pat::Var(acc_out.clone(), span)),
                        false,
                        span,
                    ),
                    ty: None,
                    value: Box::new(Expr::Var(acc_var.clone(), span)),
                    body: Box::new(Expr::Let {
                        pat: Pat::Tuple(
                            Box::new(Pat::Var(k_var.clone(), span)),
                            Box::new(Pat::Var(el_var, span)),
                            false,
                            span,
                        ),
                        ty: None,
                        value: Box::new(Expr::Var(pair_var.clone(), span)),
                        body: Box::new(Expr::Let {
                            pat: Pat::Var(next_el, span),
                            ty: None,
                            value: Box::new(lbody.expr),
                            body: Box::new(Expr::Tuple(
                                Box::new(next_map_expr),
                                Box::new(Expr::QualCall {
                                    explicit_type_args: Vec::new(),
                                    ns: "List".to_owned(),
                                    op: "push".to_owned(),
                                    args: Some(vec![
                                        Expr::Var(acc_out, span),
                                        Expr::Tuple(
                                            Box::new(Expr::Var(k_var, span)),
                                            Box::new(Expr::Unit(span)),
                                            false,
                                            span,
                                        ),
                                    ]),
                                    span,
                                }),
                                false,
                                span,
                            )),
                            span,
                        }),
                        span,
                    }),
                    span,
                }
            };

            let items_expr = if is_pool {
                Expr::Field {
                    base: Box::new(Expr::Var(pool_var.clone(), span)),
                    field: "items".to_owned(),
                    span,
                }
            } else {
                Expr::Var(pool_var.clone(), span)
            };

            let fold = Expr::ListFold {
                explicit_type_args: Vec::new(),
                list: Box::new(Expr::QualCall {
                    explicit_type_args: Vec::new(),
                    ns: "Map".to_owned(),
                    op: "entries".to_owned(),
                    args: Some(vec![items_expr]),
                    span,
                }),
                init: Box::new(Expr::Tuple(
                    Box::new(Expr::QualCall {
                        explicit_type_args: Vec::new(),
                        ns: "Map".to_owned(),
                        op: "empty".to_owned(),
                        args: Some(Vec::new()),
                        span,
                    }),
                    Box::new(Expr::List(Vec::new(), span)),
                    false,
                    span,
                )),
                acc_var,
                acc_span: span,
                elem_var: pair_var,
                elem_span: span,
                body: Box::new(fold_step),
                span,
            };

            let final_expr = if is_pool {
                let res_m = ctx.fresh("ms_rm");
                let res_l = ctx.fresh("ms_rl");
                Expr::Let {
                    pat: Pat::Var(pool_var.clone(), span),
                    ty: None,
                    value: Box::new(lc.expr),
                    body: Box::new(Expr::Let {
                        pat: Pat::Tuple(
                            Box::new(Pat::Var(res_m.clone(), span)),
                            Box::new(Pat::Var(res_l.clone(), span)),
                            false,
                            span,
                        ),
                        ty: None,
                        value: Box::new(fold),
                        body: Box::new(Expr::Tuple(
                            Box::new(Expr::StructLit {
                                explicit_type_args: Vec::new(),
                                name: pool_repr_name(&mname),
                                base: Some(Box::new(Expr::Var(pool_var, span))),
                                fields: vec![("items".to_owned(), Expr::Var(res_m, span))],
                                span,
                            }),
                            Box::new(Expr::Var(res_l, span)),
                            false,
                            span,
                        )),
                        span,
                    }),
                    span,
                }
            } else {
                Expr::Let {
                    pat: Pat::Var(pool_var, span),
                    ty: None,
                    value: Box::new(lc.expr),
                    body: Box::new(fold),
                    span,
                }
            };

            Ok(LoweredExpr {
                expr: final_expr,
                kind: TapeKind::Tuple(vec![coll_kind, TapeKind::Plain(TypeExpr::Unit)]),
                state: None,
                elem_states: vec![None, None],
            })
        }
        ("Map", "get") if args.len() == 2 => {
            let lm = lower_expr(&args[0], None, env, ctx)?;
            let lk = lower_expr(&args[1], None, env, ctx)?;
            let call = Expr::QualCall {
                explicit_type_args: Vec::new(),
                ns: "Map".to_owned(),
                op: "get".to_owned(),
                args: Some(vec![lm.expr, lk.expr]),
                span,
            };
            if let TapeKind::MapSubMachine(_, mname) = lm.kind {
                let all_st = ctx
                    .machines
                    .get(&mname)
                    .filter(|m| !m.states.is_empty())
                    .map(all_machine_states);
                return Ok(LoweredExpr {
                    expr: call,
                    kind: TapeKind::OptSubMachine(mname),
                    state: None,
                    elem_states: vec![all_st],
                });
            }
            Ok(LoweredExpr::plain(call, TypeExpr::Unit))
        }
        ("Map", "insert") if args.len() == 3 => {
            let lm = lower_expr(&args[0], None, env, ctx)?;
            let lk = lower_expr(&args[1], None, env, ctx)?;
            let lv = lower_expr(&args[2], None, env, ctx)?;
            Ok(LoweredExpr {
                expr: Expr::QualCall {
                    explicit_type_args: Vec::new(),
                    ns: "Map".to_owned(),
                    op: "insert".to_owned(),
                    args: Some(vec![lm.expr, lk.expr, lv.expr]),
                    span,
                },
                kind: lm.kind,
                state: None,
                elem_states: Vec::new(),
            })
        }
        _ => {
            let mut nargs = Vec::with_capacity(args.len());
            for a in args {
                nargs.push(lower_expr(a, None, env, ctx)?.expr);
            }
            Ok(LoweredExpr::plain(
                Expr::QualCall {
                    explicit_type_args: Vec::new(),
                    ns: ns.to_owned(),
                    op: op.to_owned(),
                    args: Some(nargs),
                    span,
                },
                TypeExpr::Unit,
            ))
        }
    }
}

/// The residual effect row of a sub-machine call (the callee's row minus the handled effects,
/// plus the rows of the handler machines) must be contained in the parent machine's row.
fn check_effect_row(
    callee: &CoreMachine,
    handlers: Option<&[(String, String, LoweredExpr)]>,
    span: Span,
    ctx: &SubmachineContext<'_>,
) -> Result<(), LangError> {
    let handled: BTreeSet<&str> = handlers
        .unwrap_or_default()
        .iter()
        .map(|(eff, _, _)| eff.as_str())
        .collect();
    let residual = callee
        .hooks
        .iter()
        .filter(|h| !handled.contains(h.as_str()))
        .map(|h| (h.as_str(), callee.name.as_str()))
        .chain(
            handlers
                .unwrap_or_default()
                .iter()
                .filter_map(|(_, hm, _)| ctx.machines.get(hm))
                .flat_map(|h| h.hooks.iter().map(|e| (e.as_str(), h.name.as_str()))),
        );
    match residual
        .into_iter()
        .find(|(eff, _)| !ctx.parent_hooks.contains(*eff))
    {
        None => Ok(()),
        Some((eff, owner)) => Err(LangError::refusal(
            "undeclared-hook",
            span,
            format!(
                "call into sub-machine `{owner}` may perform effect `{eff}`, which is neither handled here nor declared as `[{eff}]` on the enclosing machine"
            ),
        )),
    }
}

/// `Pool<M>` members are non-terminal by construction: refuse a spawned value whose possible
/// states (⊤ when untracked) meet a `terminal` state of `M`.
fn check_spawn_not_terminal(
    mname: &str,
    spawned: &LoweredExpr,
    span: Span,
    ctx: &SubmachineContext<'_>,
) -> Result<(), LangError> {
    let Some(m) = ctx.machines.get(mname) else {
        return Ok(());
    };
    let terminal: BTreeSet<String> = m
        .states
        .iter()
        .filter(|v| v.is_terminal)
        .map(|v| v.name.clone())
        .collect();
    if terminal.is_empty() {
        return Ok(());
    }
    let possible = match (&spawned.kind, &spawned.state) {
        (TapeKind::SubMachine(sm), Some(sts)) if sm == mname => sts.clone(),
        _ => all_machine_states(m),
    };
    let hit: Vec<&String> = possible.intersection(&terminal).collect();
    if hit.is_empty() {
        return Ok(());
    }
    Err(LangError::refusal(
        "pool-spawn-terminal",
        span,
        format!(
            "`Pool::spawn` into `Pool<{mname}>` may insert a member in terminal state {hit:?}; `Pool` members must be non-terminal"
        ),
    ))
}

fn lower_match(
    scrutinee: &Expr,
    arms: &[(Pat, Expr)],
    expected: Option<&TapeKind>,
    span: Span,
    env: &RuleEnv,
    ctx: &mut SubmachineContext<'_>,
) -> Result<LoweredExpr, LangError> {
    let ls = lower_expr(scrutinee, None, env, ctx)?.tracked(scrutinee, ctx);

    // Case 1: Matching directly on a sub-machine variable (`match (p) { Player::Alive => ..., ... }`)
    if let TapeKind::SubMachine(mname) = &ls.kind {
        let scr_var = match scrutinee {
            Expr::Var(v, _) => Some(v.clone()),
            _ => None,
        };
        // An arm that binds the instance itself matches the instance instead of its state.
        let on_instance = arms.iter().any(|(pat, _)| binds_scrutinee(pat));
        let new_scr = if on_instance {
            ls.expr
        } else {
            Expr::Field {
                base: Box::new(ls.expr),
                field: "__state".to_owned(),
                span,
            }
        };
        let mut new_arms = Vec::with_capacity(arms.len());
        let mut acc: Option<BranchAbstraction> = None;
        for (pat, body) in arms {
            let mut arm_env = env.clone();
            let new_pat = if on_instance {
                instance_pat(pat, mname, ctx.machines)
            } else {
                rewrite_submachine_state_pat(pat, mname, ctx.machines)
                    .unwrap_or_else(|| pat.clone())
            };
            if let Some(sv) = &scr_var
                && let Some(narrowed) = narrowed_state(pat, &ls.kind)
            {
                arm_env.states.insert(sv.clone(), narrowed);
            }
            bind_pat_env(pat, &ls.kind, ls.state.clone(), &[], &mut arm_env, ctx);
            let lb = lower_expr(body, expected, &arm_env, ctx)?;
            acc = Some(match acc {
                None => (lb.kind, lb.state, lb.elem_states),
                Some((ak, as_, ae)) => {
                    join_branch_abstractions(ak, as_, ae, lb.kind, lb.state, lb.elem_states)
                }
            });
            new_arms.push((new_pat, lb.expr));
        }
        let (merged_kind, merged_state, merged_elems) =
            acc.unwrap_or_else(|| (TapeKind::Plain(TypeExpr::Unit), None, Vec::new()));
        return Ok(LoweredExpr {
            expr: Expr::Match {
                scrutinee: Box::new(new_scr),
                arms: new_arms,
                span,
            },
            kind: merged_kind,
            state: merged_state,
            elem_states: merged_elems,
        });
    }

    // Case 2: Standard `match` (including `Option<SubMachine>` / `Option<(SubMachine, R)>` narrowing!)
    let mut new_arms = Vec::with_capacity(arms.len());
    let mut acc: Option<BranchAbstraction> = None;
    for (pat, body) in arms {
        let mut arm_env = env.clone();
        bind_pat_env(
            pat,
            &ls.kind,
            ls.state.clone(),
            &ls.elem_states,
            &mut arm_env,
            ctx,
        );
        let lb = lower_expr(body, expected, &arm_env, ctx)?;
        acc = Some(match acc {
            None => (lb.kind, lb.state, lb.elem_states),
            Some((ak, as_, ae)) => {
                join_branch_abstractions(ak, as_, ae, lb.kind, lb.state, lb.elem_states)
            }
        });
        new_arms.push((lowered_pat(pat, ctx), lb.expr));
    }
    let (merged_kind, merged_state, merged_elems) =
        acc.unwrap_or_else(|| (TapeKind::Plain(TypeExpr::Unit), None, Vec::new()));
    Ok(LoweredExpr {
        expr: Expr::Match {
            scrutinee: Box::new(ls.expr),
            arms: new_arms,
            span,
        },
        kind: merged_kind,
        state: merged_state,
        elem_states: merged_elems,
    })
}

type BranchAbstraction = (TapeKind, Option<BTreeSet<String>>, Vec<Option<BTreeSet<String>>>);

/// Join abstract typestate summaries across two control-flow branches.
///
/// `Plain` means "provably holds no sub-machine instance" (e.g. `Option::None` alongside
/// `Option::Some(sub)`), so the other branch determines the kind and element states. It is never
/// the kind of a value whose type is a sub-machine; beside a bare sub-machine it is therefore
/// joined like `Unknown`.
/// `Unknown` is ⊤: joined with a sub-machine abstraction it keeps that kind but forgets every
/// state set. When both branches carry sub-machine abstractions, `Some(s1) ⊔ Some(s2) =
/// Some(s1 ∪ s2)` and `None` (⊤) absorbs any set.
fn join_branch_abstractions(
    k1: TapeKind,
    s1: Option<BTreeSet<String>>,
    e1: Vec<Option<BTreeSet<String>>>,
    k2: TapeKind,
    s2: Option<BTreeSet<String>>,
    e2: Vec<Option<BTreeSet<String>>>,
) -> BranchAbstraction {
    let bare = |k: &TapeKind| matches!(k, TapeKind::SubMachine(_));
    if matches!(k2, TapeKind::Plain(_)) && !bare(&k1) {
        return (k1, s1, e1);
    }
    if matches!(k1, TapeKind::Plain(_)) && !bare(&k2) {
        return (k2, s2, e2);
    }
    if matches!(k1, TapeKind::Unknown | TapeKind::Plain(_)) {
        let widened = vec![None; e2.len()];
        return (k2, None, widened);
    }
    if matches!(k2, TapeKind::Unknown | TapeKind::Plain(_)) {
        let widened = vec![None; e1.len()];
        return (k1, None, widened);
    }
    let state = match (s1, s2) {
        (Some(mut a), Some(b)) => {
            a.extend(b);
            Some(a)
        }
        (None, _) | (_, None) => None,
    };
    let elem_states = if e1.is_empty() || e2.is_empty() {
        Vec::new()
    } else {
        e1.into_iter()
            .zip(e2)
            .map(|(a, b)| match (a, b) {
                (Some(mut sa), Some(sb)) => {
                    sa.extend(sb);
                    Some(sa)
                }
                (None, _) | (_, None) => None,
            })
            .collect()
    };
    (join_kinds(k1, k2), state, elem_states)
}

fn join_kinds(k1: TapeKind, k2: TapeKind) -> TapeKind {
    let zip = |a: Vec<TapeKind>, b: Vec<TapeKind>| {
        a.into_iter().zip(b).map(|(x, y)| join_kinds(x, y)).collect()
    };
    match (k1, k2) {
        (TapeKind::Tuple(a), TapeKind::Tuple(b)) if a.len() == b.len() => TapeKind::Tuple(zip(a, b)),
        (TapeKind::OptTuple(a), TapeKind::OptTuple(b)) if a.len() == b.len() => {
            TapeKind::OptTuple(zip(a, b))
        }
        (a, b) => {
            if matches!(b, TapeKind::Plain(_))
                || !matches!(a, TapeKind::Plain(_) | TapeKind::Unknown)
            {
                a
            } else {
                b
            }
        }
    }
}

fn rewrite_submachine_state_pat(
    pat: &Pat,
    mname: &str,
    machines: &BTreeMap<String, CoreMachine>,
) -> Option<Pat> {
    let state_enum = state_enum_name(mname, machines);
    match pat {
        Pat::Ctor {
            enum_name,
            variant,
            args,
            span,
        } if is_source_name(enum_name, mname, machines) => Some(Pat::Ctor {
            enum_name: state_enum,
            variant: variant.clone(),
            args: args.clone(),
            span: *span,
        }),
        Pat::CtorStruct {
            enum_name,
            variant,
            fields,
            span,
        } if is_source_name(enum_name, mname, machines) => Some(Pat::CtorStruct {
            enum_name: state_enum,
            variant: variant.clone(),
            fields: fields.clone(),
            span: *span,
        }),
        Pat::Or(a, b, span) => Some(Pat::Or(
            Box::new(rewrite_submachine_state_pat(a, mname, machines)?),
            Box::new(rewrite_submachine_state_pat(b, mname, machines)?),
            *span,
        )),
        Pat::At(v, inner, span) => Some(Pat::At(
            v.clone(),
            Box::new(rewrite_submachine_state_pat(inner, mname, machines)?),
            *span,
        )),
        _ => None,
    }
}

fn pat_variant_name(pat: &Pat) -> Option<String> {
    match pat {
        Pat::Ctor { variant, .. } | Pat::CtorStruct { variant, .. } => Some(variant.clone()),
        Pat::At(_, inner, _) => pat_variant_name(inner),
        _ => None,
    }
}

/// The only state in which a sub-machine of `kind` matches `pat`.
fn narrowed_state(pat: &Pat, kind: &TapeKind) -> Option<BTreeSet<String>> {
    let TapeKind::SubMachine(_) = kind else {
        return None;
    };
    pat_variant_name(pat).map(|v| BTreeSet::from([v]))
}

/// `true` when `pat` binds the whole value it matches.
fn binds_scrutinee(pat: &Pat) -> bool {
    match pat {
        Pat::Var(..) | Pat::At(..) => true,
        Pat::Or(a, b, _) => binds_scrutinee(a) || binds_scrutinee(b),
        _ => false,
    }
}

/// `pat` of a value that this pass does not track by kind.
fn lowered_pat(pat: &Pat, ctx: &SubmachineContext<'_>) -> Pat {
    let mut out = pat.clone();
    lower_pat(&mut out, ctx.types, &ctx.own_args, ctx.machines);
    out
}

/// `pat` over the instance struct of `mname`: each state pattern matches the `__state` field.
pub(super) fn instance_pat(pat: &Pat, mname: &str, machines: &BTreeMap<String, CoreMachine>) -> Pat {
    match pat {
        Pat::At(v, inner, span) => Pat::At(
            v.clone(),
            Box::new(instance_pat(inner, mname, machines)),
            *span,
        ),
        Pat::Or(a, b, span) => Pat::Or(
            Box::new(instance_pat(a, mname, machines)),
            Box::new(instance_pat(b, mname, machines)),
            *span,
        ),
        _ => match rewrite_submachine_state_pat(pat, mname, machines) {
            Some(state) => Pat::Struct {
                name: Some(machine_repr_name(mname)),
                fields: vec![FieldPat::Named("__state".to_owned(), state), FieldPat::Rest],
                span: pat.span(),
            },
            None => pat.clone(),
        },
    }
}

fn lower_type_for_submachines(ty: &TypeExpr, ctx: &SubmachineContext<'_>) -> TypeExpr {
    match ty {
        TypeExpr::Named(m, args) if args.is_empty() && ctx.machines.contains_key(m) => {
            TypeExpr::Named(machine_repr_name(m), Vec::new())
        }
        TypeExpr::Pool(inner) => {
            if let TypeExpr::Named(m, args) = inner.as_ref()
                && args.is_empty()
                && ctx.machines.contains_key(m)
            {
                return TypeExpr::Named(pool_repr_name(m), Vec::new());
            }
            ty.clone()
        }
        TypeExpr::Map(k, v) => TypeExpr::Map(
            Box::new(lower_type_for_submachines(k, ctx)),
            Box::new(lower_type_for_submachines(v, ctx)),
        ),
        TypeExpr::List(x) => TypeExpr::List(Box::new(lower_type_for_submachines(x, ctx))),
        TypeExpr::Option(x) => TypeExpr::Option(Box::new(lower_type_for_submachines(x, ctx))),
        TypeExpr::Result(a, b) => TypeExpr::Result(
            Box::new(lower_type_for_submachines(a, ctx)),
            Box::new(lower_type_for_submachines(b, ctx)),
        ),
        TypeExpr::Tuple(a, b, more) => TypeExpr::Tuple(
            Box::new(lower_type_for_submachines(a, ctx)),
            Box::new(lower_type_for_submachines(b, ctx)),
            *more,
        ),
        _ => ty.clone(),
    }
}

#[cfg(test)]
mod tests {
    use crate::lang::core_ir::{CoreFieldPat, CorePat};

    fn pat_contains_unlowered_enum(pat: &CorePat, name: &str) -> bool {
        match pat {
            CorePat::Ctor {
                enum_name, args, ..
            } => enum_name == name || args.iter().any(|p| pat_contains_unlowered_enum(p, name)),
            CorePat::CtorStruct {
                enum_name, fields, ..
            } => {
                enum_name == name
                    || fields.iter().any(|f| {
                        matches!(f, CoreFieldPat::Named(_, p) if pat_contains_unlowered_enum(p, name))
                    })
            }
            CorePat::Struct { fields, .. } => fields.iter().any(|f| {
                matches!(f, CoreFieldPat::Named(_, p) if pat_contains_unlowered_enum(p, name))
            }),
            CorePat::At(_, p)
            | CorePat::Some(p)
            | CorePat::Ok(p)
            | CorePat::Err(p)
            | CorePat::ListSingle(p) => pat_contains_unlowered_enum(p, name),
            CorePat::Or(a, b) | CorePat::Tuple(a, b) | CorePat::ListCons { head: a, tail: b } => {
                pat_contains_unlowered_enum(a, name) || pat_contains_unlowered_enum(b, name)
            }
            _ => false,
        }
    }

    #[test]
    fn nested_submachine_patterns_in_diff_pat_are_lowered() {
        let src = r"
machine Inner {
    tapes { x: Int }
    states { Idle, Active(Int) }
    rule go() : Idle -> Active(1) { x: v => v + 1 }
}

machine Mid {
    tapes { n: Int }
    states {
        Empty,
        Holding(Inner),
        Wrapped { child: Inner, tag: Int },
        Opt(Option<Inner>),
        Pair((Inner, Int))
    }
    rule hold(i: Inner) : Empty -> Holding(i) { n: v => v }
    rule wrap(i: Inner) : Empty -> Wrapped { child: i, tag: 7 } { n: v => v }
    rule opt(i: Inner) : Empty -> Opt(Option::Some(i)) { n: v => v }
    rule pair(i: Inner) : Empty -> Pair((i, 3)) { n: v => v }
}

machine Outer {
    tapes { m: Mid, out: Int }
    states { S0, S1 }
    rule r_tuple() : S0 -> S1 {
        m: Mid::Holding(Inner::Active(v)) => m,
        out: _ => v,
    }
    rule r_struct() : S0 -> S1 {
        m: Mid::Wrapped { child: Inner::Idle, tag } => m,
        out: _ => tag,
    }
    rule r_opt() : S0 -> S1 {
        m: Mid::Opt(Option::Some(Inner::Active(v))) => m,
        out: _ => v,
    }
    rule r_pair() : S0 -> S1 {
        m: Mid::Pair((Inner::Idle, k)) => m,
        out: _ => k,
    }
}
";
        let core = crate::lang::elaborate_spec(src).expect("nested submachine diff patterns seal");
        let outer = core
            .machines
            .iter()
            .find(|m| m.name == "Outer")
            .expect("Outer machine");
        for rule in &outer.rules {
            for diff in &rule.diffs {
                assert!(
                    !pat_contains_unlowered_enum(&diff.pat, "Inner"),
                    "rule {} still contains unlowered Inner pattern: {:?}",
                    rule.name,
                    diff.pat
                );
            }
        }
    }
}
