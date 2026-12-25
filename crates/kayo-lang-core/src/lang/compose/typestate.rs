#![forbid(unsafe_code)]
//! Lowering of the rules of hierarchical `machine`s: pure sub-machine calls, one-shot `effect`
//! `handle`, and `Pool<M>` / `Map<K, M>` combinators.
//!
//! The checker types every rule with the states in which it finds its tapes, so the lowering only
//! reads the type of each source expression.

use super::instances::{initialized, is_source_name, lower_pat, matches_machine};
use super::synth::{
    ensure_effect_handled_rule_synthesized, ensure_machine_synthesized, ensure_pool_synthesized,
    lower_tape_type,
};
use super::{SubmachineContext, state_enum_name};
use crate::lang::ast::{
    ElseArm, ElseItem, Expr, FieldPat, Pat, RuleDecl, StateExpr, StatePat, TypeExpr, WhereClause,
    for_each_expr_child_mut,
};
use crate::lang::check::state_pat_name;
use crate::lang::core_ir::CoreTape;
use crate::lang::span::{LangError, Span};
use crate::lang::stage::StageMachine as CoreMachine;
use crate::lang::typed_ir::{
    StateSet, Ty, TypeTable, machine_of_pool_repr, machine_repr_name, pool_repr_name,
};
use std::collections::{BTreeMap, BTreeSet};

impl SubmachineContext<'_> {
    /// Name of the sub-machine that the source expression `e` evaluates to a value of, if it does.
    fn machine(&self, e: &Expr) -> Option<String> {
        self.own_args.machine(e, self.types, self.machines)
    }

    /// Name of the member machine of the pool that the source expression `e` evaluates to.
    fn pool(&self, e: &Expr) -> Option<String> {
        let Ty::Pool(member) = self.types.expr(e)? else { return None };
        self.own_args.machine_of(member, self.machines)
    }

    fn lower_pat(&self, pat: &mut Pat) {
        lower_pat(pat, self.types, &self.own_args, self.machines);
    }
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

/// Lowers a sealed [`CoreMachine`] that may hold sub-machines, `Map<K, M>`, `Pool<M>`, pure
/// sub-machine calls, or `handle ... with Eff => h` expressions. Returns `false` when it has none.
pub(crate) fn elaborate_hierarchical_machine(
    machine: &mut CoreMachine,
    span: Span,
    ctx: &mut SubmachineContext<'_>,
) -> Result<bool, LangError> {
    let mut has_hierarchy = false;
    let mut tapes: Vec<CoreTape> = Vec::with_capacity(machine.tapes.len());
    for t in &machine.tapes {
        let lowered = lower_tape_type(&t.ty, span, ctx)?;
        has_hierarchy |= lowered.is_some();
        tapes.push(CoreTape {
            name: t.name.clone(),
            readonly: t.readonly,
            ty: lowered.unwrap_or_else(|| t.ty.clone()),
        });
    }
    if !has_hierarchy && !machine.rules.iter().any(|r| rule_uses_submachine_constructs(r, ctx.types))
    {
        return Ok(false);
    }
    for rule in &mut machine.rules {
        lower_rule(rule, &tapes, ctx)?;
    }
    machine.tapes = tapes;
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

fn lower_rule(
    rule: &mut RuleDecl,
    tapes: &[CoreTape],
    ctx: &mut SubmachineContext<'_>,
) -> Result<(), LangError> {
    match rule.state_trans.as_mut().map(|st| &mut st.from) {
        Some(StatePat::Tuple(_, ps)) => ps.iter_mut().for_each(|p| ctx.lower_pat(p)),
        Some(StatePat::Struct(_, fs)) => {
            for f in fs {
                if let FieldPat::Named(_, p) = f {
                    ctx.lower_pat(p);
                }
            }
        }
        Some(StatePat::Unit(_)) | None => {}
    }
    for d in &mut rule.diffs {
        ctx.lower_pat(&mut d.pat);
    }
    for clause in &mut rule.where_clauses {
        match clause {
            WhereClause::Requires(e, _) | WhereClause::Emit(e, _) => lower_expr(e, ctx)?,
            WhereClause::Let(pat, e, _) => {
                lower_expr(e, ctx)?;
                ctx.lower_pat(pat);
            }
            WhereClause::RequiresElse(e, arm, _) => {
                lower_expr(e, ctx)?;
                lower_else_arm(arm, tapes, ctx)?;
            }
            WhereClause::LetElse(pat, e, arm, _) => {
                lower_expr(e, ctx)?;
                lower_else_arm(arm, tapes, ctx)?;
                ctx.lower_pat(pat);
            }
        }
    }
    for d in &mut rule.diffs {
        if let Some(after) = &mut d.after {
            lower_tape_value(after, &d.tape, tapes, ctx)?;
        }
    }
    if let Some(ret) = &mut rule.ret_expr {
        lower_expr(ret, ctx)?;
    }
    if let Some(st) = &mut rule.state_trans {
        lower_state_expr(&mut st.to, ctx)?;
    }
    Ok(())
}

fn lower_else_arm(
    arm: &mut ElseArm,
    tapes: &[CoreTape],
    ctx: &mut SubmachineContext<'_>,
) -> Result<(), LangError> {
    for item in &mut arm.items {
        match item {
            ElseItem::Let(pat, e, _) => {
                lower_expr(e, ctx)?;
                ctx.lower_pat(pat);
            }
            ElseItem::Emit(e, _) => lower_expr(e, ctx)?,
            ElseItem::Update(tape, e, _) => lower_tape_value(e, tape, tapes, ctx)?,
            ElseItem::Goto(st, _) => lower_state_expr(st, ctx)?,
        }
    }
    Ok(())
}

/// Lowers `e`, the new value of `tape`. A pool drops its terminal members when it is written.
fn lower_tape_value(
    e: &mut Expr,
    tape: &str,
    tapes: &[CoreTape],
    ctx: &mut SubmachineContext<'_>,
) -> Result<(), LangError> {
    let span = e.span();
    lower_expr(e, ctx)?;
    let ty = tapes.iter().find(|t| t.name == tape).map(|t| &t.ty);
    if let Some(TypeExpr::Named(repr, _)) = ty
        && let Some(member) = machine_of_pool_repr(repr).and_then(|m| ctx.machines.get(m))
        && member.states.iter().any(|s| s.is_terminal)
    {
        *e = call(format!("{repr}__prune"), vec![take(e)], span);
    }
    Ok(())
}

fn lower_state_expr(se: &mut StateExpr, ctx: &mut SubmachineContext<'_>) -> Result<(), LangError> {
    match se {
        StateExpr::Unit(_) => Ok(()),
        StateExpr::Tuple(_, es) => es.iter_mut().try_for_each(|e| lower_expr(e, ctx)),
        StateExpr::Struct(_, fs) => fs.iter_mut().try_for_each(|(_, e)| lower_expr(e, ctx)),
        StateExpr::If { cond, then_st, else_st } => {
            lower_expr(cond, ctx)?;
            lower_state_expr(then_st, ctx)?;
            lower_state_expr(else_st, ctx)
        }
        StateExpr::Match { scrutinee, arms } => {
            lower_expr(scrutinee, ctx)?;
            for (pat, st) in arms {
                ctx.lower_pat(pat);
                lower_state_expr(st, ctx)?;
            }
            Ok(())
        }
    }
}

fn take(e: &mut Expr) -> Expr {
    std::mem::replace(e, Expr::Unit(Span::default()))
}

fn call(callee: String, args: Vec<Expr>, span: Span) -> Expr {
    Expr::Call { explicit_type_args: Vec::new(), callee, args, span }
}

fn qual_call(ns: &str, op: &str, args: Vec<Expr>, span: Span) -> Expr {
    Expr::QualCall {
        explicit_type_args: Vec::new(),
        ns: ns.to_owned(),
        op: op.to_owned(),
        args: Some(args),
        span,
    }
}

/// The field `field` of the representation of the value of `base`.
fn repr_field(base: Expr, field: &str, span: Span) -> Expr {
    Expr::Field { base: Box::new(base), field: field.to_owned(), span }
}

/// Lowers the source expression `e` in place. The type table knows source nodes only, so each arm
/// reads the types that it needs before it lowers the parts of `e`.
fn lower_expr(e: &mut Expr, ctx: &mut SubmachineContext<'_>) -> Result<(), LangError> {
    match e {
        Expr::Unconstrained(..) | Expr::MachineRun { .. } | Expr::TemporalMatch { .. } => {}
        // `sub is SubMachine::StatePat` -> `sub.__state is SubMachine__State::StatePat`
        Expr::IsPat { expr: inner, pat, span } => {
            let state = ctx.machine(inner).and_then(|m| lowered_state_pat(pat, &m, ctx));
            lower_expr(inner, ctx)?;
            if let Some(state) = state {
                **inner = repr_field(take(inner), "__state", *span);
                *pat = state;
            } else {
                ctx.lower_pat(pat);
            }
        }
        Expr::MachineInit { .. } => lower_init(e, ctx)?,
        Expr::MethodCall { base, method, args, span } if ctx.machine(base).is_some() => {
            let m = ctx.machine(base).unwrap_or_default();
            lower_expr(base, ctx)?;
            *e = lower_submachine_call(take(base), &m, method, args, None, *span, ctx)?;
        }
        Expr::HandleEffect { .. } => lower_handled_call(e, ctx)?,
        Expr::QualCall { ns, op, args: Some(args), .. }
            if ns == "Pool" || (ns == "Map" && op == "map_step" && args.len() == 2) =>
        {
            lower_collection_call(e, ctx)?;
        }
        Expr::Match { .. } => lower_match(e, ctx)?,
        Expr::Let { pat, ty, value, body, .. } => {
            lower_expr(value, ctx)?;
            ctx.lower_pat(pat);
            if let Some(ty) = ty {
                **ty = lower_type_for_submachines(ty, ctx);
            }
            lower_expr(body, ctx)?;
        }
        _ => {
            let mut lowered = Ok(());
            for_each_expr_child_mut(e, &mut |child| {
                if lowered.is_ok() {
                    lowered = lower_expr(child, ctx);
                }
            });
            lowered?;
        }
    }
    Ok(())
}

/// Lowers the initializer `e` to a literal of the instance struct in its first state.
fn lower_init(e: &mut Expr, ctx: &mut SubmachineContext<'_>) -> Result<(), LangError> {
    let Expr::MachineInit { machine, .. } = &*e else { return Ok(()) };
    let machine = initialized(e, machine, ctx.types, &ctx.own_args, ctx.machines);
    let Expr::MachineInit { fields, span, .. } = e else { return Ok(()) };
    let span = *span;
    let Some(m) = ctx.machines.get(&machine) else { return Ok(()) };
    let first = m.states.first().map(|s| s.name.clone());
    ensure_machine_synthesized(&machine, ctx);
    let mut inst = Vec::with_capacity(fields.len() + 1);
    if let Some(op) = first {
        let state = Expr::QualCall {
            explicit_type_args: Vec::new(),
            ns: state_enum_name(&machine, ctx.machines),
            op,
            args: None,
            span,
        };
        inst.push(("__state".to_owned(), state));
    }
    for (name, mut value) in std::mem::take(fields) {
        lower_expr(&mut value, ctx)?;
        inst.push((name, value));
    }
    *e = Expr::StructLit {
        explicit_type_args: Vec::new(),
        name: machine_repr_name(&machine),
        base: None,
        fields: inst,
        span,
    };
    Ok(())
}

/// Lowers `handle c.step_instr(args) with BusMem => b`.
fn lower_handled_call(e: &mut Expr, ctx: &mut SubmachineContext<'_>) -> Result<(), LangError> {
    let Expr::HandleEffect { expr: inner, handlers, span } = e else { return Ok(()) };
    let span = *span;
    let mismatch = |span, why: String| LangError::refusal("effect-handler-mismatch", span, why);
    let Expr::MethodCall { base, method, args, .. } = &mut **inner else {
        let why = "`handle <expr> with ...` expects a sub-machine rule call like `c.step_instr()`";
        return Err(mismatch(span, why.to_owned()));
    };
    let receiver = ctx.machine(base);
    lower_expr(base, ctx)?;
    let Some(m) = receiver else {
        let why = "`handle <expr> with ...` receiver must be a sub-machine value";
        return Err(mismatch(span, why.to_owned()));
    };
    let mut lowered = Vec::with_capacity(handlers.len());
    for (effect, mut handler) in std::mem::take(handlers) {
        let (machine, at) = (ctx.machine(&handler), handler.span());
        lower_expr(&mut handler, ctx)?;
        let Some(machine) = machine else {
            let why = format!("handler for effect `{effect}` must be a sub-machine value");
            return Err(mismatch(at, why));
        };
        lowered.push(((effect, machine), handler));
    }
    let (pairs, values) = lowered.into_iter().unzip();
    let base = take(base);
    *e = lower_submachine_call(base, &m, method, args, Some((pairs, values)), span, ctx)?;
    Ok(())
}

/// The `(effect, handler machine)` pairs of a `handle`, and its lowered handlers.
type Handlers = (Vec<(String, String)>, Vec<Expr>);

/// The call of the rule `method`, or of `run`, on the lowered value `base` of the sub-machine
/// `mname`, with the source arguments `args`.
fn lower_submachine_call(
    base: Expr,
    mname: &str,
    method: &str,
    args: &mut Vec<Expr>,
    handlers: Option<Handlers>,
    span: Span,
    ctx: &mut SubmachineContext<'_>,
) -> Result<Expr, LangError> {
    let unknown = |why| LangError::refusal("unknown-submachine-rule", span, why);
    let Some(m) = ctx.machines.get(mname) else {
        return Err(unknown(format!("unknown sub-machine `{mname}`")));
    };
    ensure_machine_synthesized(mname, ctx);
    let pairs = handlers.as_ref().map_or(&[][..], |(pairs, _)| pairs);
    check_effect_row(m, pairs, span, ctx)?;
    // `.run()` is autonomous quiescence only when the machine declares no rule named `run`.
    let is_rule = m.rules.iter().any(|r| r.name == method);
    if !is_rule && (method != "run" || !args.is_empty() || handlers.is_some()) {
        return Err(unknown(format!("sub-machine `{mname}` has no rule `{method}`")));
    }
    let mut lowered = Vec::with_capacity(args.len() + 1);
    lowered.push(base);
    let callee = if let Some((pairs, values)) = handlers {
        lowered.extend(values);
        ensure_effect_handled_rule_synthesized(mname, method, &pairs, span, ctx)?
    } else if is_rule {
        format!("{mname}__call_{method}")
    } else {
        super::synth::quiesce_fn_name(mname)
    };
    for mut a in std::mem::take(args) {
        lower_expr(&mut a, ctx)?;
        lowered.push(a);
    }
    Ok(call(callee, lowered, span))
}

/// Lowers `Pool::*` and `Map::map_step`.
fn lower_collection_call(e: &mut Expr, ctx: &mut SubmachineContext<'_>) -> Result<(), LangError> {
    let own = ctx.pool(e);
    let Expr::QualCall { ns, op, args: Some(args), span, .. } = e else { return Ok(()) };
    let span = *span;
    *e = match (op.as_str(), args.as_mut_slice()) {
        ("empty", []) => {
            let Some(m) = own else { return Ok(()) };
            ensure_pool_synthesized(&m, ctx);
            call(format!("{}__empty", pool_repr_name(&m)), Vec::new(), span)
        }
        ("spawn", [pool, member]) => {
            let m = ctx.pool(pool);
            if let Some(m) = &m {
                check_spawn_not_terminal(m, member, ctx)?;
            }
            lower_expr(pool, ctx)?;
            lower_expr(member, ctx)?;
            let Some(m) = m else { return Ok(()) };
            ensure_pool_synthesized(&m, ctx);
            call(format!("{}__spawn", pool_repr_name(&m)), vec![take(pool), take(member)], span)
        }
        ("len" | "entries", [pool]) => {
            let is_pool = ctx.pool(pool).is_some();
            lower_expr(pool, ctx)?;
            if !is_pool {
                return Ok(());
            }
            let items = repr_field(take(pool), "items", span);
            let entries = qual_call("Map", "entries", vec![items], span);
            if op == "len" { qual_call("List", "len", vec![entries], span) } else { entries }
        }
        ("map_step", [collection, step]) => {
            let is_pool = ns == "Pool";
            let m = if is_pool { ctx.pool(collection) } else { map_member(collection, ctx) };
            lower_expr(collection, ctx)?;
            let Some(m) = m else {
                return Err(LangError::refusal(
                    "unknown-submachine-rule",
                    span,
                    format!("`{ns}::map_step` requires a `Pool<M>` or `Map<K, M>` collection"),
                ));
            };
            lower_map_step(&m, is_pool, take(collection), step, span, ctx)?
        }
        _ => return args.iter_mut().try_for_each(|a| lower_expr(a, ctx)),
    };
    Ok(())
}

/// Name of the machine whose values the `Map` that `e` evaluates to holds.
fn map_member(e: &Expr, ctx: &SubmachineContext<'_>) -> Option<String> {
    let Ty::Map(_, member) = ctx.types.expr(e)? else { return None };
    ctx.own_args.machine_of(member, ctx.machines)
}

/// The fold that steps every member of the lowered `collection` of the sub-machine `mname` with the
/// lambda `step`.
#[expect(clippy::large_stack_frames, reason = "builds one nested fold")]
fn lower_map_step(
    mname: &str,
    is_pool: bool,
    collection: Expr,
    step: &mut Expr,
    span: Span,
    ctx: &mut SubmachineContext<'_>,
) -> Result<Expr, LangError> {
    let Expr::Lambda { params, body, .. } = step else {
        return Err(LangError::refusal(
            "unknown-submachine-rule",
            span,
            "`map_step` expects a 2-parameter lambda `|k, elem| ...`",
        ));
    };
    let name = |p: Option<&Pat>, prefix, ctx: &mut SubmachineContext<'_>| match p {
        Some(Pat::Var(v, _)) => v.clone(),
        _ => ctx.fresh(prefix),
    };
    let k_var = name(params.first(), "mk", ctx);
    let el_var = name(params.get(1), "mel", ctx);
    let returns_pair = matches!(ctx.types.expr(body), Some(Ty::Tuple(ts)) if ts.len() == 2);
    lower_expr(body, ctx)?;
    let body = take(body);

    let pool_var = ctx.fresh("ms_pool");
    let acc_var = ctx.fresh("ms_acc");
    let acc_m = ctx.fresh("ms_m");
    let acc_out = ctx.fresh("ms_out");
    let pair_var = ctx.fresh("ms_kv");
    let next_el = ctx.fresh("ms_nel");
    let el_out = ctx.fresh("ms_elout");

    let var = |v: &String| Expr::Var(v.clone(), span);
    let pair = |a: Expr, b: Expr| Expr::Tuple(Box::new(a), Box::new(b), false, span);
    let bind = |v: &String| Pat::Var(v.clone(), span);
    let bind2 = |a: &String, b: &String| {
        Pat::Tuple(Box::new(bind(a)), Box::new(bind(b)), false, span)
    };
    let bound = |pat: Pat, value: Expr, body: Expr| Expr::Let {
        pat,
        ty: None,
        value: Box::new(value),
        body: Box::new(body),
        span,
    };

    let insert = qual_call("Map", "insert", vec![var(&acc_m), var(&k_var), var(&next_el)], span);
    let next_map = if is_pool {
        let terminal = call(format!("{mname}__is_terminal"), vec![var(&next_el)], span);
        Expr::If {
            cond: Box::new(Expr::Unary {
                op: crate::lang::ast::UnOp::Not,
                expr: Box::new(terminal),
                span,
            }),
            then_br: Box::new(insert),
            else_br: Box::new(var(&acc_m)),
            span,
        }
    } else {
        insert
    };
    let (stepped, out) = if returns_pair {
        (bind2(&next_el, &el_out), var(&el_out))
    } else {
        (bind(&next_el), Expr::Unit(span))
    };
    let pushed = qual_call("List", "push", vec![var(&acc_out), pair(var(&k_var), out)], span);
    let fold_step = bound(
        bind2(&acc_m, &acc_out),
        var(&acc_var),
        bound(
            bind2(&k_var, &el_var),
            var(&pair_var),
            bound(stepped, body, pair(next_map, pushed)),
        ),
    );
    let items = if is_pool { repr_field(var(&pool_var), "items", span) } else { var(&pool_var) };
    let fold = Expr::ListFold {
        explicit_type_args: Vec::new(),
        list: Box::new(qual_call("Map", "entries", vec![items], span)),
        init: Box::new(pair(
            qual_call("Map", "empty", Vec::new(), span),
            Expr::List(Vec::new(), span),
        )),
        acc_var,
        acc_span: span,
        elem_var: pair_var,
        elem_span: span,
        body: Box::new(fold_step),
        span,
    };
    if !is_pool {
        return Ok(bound(bind(&pool_var), collection, fold));
    }
    let (res_m, res_l) = (ctx.fresh("ms_rm"), ctx.fresh("ms_rl"));
    let stepped = Expr::StructLit {
        explicit_type_args: Vec::new(),
        name: pool_repr_name(mname),
        base: Some(Box::new(var(&pool_var))),
        fields: vec![("items".to_owned(), var(&res_m))],
        span,
    };
    let rebuilt = bound(bind2(&res_m, &res_l), fold, pair(stepped, var(&res_l)));
    Ok(bound(bind(&pool_var), collection, rebuilt))
}

/// The residual effect row of a sub-machine call (the callee's row minus the handled effects,
/// plus the rows of the handler machines) must be contained in the parent machine's row.
fn check_effect_row(
    callee: &CoreMachine,
    handlers: &[(String, String)],
    span: Span,
    ctx: &SubmachineContext<'_>,
) -> Result<(), LangError> {
    let handled: BTreeSet<&str> = handlers.iter().map(|(eff, _)| eff.as_str()).collect();
    let residual = callee
        .hooks
        .iter()
        .filter(|h| !handled.contains(h.as_str()))
        .map(|h| (h.as_str(), callee.name.as_str()))
        .chain(
            handlers
                .iter()
                .filter_map(|(_, hm)| ctx.machines.get(hm))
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

/// `Pool<M>` members are non-terminal by construction: refuses the source value `spawned` of `mname`
/// whose type admits a `terminal` state.
fn check_spawn_not_terminal(
    mname: &str,
    spawned: &Expr,
    ctx: &SubmachineContext<'_>,
) -> Result<(), LangError> {
    let admitted = match ctx.types.expr(spawned) {
        Some(Ty::Machine(_, _, StateSet::Exact(states))) => Some(states),
        _ => None,
    };
    let states = ctx.machines.get(mname).map_or(&[][..], |m| &m.states);
    let hit: Vec<&str> = states
        .iter()
        .filter(|s| s.is_terminal && admitted.is_none_or(|a| a.contains(&s.name)))
        .map(|s| s.name.as_str())
        .collect();
    if hit.is_empty() {
        return Ok(());
    }
    Err(LangError::refusal(
        "pool-spawn-terminal",
        spawned.span(),
        format!(
            "`Pool::spawn` into `Pool<{mname}>` may insert a member in terminal state {hit:?}; `Pool` members must be non-terminal"
        ),
    ))
}

fn lower_match(e: &mut Expr, ctx: &mut SubmachineContext<'_>) -> Result<(), LangError> {
    let Expr::Match { scrutinee, arms, span } = e else { return Ok(()) };
    let machine = ctx.machine(scrutinee);
    lower_expr(scrutinee, ctx)?;
    // An arm that binds the instance itself matches the instance instead of its state.
    let on_state = machine.filter(|_| !arms.iter().any(|(pat, _)| binds_scrutinee(pat)));
    if on_state.is_some() {
        **scrutinee = repr_field(take(scrutinee), "__state", *span);
    }
    for (pat, body) in arms {
        match &on_state {
            Some(m) => {
                if let Some(state) = lowered_state_pat(pat, m, ctx) {
                    *pat = state;
                }
            }
            None => ctx.lower_pat(pat),
        }
        lower_expr(body, ctx)?;
    }
    Ok(())
}

/// The source pattern `pat` of a value of `mname` over its state enum, or `None` when `pat` does not
/// name states only.
fn lowered_state_pat(pat: &Pat, mname: &str, ctx: &SubmachineContext<'_>) -> Option<Pat> {
    let mut state = rewrite_submachine_state_pat(pat, mname, ctx.machines)?;
    lower_payloads(&mut state, ctx);
    Some(state)
}

/// Lowers the payload patterns of a pattern over a state enum.
fn lower_payloads(state: &mut Pat, ctx: &SubmachineContext<'_>) {
    match state {
        Pat::Ctor { args, .. } => args.iter_mut().for_each(|p| ctx.lower_pat(p)),
        Pat::CtorStruct { fields, .. } => {
            for f in fields {
                if let FieldPat::Named(_, p) = f {
                    ctx.lower_pat(p);
                }
            }
        }
        Pat::Or(a, b, _) => {
            lower_payloads(a, ctx);
            lower_payloads(b, ctx);
        }
        Pat::At(_, p, _) => lower_payloads(p, ctx),
        _ => {}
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

/// `true` when `pat` binds the whole value it matches.
fn binds_scrutinee(pat: &Pat) -> bool {
    match pat {
        Pat::Var(..) | Pat::At(..) => true,
        Pat::Or(a, b, _) => binds_scrutinee(a) || binds_scrutinee(b),
        _ => false,
    }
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