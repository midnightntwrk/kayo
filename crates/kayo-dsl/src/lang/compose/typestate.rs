#![forbid(unsafe_code)]
//! Static checking of `compose` bodies: encapsulation, finite-state typestate dataflow, and
//! sub-machine / pool linearity.

use super::linearity::{LinCtx, LinEnv, check_expr_lin, reconcile_branch_envs};
use super::{ComposeContext, TapeKind, rule_is_guarded};
use crate::lang::ast::{ComposeStmt, Expr, Linearity, Param, Pat, StateExpr, TypeExpr};
use crate::lang::check::state_pat_name;
use crate::lang::core_ir::CoreTape;
use crate::lang::span::{LangError, Span};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn state_expr_targets(se: &StateExpr, out: &mut BTreeSet<String>) {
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
    }
}

pub(super) fn initial_submachine_states(
    tape_kinds: &BTreeMap<String, TapeKind>,
    ctx: &ComposeContext<'_>,
) -> BTreeMap<String, BTreeSet<String>> {
    let mut state_env: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (name, kind) in tape_kinds {
        if let TapeKind::SubMachine(mname) = kind
            && let Some(m) = ctx.machines.get(mname)
            && !m.states.is_empty()
        {
            let mut s = BTreeSet::new();
            s.insert(m.states[0].name.clone());
            state_env.insert(name.clone(), s);
        }
    }
    state_env
}

fn bind_local(
    env: &mut LinEnv,
    pat: &Pat,
    ty: Option<&TypeExpr>,
    lin: Linearity,
    ctx: &ComposeContext<'_>,
) -> Result<(), LangError> {
    env.bind_pat_typed(pat, ty, lin, ctx.struct_linearity, ctx.decls)
}

pub(super) fn check_compose_body(
    stmts: &[ComposeStmt],
    params: &[Param],
    raw_tapes: &[CoreTape],
    tape_kinds: &BTreeMap<String, TapeKind>,
    entry_states: &BTreeMap<String, BTreeSet<String>>,
    has_emits: bool,
    ctx: &ComposeContext<'_>,
) -> Result<BTreeMap<String, BTreeSet<String>>, LangError> {
    let mut state_env = entry_states.clone();
    let mut lin_env = LinEnv::default();
    for tape in raw_tapes {
        if tape.readonly {
            lin_env.readonly.insert(tape.name.clone());
        }
        lin_env.bind_pat_typed(
            &Pat::Var(tape.name.clone(), Span::default()),
            Some(&tape.ty),
            Linearity::Copyable,
            ctx.struct_linearity,
            ctx.decls,
        )?;
    }
    for p in params {
        if tape_kinds.contains_key(&p.name) {
            return Err(LangError::refusal(
                "shadowed-tape",
                p.span,
                format!("parameter shadows tape `{}`", p.name),
            ));
        }
        lin_env.bind_pat_typed(
            &Pat::Var(p.name.clone(), p.span),
            Some(&p.ty),
            Linearity::Copyable,
            ctx.struct_linearity,
            ctx.decls,
        )?;
    }
    let mut var_kinds = tape_kinds.clone();
    check_stmts(
        stmts,
        &mut state_env,
        &mut lin_env,
        &mut var_kinds,
        has_emits,
        ctx,
    )?;
    for tape in raw_tapes {
        lin_env.consume_var(&tape.name, Span::default())?;
    }
    lin_env.ensure_all_consumed_since(&BTreeSet::new(), Span::default())?;
    Ok(state_env)
}

#[expect(clippy::too_many_lines, reason = "statement-level typestate and linearity checker")]
pub(super) fn check_stmts(
    stmts: &[ComposeStmt],
    state_env: &mut BTreeMap<String, BTreeSet<String>>,
    lin_env: &mut LinEnv,
    var_kinds: &mut BTreeMap<String, TapeKind>,
    has_emits: bool,
    ctx: &ComposeContext<'_>,
) -> Result<(), LangError> {
    for stmt in stmts {
        let lctx = LinCtx {
            struct_lin: ctx.struct_linearity,
            decls: ctx.decls,
            submachine_vars: var_kinds,
        };
        match stmt {
            ComposeStmt::Let {
                pat,
                value,
                ty,
                span,
            } => {
                lin_env.check_binding(pat, *span)?;
                check_compose_expr(value, state_env, var_kinds, ctx)?;
                let (vlin, vty) = check_expr_lin(value, lin_env, lctx)?;
                let vty = ty.clone().or(vty);
                bind_local(lin_env, pat, vty.as_ref(), vlin, ctx)?;
            }
            ComposeStmt::Assign {
                target,
                value,
                span,
            } => {
                check_assignment(target, value, *span, state_env, lin_env, lctx, ctx)?;
            }
            ComposeStmt::Discard { expr, span }
            | ComposeStmt::Emit { expr, span }
            | ComposeStmt::Expr { expr, span } => {
                if matches!(stmt, ComposeStmt::Emit { .. }) && !has_emits {
                    return Err(LangError::refusal(
                        "emit-without-event-tape",
                        *span,
                        "`emit` used inside `compose` without `emits <EventType>` header",
                    ));
                }
                check_compose_expr(expr, state_env, var_kinds, ctx)?;
                let (lin, result) = check_expr_lin(expr, lin_env, lctx)?;
                match stmt {
                    ComposeStmt::Discard { .. } if lin == Linearity::Linear => {
                        return Err(LangError::refusal(
                            "linear-cannot-discard",
                            *span,
                            "cannot `discard(...)` a `linear` value; it must be consumed exactly once",
                        ));
                    }
                    ComposeStmt::Expr { .. }
                        if lin != Linearity::Copyable && result != Some(TypeExpr::Unit) =>
                    {
                        return Err(LangError::refusal(
                            if lin == Linearity::Linear {
                                "linear-unconsumed"
                            } else {
                                "affine-unconsumed"
                            },
                            *span,
                            "unused resource in expression statement",
                        ));
                    }
                    _ => {}
                }
            }
            ComposeStmt::If {
                cond,
                then_body,
                else_body,
                span,
            } => {
                check_compose_expr(cond, state_env, var_kinds, ctx)?;
                let _ = check_expr_lin(cond, lin_env, lctx)?;
                let mut st_then = state_env.clone();
                let mut st_else = state_env.clone();
                narrow_state_by_cond(cond, &mut st_then, true);
                narrow_state_by_cond(cond, &mut st_else, false);
                let mut lin_then = lin_env.clone();
                let mut lin_else = lin_env.clone();
                let outer_keys: BTreeSet<String> = lin_env.vars.keys().cloned().collect();
                let mut vk_then = var_kinds.clone();
                let mut vk_else = var_kinds.clone();
                check_stmts(then_body, &mut st_then, &mut lin_then, &mut vk_then, has_emits, ctx)?;
                check_stmts(else_body, &mut st_else, &mut lin_else, &mut vk_else, has_emits, ctx)?;
                lin_then.ensure_all_consumed_since(&outer_keys, *span)?;
                lin_else.ensure_all_consumed_since(&outer_keys, *span)?;
                lin_then.vars.retain(|k, _| outer_keys.contains(k));
                lin_else.vars.retain(|k, _| outer_keys.contains(k));
                reconcile_branch_envs(lin_env, &[lin_then, lin_else], *span)?;
                merge_state_envs(state_env, &[st_then, st_else]);
            }
            ComposeStmt::While { cond, body, span } => {
                check_compose_expr(cond, state_env, var_kinds, ctx)?;
                let mut st_body = state_env.clone();
                narrow_state_by_cond(cond, &mut st_body, true);
                let mut lin_body = lin_env.clone();
                check_expr_lin(cond, &mut lin_body, lctx)?;
                lin_env.check_loop(&lin_body, *span)?;
                let outer_keys: BTreeSet<String> = lin_env.vars.keys().cloned().collect();
                let mut vk_body = var_kinds.clone();
                check_stmts(body, &mut st_body, &mut lin_body, &mut vk_body, has_emits, ctx)?;
                lin_body.ensure_all_consumed_since(&outer_keys, *span)?;
                lin_env.check_loop(&lin_body, *span)?;
                narrow_state_by_cond(cond, state_env, false);
            }
            ComposeStmt::Match {
                scrutinee,
                arms,
                span,
            } => {
                // Check for `match (Map::get_mut(players, target))`
                let map_mut_sub = extract_map_get_mut_machine(scrutinee, var_kinds);
                let sub_var_name = match scrutinee {
                    Expr::Var(v, _) if matches!(var_kinds.get(v), Some(TapeKind::SubMachine(_))) => {
                        Some(v.clone())
                    }
                    _ => None,
                };
                if map_mut_sub.is_none() && sub_var_name.is_none() {
                    check_compose_expr(scrutinee, state_env, var_kinds, ctx)?;
                }
                let (slin, sty) = if map_mut_sub.is_some() || sub_var_name.is_some() {
                    (Linearity::Copyable, None)
                } else {
                    check_expr_lin(scrutinee, lin_env, lctx)?
                };
                let outer_keys: BTreeSet<String> = lin_env.vars.keys().cloned().collect();
                let mut arm_lin_envs = Vec::with_capacity(arms.len());
                let mut arm_st_envs = Vec::with_capacity(arms.len());
                for (pat, body) in arms {
                    lin_env.check_binding(pat, *span)?;
                    let mut a_st = state_env.clone();
                    let mut a_lin = lin_env.clone();
                    let mut a_vk = var_kinds.clone();
                    if let Some(mname) = &map_mut_sub {
                        if let Pat::Some(inner, _) = pat
                            && let Pat::Var(elem_var, _) = inner.as_ref()
                        {
                            a_vk.insert(elem_var.clone(), TapeKind::SubMachine(mname.clone()));
                            a_lin
                                .var_types
                                .insert(elem_var.clone(), TypeExpr::Named(mname.clone(), vec![]));
                            if let Some(m) = ctx.machines.get(mname)
                                && !m.states.is_empty()
                            {
                                a_st.insert(
                                    elem_var.clone(),
                                    m.states.iter().map(|v| v.name.clone()).collect(),
                                );
                            }
                        }
                    } else if let Some(sv) = &sub_var_name {
                        narrow_state_by_pat(sv, pat, &mut a_st);
                    } else {
                        bind_local(&mut a_lin, pat, sty.as_ref(), slin, ctx)?;
                    }
                    check_stmts(body, &mut a_st, &mut a_lin, &mut a_vk, has_emits, ctx)?;
                    a_lin.ensure_all_consumed_since(&outer_keys, *span)?;
                    a_lin.vars.retain(|k, _| outer_keys.contains(k));
                    arm_lin_envs.push(a_lin);
                    arm_st_envs.push(a_st);
                }
                reconcile_branch_envs(lin_env, &arm_lin_envs, *span)?;
                merge_state_envs(state_env, &arm_st_envs);
            }
            ComposeStmt::For {
                pat,
                iter,
                body,
                span,
            } => {
                check_compose_expr(iter, state_env, var_kinds, ctx)?;
                let (ilin, ity) = check_expr_lin(iter, lin_env, lctx)?;
                let elem_ty = match ity {
                    Some(TypeExpr::List(t)) => Some(*t),
                    Some(TypeExpr::Map(k, v)) => Some(TypeExpr::pair(k, v)),
                    _ => None,
                };
                let mut f_st = state_env.clone();
                lin_env.check_binding(pat, *span)?;
                let mut f_lin = lin_env.clone();
                let outer_keys: BTreeSet<String> = lin_env.vars.keys().cloned().collect();
                let mut f_vk = var_kinds.clone();
                bind_local(&mut f_lin, pat, elem_ty.as_ref(), ilin, ctx)?;
                check_stmts(body, &mut f_st, &mut f_lin, &mut f_vk, has_emits, ctx)?;
                f_lin.ensure_all_consumed_since(&outer_keys, *span)?;
                lin_env.check_loop(&f_lin, *span)?;
            }
        }
    }
    Ok(())
}

fn check_assignment(
    target: &str,
    value: &Expr,
    span: Span,
    state_env: &mut BTreeMap<String, BTreeSet<String>>,
    lin_env: &mut LinEnv,
    lctx: LinCtx<'_>,
    ctx: &ComposeContext<'_>,
) -> Result<(), LangError> {
    if !lctx.submachine_vars.contains_key(target) {
        return Err(LangError::refusal(
            "unknown-tape",
            span,
            format!("unknown tape `{target}`"),
        ));
    }
    if matches!(
        lctx.submachine_vars.get(target),
        Some(TapeKind::SubMachine(_))
    ) {
        return Err(LangError::refusal(
            "private-submachine-tape",
            value.span(),
            format!("cannot directly overwrite sub-machine tape `{target}`"),
        ));
    }
    check_compose_expr(value, state_env, lctx.submachine_vars, ctx)?;
    let (lin, _) = check_expr_lin(value, lin_env, lctx)?;
    if lin != Linearity::Copyable && !lin_env.vars.contains_key(target) {
        return Err(LangError::refusal(
            "linear-unconsumed",
            span,
            "cannot store a resource on a copyable tape",
        ));
    }
    lin_env.restore_tape(target, span)
}

pub(super) fn extract_map_get_mut_machine(
    expr: &Expr,
    var_kinds: &BTreeMap<String, TapeKind>,
) -> Option<String> {
    if let Expr::QualCall {
        ns,
        op,
        args: Some(args),
        ..
    } = expr
        && ns == "Map"
        && op == "get_mut"
        && args.len() == 2
        && let Expr::Var(mvar, _) = &args[0]
        && let Some(TapeKind::MapSubMachine(_, mname)) = var_kinds.get(mvar)
    {
        return Some(mname.clone());
    }
    None
}

pub(super) fn narrow_state_by_cond(
    cond: &Expr,
    state_env: &mut BTreeMap<String, BTreeSet<String>>,
    is_true_branch: bool,
) {
    if let Expr::IsPat { expr, pat, .. } = cond
        && let Expr::Var(v, _) = expr.as_ref()
        && let Pat::Ctor { variant, .. } | Pat::CtorStruct { variant, .. } = pat
    {
        if is_true_branch {
            let mut s = BTreeSet::new();
            s.insert(variant.clone());
            state_env.insert(v.clone(), s);
        } else if let Some(cur) = state_env.get_mut(v) {
            cur.remove(variant);
        }
    }
}

pub(super) fn narrow_state_by_pat(
    var: &str,
    pat: &Pat,
    state_env: &mut BTreeMap<String, BTreeSet<String>>,
) {
    if let Pat::Ctor { variant, .. } | Pat::CtorStruct { variant, .. } = pat {
        let mut s = BTreeSet::new();
        s.insert(variant.clone());
        state_env.insert(var.to_owned(), s);
    }
}

pub(super) fn merge_state_envs(
    target: &mut BTreeMap<String, BTreeSet<String>>,
    branches: &[BTreeMap<String, BTreeSet<String>>],
) {
    if branches.is_empty() {
        return;
    }
    let keys: Vec<String> = target.keys().cloned().collect();
    for k in keys {
        let mut merged = BTreeSet::new();
        for b in branches {
            if let Some(s) = b.get(&k) {
                merged.extend(s.iter().cloned());
            }
        }
        target.insert(k, merged);
    }
}

#[expect(clippy::too_many_lines, reason = "expression-level encapsulation and typestate checker")]
pub(super) fn check_compose_expr(
    expr: &Expr,
    state_env: &mut BTreeMap<String, BTreeSet<String>>,
    var_kinds: &BTreeMap<String, TapeKind>,
    ctx: &ComposeContext<'_>,
) -> Result<(), LangError> {
    match expr {
        // Encapsulation check: forbidding direct field read on sub-machine variable!
        Expr::Field { base, field, span } => {
            if let Expr::Var(v, _) = base.as_ref()
                && let Some(TapeKind::SubMachine(mname)) = var_kinds.get(v)
            {
                return Err(LangError::refusal(
                    "private-submachine-tape",
                    *span,
                    format!(
                        "cannot access private tape `{v}.{field}` of sub-machine `{mname}` inside `compose`"
                    ),
                ));
            }
            check_compose_expr(base, state_env, var_kinds, ctx)
        }
        // Calling a rule on a sub-machine: finite-state typestate check!
        Expr::MethodCall {
            base,
            method,
            args,
            span,
        } => {
            for a in args {
                check_compose_expr(a, state_env, var_kinds, ctx)?;
            }
            if let Expr::Var(v, _) = base.as_ref()
                && let Some(TapeKind::SubMachine(mname)) = var_kinds.get(v)
            {
                check_submachine_call(v, mname, method, *span, state_env, ctx)?;
            } else {
                check_compose_expr(base, state_env, var_kinds, ctx)?;
            }
            Ok(())
        }
        Expr::MethodHandle {
            base,
            method,
            args,
            arms,
            span,
        } => {
            for a in args {
                check_compose_expr(a, state_env, var_kinds, ctx)?;
            }
            if let Expr::Var(v, _) = base.as_ref()
                && let Some(TapeKind::SubMachine(mname)) = var_kinds.get(v)
            {
                if method != "step" && method != "run" {
                    check_submachine_call(v, mname, method, *span, state_env, ctx)?;
                }
                for arm in arms {
                    let mut arm_st = state_env.clone();
                    let mut s = BTreeSet::new();
                    s.insert(state_pat_name(&arm.state_pat).to_owned());
                    arm_st.insert(v.clone(), s);
                    let mut dummy_lin = LinEnv {
                        var_types: var_kinds
                            .iter()
                            .map(|(n, k)| {
                                (n.clone(), super::lower_expr::tape_kind_lowered_ty(Some(k)))
                            })
                            .collect(),
                        ..LinEnv::default()
                    };
                    let mut vk = var_kinds.clone();
                    check_stmts(&arm.body, &mut arm_st, &mut dummy_lin, &mut vk, false, ctx)?;
                }
                // After handle loop finishes, update state to all non-handled states of `mname`
                if let Some(m) = ctx.machines.get(mname)
                    && !m.states.is_empty()
                {
                    let handled: BTreeSet<&str> =
                        arms.iter().map(|a| state_pat_name(&a.state_pat)).collect();
                    let remaining: BTreeSet<String> = m
                        .states
                        .iter()
                        .map(|s| s.name.clone())
                        .filter(|n| !handled.contains(n.as_str()))
                        .collect();
                    if !remaining.is_empty() {
                        state_env.insert(v.clone(), remaining);
                    }
                }
            }
            Ok(())
        }
        Expr::QualCall {
            ns,
            op,
            args: Some(args),
            ..
        } => {
            if (ns == "Map" || ns == "Pool")
                && op == "map_step"
                && args.len() == 2
                && let Expr::Var(coll, _) = &args[0]
                && let Expr::Lambda { params, body, .. } = &args[1]
                && params.len() == 2
            {
                let (mname, is_pool) = match var_kinds.get(coll) {
                    Some(TapeKind::MapSubMachine(_, m)) => (m.clone(), false),
                    Some(TapeKind::PoolSubMachine(m)) => (m.clone(), true),
                    _ => return Ok(()),
                };
                if let Pat::Var(elem_var, _) = &params[1] {
                    let mut inner_vk = var_kinds.clone();
                    inner_vk.insert(elem_var.clone(), TapeKind::SubMachine(mname.clone()));
                    let mut inner_st = state_env.clone();
                    if let Some(m) = ctx.machines.get(&mname)
                        && !m.states.is_empty()
                    {
                        let possible: BTreeSet<String> = if is_pool {
                            // Pool auto-prunes terminal states -> element is statically non-terminal!
                            m.states
                                .iter()
                                .filter(|v| !v.is_terminal)
                                .map(|v| v.name.clone())
                                .collect()
                        } else {
                            m.states.iter().map(|v| v.name.clone()).collect()
                        };
                        inner_st.insert(elem_var.clone(), possible);
                    }
                    check_compose_expr(body, &mut inner_st, &inner_vk, ctx)?;
                }
                return Ok(());
            }
            for a in args {
                if !matches!(a, Expr::Lambda { .. }) {
                    check_compose_expr(a, state_env, var_kinds, ctx)?;
                }
            }
            Ok(())
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            let sub_var = match scrutinee.as_ref() {
                Expr::Var(v, _) if matches!(var_kinds.get(v), Some(TapeKind::SubMachine(_))) => {
                    Some(v.clone())
                }
                _ => None,
            };
            if sub_var.is_none() {
                check_compose_expr(scrutinee, state_env, var_kinds, ctx)?;
            }
            let mut arm_sts = Vec::with_capacity(arms.len());
            for (pat, body) in arms {
                let mut a_st = state_env.clone();
                if let Some(sv) = &sub_var {
                    narrow_state_by_pat(sv, pat, &mut a_st);
                }
                check_compose_expr(body, &mut a_st, var_kinds, ctx)?;
                arm_sts.push(a_st);
            }
            merge_state_envs(state_env, &arm_sts);
            Ok(())
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => {
            check_compose_expr(cond, state_env, var_kinds, ctx)?;
            let mut st_t = state_env.clone();
            let mut st_e = state_env.clone();
            narrow_state_by_cond(cond, &mut st_t, true);
            narrow_state_by_cond(cond, &mut st_e, false);
            check_compose_expr(then_br, &mut st_t, var_kinds, ctx)?;
            check_compose_expr(else_br, &mut st_e, var_kinds, ctx)?;
            merge_state_envs(state_env, &[st_t, st_e]);
            Ok(())
        }
        Expr::Let { value, body, .. } => {
            check_compose_expr(value, state_env, var_kinds, ctx)?;
            check_compose_expr(body, state_env, var_kinds, ctx)
        }
        Expr::Tuple(a, b, _) | Expr::Binary { lhs: a, rhs: b, .. } => {
            check_compose_expr(a, state_env, var_kinds, ctx)?;
            check_compose_expr(b, state_env, var_kinds, ctx)
        }
        Expr::Unary { expr: x, .. }
        | Expr::Some(x, _)
        | Expr::Ok(x, _)
        | Expr::Err(x, _)
        | Expr::Try(x, _)
        | Expr::Discard(x, _) => check_compose_expr(x, state_env, var_kinds, ctx),
        Expr::Call { args, .. } | Expr::List(args, _) => {
            for a in args {
                check_compose_expr(a, state_env, var_kinds, ctx)?;
            }
            Ok(())
        }
        Expr::StructLit { fields, base, .. } => {
            if let Some(b) = base {
                check_compose_expr(b, state_env, var_kinds, ctx)?;
            }
            for (_, v) in fields {
                check_compose_expr(v, state_env, var_kinds, ctx)?;
            }
            Ok(())
        }
        Expr::CtorStruct { fields, .. } => {
            for (_, v) in fields {
                check_compose_expr(v, state_env, var_kinds, ctx)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

pub(super) fn check_submachine_call(
    var: &str,
    mname: &str,
    method: &str,
    sp: Span,
    state_env: &mut BTreeMap<String, BTreeSet<String>>,
    ctx: &ComposeContext<'_>,
) -> Result<(), LangError> {
    if method == "step" || method == "run" {
        return Ok(());
    }
    let Some(m) = ctx.machines.get(mname) else {
        return Err(LangError::refusal(
            "unknown-submachine-rule",
            sp,
            format!("unknown sub-machine `{mname}`"),
        ));
    };
    let Some(rule) = m.rules.iter().find(|r| r.name == method) else {
        return Err(LangError::refusal(
            "unknown-submachine-rule",
            sp,
            format!("sub-machine `{mname}` has no rule `{method}`"),
        ));
    };
    if !m.states.is_empty()
        && let Some(st) = &rule.state_trans
    {
        let req_from = state_pat_name(&st.from);
        if let Some(possible) = state_env.get(var)
            && (possible.is_empty() || possible.iter().any(|s| s != req_from))
        {
            return Err(LangError::refusal(
                "wrong-submachine-state",
                sp,
                format!(
                    "calling `{var}.{method}(...)` requires state `{mname}::{req_from}`, but `{var}` may be in `{possible:?}`"
                ),
            ));
        }
        let mut next = BTreeSet::new();
        state_expr_targets(&st.to, &mut next);
        if rule_is_guarded(rule) {
            next.insert(req_from.to_owned());
        }
        state_env.insert(var.to_owned(), next);
    }
    Ok(())
}
