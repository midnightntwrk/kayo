#![forbid(unsafe_code)]
//! Lowering `compose` `step` and `run` bodies into Stage-0 `RuleDecl`s.

use super::lower_expr::{
    build_tuple_type, lower_compose_expr, lower_effectful_expr, rewrite_state_match_pat,
    tape_kind_lowered_ty,
};
use super::rewrite::subst_cur_vars;
use super::{ComposeContext, TapeKind};
use crate::lang::ast::{
    ComposeStepDecl, ComposeStmt, Expr, FnDecl, Param, Pat, RuleDecl, StateExpr, StatePat,
    StateTrans, TapeDiff, TypeExpr, UnOp, VariantDecl, VariantKind, WhereClause,
};
use crate::lang::core_ir::CoreTape;
use crate::lang::span::{LangError, Span};
use std::collections::BTreeMap;

#[expect(clippy::too_many_lines, reason = "elaborates compose step body, state diffs, and emit clauses together")]
pub(super) fn elaborate_compose_step(
    compose_name: &str,
    step: &ComposeStepDecl,
    core_tapes: &[CoreTape],
    tape_kinds: &BTreeMap<String, TapeKind>,
    ctx: &mut ComposeContext<'_>,
) -> Result<RuleDecl, LangError> {
    let sp = step.span;
    let tape_names: Vec<String> = core_tapes.iter().map(|t| t.name.clone()).collect();
    let out_vars: Vec<String> = tape_names.iter().map(|t| format!("__out_{t}")).collect();
    let out_pat = build_tuple_pat(&out_vars, sp);

    // If a top-level `emit ev;` statement appears in `step.body`, bind `__kayo_ev` at that exact
    // sequential point and thread it out alongside the updated tapes into `WhereClause::Emit`.
    let has_top_emit = step
        .body
        .iter()
        .any(|s| matches!(s, ComposeStmt::Emit { .. }));
    let where_clauses = if has_top_emit {
        let ev_var = "__kayo_ev".to_owned();
        let rewritten_stmts: Vec<ComposeStmt> = step
            .body
            .iter()
            .map(|s| match s {
                ComposeStmt::Emit { expr, span } => ComposeStmt::Let {
                    pat: Pat::Var(ev_var.clone(), *span),
                    ty: None,
                    value: expr.clone(),
                    span: *span,
                },
                other => other.clone(),
            })
            .collect();
        let cur: BTreeMap<String, String> = tape_names
            .iter()
            .map(|t| (t.clone(), t.clone()))
            .collect();
        let finish_with_ev = |cur_map: &BTreeMap<String, String>, _ctx: &mut ComposeContext<'_>| {
            let mut elems = Vec::with_capacity(tape_names.len());
            for t in &tape_names {
                let v = cur_map.get(t).cloned().unwrap_or_else(|| t.clone());
                let expr = if let Some(TapeKind::PoolSubMachine(mname)) = tape_kinds.get(t) {
                    Expr::Call {
                        callee: format!("Pool__{mname}__prune"),
                        args: vec![Expr::Var(v, sp)],
                        span: sp,
                    }
                } else {
                    Expr::Var(v, sp)
                };
                elems.push(expr);
            }
            Expr::Tuple(
                Box::new(build_tuple_expr(&elems, sp)),
                Box::new(Expr::Var(ev_var.clone(), sp)),
                sp,
            )
        };
        let lowered_expr = lower_stmt_slice(
            compose_name,
            &rewritten_stmts,
            &tape_names,
            tape_kinds,
            &cur,
            &finish_with_ev,
            ctx,
        )?;
        vec![
            WhereClause::Let(
                Pat::Tuple(Box::new(out_pat), Box::new(Pat::Var(ev_var.clone(), sp)), sp),
                lowered_expr,
                sp,
            ),
            WhereClause::Emit(Expr::Var(ev_var, sp), sp),
        ]
    } else {
        let lowered_expr =
            lower_stmts_to_tuple(compose_name, &step.body, &tape_names, tape_kinds, true, ctx)?;
        vec![WhereClause::Let(out_pat, lowered_expr, sp)]
    };

    let diffs: Vec<TapeDiff> = core_tapes
        .iter()
        .map(|t| TapeDiff {
            tape: t.name.clone(),
            pat: Pat::Var(t.name.clone(), sp),
            after: if t.readonly {
                None
            } else {
                Some(Expr::Var(format!("__out_{}", t.name), sp))
            },
            span: sp,
        })
        .collect();

    let mut params_iter = step.params.iter();
    let input = params_iter
        .next()
        .map(|p| (p.name.clone(), p.ty.clone()));
    let extra_inputs: Vec<(String, TypeExpr)> = params_iter
        .map(|p| (p.name.clone(), p.ty.clone()))
        .collect();

    Ok(RuleDecl {
        name: step.name.clone(),
        is_override: false,
        has_input_parens: true,
        input,
        extra_inputs,
        state_trans: None,
        ret_ty: None,
        diffs,
        where_clauses,
        ret_expr: None,
        span: sp,
    })
}

#[expect(clippy::too_many_lines, reason = "lowers finite compose run lifecycle into Stage-0 rules")]
pub(super) fn elaborate_compose_run(
    compose_name: &str,
    stmts: &[ComposeStmt],
    core_tapes: &[CoreTape],
    tape_kinds: &BTreeMap<String, TapeKind>,
    states: &mut Vec<VariantDecl>,
    rules: &mut Vec<RuleDecl>,
    ctx: &mut ComposeContext<'_>,
) -> Result<(), LangError> {
    let sp = Span::default();
    let tape_names: Vec<String> = core_tapes.iter().map(|t| t.name.clone()).collect();

    // Special clean pattern: `run { while (cond) { body } }` -> `Active -> Active` (requires cond)
    // + `Active -> terminal Done` (requires !cond)!
    if stmts.len() == 1
        && let ComposeStmt::While { cond, body, span } = &stmts[0]
    {
        states.push(VariantDecl {
            name: "Active".to_owned(),
            is_terminal: false,
            kind: VariantKind::Unit,
            span: sp,
        });
        states.push(VariantDecl {
            name: "Done".to_owned(),
            is_terminal: true,
            kind: VariantKind::Unit,
            span: sp,
        });
        let cond_low = lower_compose_expr(cond, tape_kinds, ctx);
        let body_expr = lower_stmts_to_tuple(compose_name, body, &tape_names, tape_kinds, true, ctx)?;
        let out_vars: Vec<String> = tape_names.iter().map(|t| format!("__out_{t}")).collect();
        let out_pat = build_tuple_pat(&out_vars, *span);
        let diffs_step: Vec<TapeDiff> = core_tapes
            .iter()
            .map(|t| TapeDiff {
                tape: t.name.clone(),
                pat: Pat::Var(t.name.clone(), *span),
                after: if t.readonly {
                    None
                } else {
                    Some(Expr::Var(format!("__out_{}", t.name), *span))
                },
                span: *span,
            })
            .collect();
        rules.push(RuleDecl {
            name: "run_iter".to_owned(),
            is_override: false,
            has_input_parens: false,
            input: None,
            extra_inputs: Vec::new(),
            state_trans: Some(StateTrans {
                from: StatePat::Unit("Active".to_owned()),
                to: StateExpr::Unit("Active".to_owned()),
                span: *span,
            }),
            ret_ty: None,
            diffs: diffs_step,
            where_clauses: vec![
                WhereClause::Requires(cond_low.clone(), *span),
                WhereClause::Let(out_pat, body_expr, *span),
            ],
            ret_expr: None,
            span: *span,
        });
        let diffs_done: Vec<TapeDiff> = core_tapes
            .iter()
            .map(|t| TapeDiff {
                tape: t.name.clone(),
                pat: Pat::Var(t.name.clone(), *span),
                after: None,
                span: *span,
            })
            .collect();
        rules.push(RuleDecl {
            name: "run_done".to_owned(),
            is_override: false,
            has_input_parens: false,
            input: None,
            extra_inputs: Vec::new(),
            state_trans: Some(StateTrans {
                from: StatePat::Unit("Active".to_owned()),
                to: StateExpr::Unit("Done".to_owned()),
                span: *span,
            }),
            ret_ty: None,
            diffs: diffs_done,
            where_clauses: vec![WhereClause::Requires(
                Expr::Unary {
                    op: UnOp::Not,
                    expr: Box::new(cond_low),
                    span: *span,
                },
                *span,
            )],
            ret_expr: None,
            span: *span,
        });
        return Ok(());
    }

    // General finite sequential `run { s1; s2; ... }` -> `Running -> terminal Done` executing all
    // statements in deterministic order (and pruning any `Pool<M>` tapes).
    states.push(VariantDecl {
        name: "Running".to_owned(),
        is_terminal: false,
        kind: VariantKind::Unit,
        span: sp,
    });
    states.push(VariantDecl {
        name: "Done".to_owned(),
        is_terminal: true,
        kind: VariantKind::Unit,
        span: sp,
    });
    let lowered_expr = lower_stmts_to_tuple(compose_name, stmts, &tape_names, tape_kinds, true, ctx)?;
    let out_vars: Vec<String> = tape_names.iter().map(|t| format!("__out_{t}")).collect();
    let out_pat = build_tuple_pat(&out_vars, sp);
    let diffs: Vec<TapeDiff> = core_tapes
        .iter()
        .map(|t| TapeDiff {
            tape: t.name.clone(),
            pat: Pat::Var(t.name.clone(), sp),
            after: if t.readonly {
                None
            } else {
                Some(Expr::Var(format!("__out_{}", t.name), sp))
            },
            span: sp,
        })
        .collect();
    rules.push(RuleDecl {
        name: "run_exec".to_owned(),
        is_override: false,
        has_input_parens: false,
        input: None,
        extra_inputs: Vec::new(),
        state_trans: Some(StateTrans {
            from: StatePat::Unit("Running".to_owned()),
            to: StateExpr::Unit("Done".to_owned()),
            span: sp,
        }),
        ret_ty: None,
        diffs,
        where_clauses: vec![WhereClause::Let(out_pat, lowered_expr, sp)],
        ret_expr: None,
        span: sp,
    });
    Ok(())
}

pub(super) fn build_tuple_pat(names: &[String], sp: Span) -> Pat {
    if names.is_empty() {
        return Pat::Wild(sp);
    }
    let mut acc = Pat::Var(names[names.len() - 1].clone(), sp);
    for name in names[..names.len() - 1].iter().rev() {
        acc = Pat::Tuple(Box::new(Pat::Var(name.clone(), sp)), Box::new(acc), sp);
    }
    acc
}

pub(super) fn build_tuple_expr(exprs: &[Expr], sp: Span) -> Expr {
    if exprs.is_empty() {
        return Expr::Unit(sp);
    }
    let mut acc = exprs[exprs.len() - 1].clone();
    for e in exprs[..exprs.len() - 1].iter().rev() {
        acc = Expr::Tuple(Box::new(e.clone()), Box::new(acc), sp);
    }
    acc
}

pub(super) fn current_tapes_tuple(tape_names: &[String], cur: &BTreeMap<String, String>, sp: Span) -> Expr {
    let es: Vec<Expr> = tape_names
        .iter()
        .map(|t| Expr::Var(cur.get(t).cloned().unwrap_or_else(|| t.clone()), sp))
        .collect();
    build_tuple_expr(&es, sp)
}

pub(super) fn lower_stmts_to_tuple(
    compose_name: &str,
    stmts: &[ComposeStmt],
    tape_names: &[String],
    tape_kinds: &BTreeMap<String, TapeKind>,
    prune_pools: bool,
    ctx: &mut ComposeContext<'_>,
) -> Result<Expr, LangError> {
    let cur: BTreeMap<String, String> = tape_names
        .iter()
        .map(|t| (t.clone(), t.clone()))
        .collect();
    let tail_expr = |cur_map: &BTreeMap<String, String>, ctx: &mut ComposeContext<'_>| -> Expr {
        let sp = Span::default();
        let es: Vec<Expr> = tape_names
            .iter()
            .map(|t| {
                let v = Expr::Var(cur_map.get(t).cloned().unwrap_or_else(|| t.clone()), sp);
                if prune_pools
                    && let Some(TapeKind::PoolSubMachine(mname)) = tape_kinds.get(t)
                {
                    Expr::Call {
                        callee: format!("Pool__{mname}__prune"),
                        args: vec![v],
                        span: sp,
                    }
                } else {
                    v
                }
            })
            .collect();
        let _ = ctx;
        build_tuple_expr(&es, sp)
    };
    lower_stmt_slice(compose_name, stmts, tape_names, tape_kinds, &cur, &tail_expr, ctx)
}

#[expect(clippy::too_many_lines, clippy::large_stack_frames, reason = "lowers compose statement slice with state threading")]
pub(super) fn lower_stmt_slice(
    compose_name: &str,
    stmts: &[ComposeStmt],
    tape_names: &[String],
    tape_kinds: &BTreeMap<String, TapeKind>,
    cur: &BTreeMap<String, String>,
    finish: &dyn Fn(&BTreeMap<String, String>, &mut ComposeContext<'_>) -> Expr,
    ctx: &mut ComposeContext<'_>,
) -> Result<Expr, LangError> {
    let Some((first, rest)) = stmts.split_first() else {
        return Ok(finish(cur, ctx));
    };
    match first {
        ComposeStmt::Discard { expr, span } | ComposeStmt::Emit { expr, span } => {
            // `Discard` drops an affine value after evaluation; `Emit` emits its event payload via
            // `WhereClause::Emit` in `elaborate_compose_step`, so inside the state-update pipeline
            // both evaluate `expr` and continue with `rest`.
            let e = subst_cur_vars(&lower_compose_expr(expr, tape_kinds, ctx), cur);
            let cont = lower_stmt_slice(compose_name, rest, tape_names, tape_kinds, cur, finish, ctx)?;
            Ok(Expr::Let {
                pat: Pat::Wild(*span),
                ty: None,
                value: Box::new(e),
                body: Box::new(cont),
                span: *span,
            })
        }
        ComposeStmt::Assign {
            target,
            value,
            span,
        } => {
            let v_low = subst_cur_vars(&lower_compose_expr(value, tape_kinds, ctx), cur);
            let next_var = ctx.fresh(target);
            let mut next_cur = cur.clone();
            next_cur.insert(target.clone(), next_var.clone());
            let cont =
                lower_stmt_slice(compose_name, rest, tape_names, tape_kinds, &next_cur, finish, ctx)?;
            Ok(Expr::Let {
                pat: Pat::Var(next_var, *span),
                ty: None,
                value: Box::new(v_low),
                body: Box::new(cont),
                span: *span,
            })
        }
        ComposeStmt::Let { pat, ty, value, span } => {
            // Check for `let out = sub.rule(args)` or `let out = Map::map_step(coll, ...)` or `let out = Pool::map_step(coll, ...)`
            let (mut next_cur, bindings, val_expr) =
                lower_effectful_expr(compose_name, value, tape_names, tape_kinds, cur, ctx)?;
            let _ = &mut next_cur;
            let cont =
                lower_stmt_slice(compose_name, rest, tape_names, tape_kinds, &next_cur, finish, ctx)?;
            let mut body = Expr::Let {
                pat: pat.clone(),
                ty: ty.clone().map(Box::new),
                value: Box::new(val_expr),
                body: Box::new(cont),
                span: *span,
            };
            for (bpat, bval) in bindings.into_iter().rev() {
                body = Expr::Let {
                    pat: bpat,
                    ty: None,
                    value: Box::new(bval),
                    body: Box::new(body),
                    span: *span,
                };
            }
            Ok(body)
        }
        ComposeStmt::Expr { expr, span } => {
            // Special case: `Pool::spawn(pool_tape, elem_expr)` mutates `pool_tape` in place!
            if let Expr::QualCall {
                ns,
                op,
                args: Some(args),
                ..
            } = expr
                && ns == "Pool"
                && op == "spawn"
                && args.len() == 2
                && let Expr::Var(pname, _) = &args[0]
                && let Some(TapeKind::PoolSubMachine(mname)) = tape_kinds.get(pname)
            {
                let cur_p = cur.get(pname).cloned().unwrap_or_else(|| pname.clone());
                let elem = subst_cur_vars(&lower_compose_expr(&args[1], tape_kinds, ctx), cur);
                let next_p = ctx.fresh(pname);
                let mut next_cur = cur.clone();
                next_cur.insert(pname.clone(), next_p.clone());
                let cont = lower_stmt_slice(
                    compose_name,
                    rest,
                    tape_names,
                    tape_kinds,
                    &next_cur,
                    finish,
                    ctx,
                )?;
                return Ok(Expr::Let {
                    pat: Pat::Var(next_p, *span),
                    ty: None,
                    value: Box::new(Expr::Call {
                        callee: format!("Pool__{mname}__spawn"),
                        args: vec![Expr::Var(cur_p, *span), elem],
                        span: *span,
                    }),
                    body: Box::new(cont),
                    span: *span,
                });
            }
            let (next_cur, bindings, val_expr) =
                lower_effectful_expr(compose_name, expr, tape_names, tape_kinds, cur, ctx)?;
            let cont =
                lower_stmt_slice(compose_name, rest, tape_names, tape_kinds, &next_cur, finish, ctx)?;
            let mut body = Expr::Let {
                pat: Pat::Wild(*span),
                ty: None,
                value: Box::new(val_expr),
                body: Box::new(cont),
                span: *span,
            };
            for (bpat, bval) in bindings.into_iter().rev() {
                body = Expr::Let {
                    pat: bpat,
                    ty: None,
                    value: Box::new(bval),
                    body: Box::new(body),
                    span: *span,
                };
            }
            Ok(body)
        }
        ComposeStmt::If {
            cond,
            then_body,
            else_body,
            span,
        } => {
            let (after_cond_cur, cond_binds, cond_val) =
                lower_effectful_expr(compose_name, cond, tape_names, tape_kinds, cur, ctx)?;
            let branch_finish = |cm: &BTreeMap<String, String>, _ctx: &mut ComposeContext<'_>| {
                current_tapes_tuple(tape_names, cm, *span)
            };
            let then_e = lower_stmt_slice(
                compose_name,
                then_body,
                tape_names,
                tape_kinds,
                &after_cond_cur,
                &branch_finish,
                ctx,
            )?;
            let else_e = lower_stmt_slice(
                compose_name,
                else_body,
                tape_names,
                tape_kinds,
                &after_cond_cur,
                &branch_finish,
                ctx,
            )?;
            let merged_vars: Vec<String> = tape_names.iter().map(|t| ctx.fresh(t)).collect();
            let merged_pat = build_tuple_pat(&merged_vars, *span);
            let merged_cur: BTreeMap<String, String> = tape_names
                .iter()
                .zip(merged_vars.iter())
                .map(|(t, v)| (t.clone(), v.clone()))
                .collect();
            let cont =
                lower_stmt_slice(compose_name, rest, tape_names, tape_kinds, &merged_cur, finish, ctx)?;
            let mut body = Expr::Let {
                pat: merged_pat,
                ty: None,
                value: Box::new(Expr::If {
                    cond: Box::new(cond_val),
                    then_br: Box::new(then_e),
                    else_br: Box::new(else_e),
                    span: *span,
                }),
                body: Box::new(cont),
                span: *span,
            };
            for (bpat, bval) in cond_binds.into_iter().rev() {
                body = Expr::Let {
                    pat: bpat,
                    ty: None,
                    value: Box::new(bval),
                    body: Box::new(body),
                    span: *span,
                };
            }
            Ok(body)
        }
        ComposeStmt::Match {
            scrutinee,
            arms,
            span,
        } => {
            // Case 1: `match (Map::get_mut(map_tape, key_expr)) { Option::Some(elem) => ..., Option::None => ... }`
            if let Expr::QualCall {
                ns,
                op,
                args: Some(args),
                ..
            } = scrutinee
                && ns == "Map"
                && op == "get_mut"
                && args.len() == 2
                && let Expr::Var(mvar, _) = &args[0]
                && let Some(TapeKind::MapSubMachine(_, mname)) = tape_kinds.get(mvar)
            {
                let cur_m = cur.get(mvar).cloned().unwrap_or_else(|| mvar.clone());
                let key_e = subst_cur_vars(&lower_compose_expr(&args[1], tape_kinds, ctx), cur);
                let key_tmp = ctx.fresh("getm_k");
                let lookup = Expr::QualCall {
                    ns: "Map".to_owned(),
                    op: "get".to_owned(),
                    args: Some(vec![
                        Expr::Var(cur_m.clone(), *span),
                        Expr::Var(key_tmp.clone(), *span),
                    ]),
                    span: *span,
                };
                let mut lowered_arms = Vec::with_capacity(arms.len());
                for (pat, body) in arms {
                    if let Pat::Some(inner, _) = pat
                        && let Pat::Var(elem_var, _) = inner.as_ref()
                    {
                        let mut arm_tk = tape_kinds.clone();
                        arm_tk.insert(elem_var.clone(), TapeKind::SubMachine(mname.clone()));
                        let mut arm_tapes = tape_names.to_vec();
                        arm_tapes.push(elem_var.clone());
                        let mut arm_cur = cur.clone();
                        arm_cur.insert(elem_var.clone(), elem_var.clone());
                        let arm_finish =
                            |cm: &BTreeMap<String, String>, _ctx: &mut ComposeContext<'_>| {
                                let upd_elem = cm
                                    .get(elem_var)
                                    .cloned()
                                    .unwrap_or_else(|| elem_var.clone());
                                let cur_map_v =
                                    cm.get(mvar).cloned().unwrap_or_else(|| mvar.clone());
                                let write_back = Expr::QualCall {
                                    ns: "Map".to_owned(),
                                    op: "insert".to_owned(),
                                    args: Some(vec![
                                        Expr::Var(cur_map_v, *span),
                                        Expr::Var(key_tmp.clone(), *span),
                                        Expr::Var(upd_elem, *span),
                                    ]),
                                    span: *span,
                                };
                                let es: Vec<Expr> = tape_names
                                    .iter()
                                    .map(|t| {
                                        if t == mvar {
                                            write_back.clone()
                                        } else {
                                            Expr::Var(
                                                cm.get(t).cloned().unwrap_or_else(|| t.clone()),
                                                *span,
                                            )
                                        }
                                    })
                                    .collect();
                                build_tuple_expr(&es, *span)
                            };
                        let arm_expr = lower_stmt_slice(
                            compose_name,
                            body,
                            &arm_tapes,
                            &arm_tk,
                            &arm_cur,
                            &arm_finish,
                            ctx,
                        )?;
                        lowered_arms.push((pat.clone(), arm_expr));
                    } else {
                        let arm_finish =
                            |cm: &BTreeMap<String, String>, _ctx: &mut ComposeContext<'_>| {
                                current_tapes_tuple(tape_names, cm, *span)
                            };
                        let arm_expr = lower_stmt_slice(
                            compose_name,
                            body,
                            tape_names,
                            tape_kinds,
                            cur,
                            &arm_finish,
                            ctx,
                        )?;
                        lowered_arms.push((pat.clone(), arm_expr));
                    }
                }
                let merged_vars: Vec<String> = tape_names.iter().map(|t| ctx.fresh(t)).collect();
                let merged_pat = build_tuple_pat(&merged_vars, *span);
                let merged_cur: BTreeMap<String, String> = tape_names
                    .iter()
                    .zip(merged_vars.iter())
                    .map(|(t, v)| (t.clone(), v.clone()))
                    .collect();
                let cont = lower_stmt_slice(
                    compose_name,
                    rest,
                    tape_names,
                    tape_kinds,
                    &merged_cur,
                    finish,
                    ctx,
                )?;
                return Ok(Expr::Let {
                    pat: Pat::Var(key_tmp, *span),
                    ty: None,
                    value: Box::new(key_e),
                    body: Box::new(Expr::Let {
                        pat: merged_pat,
                        ty: None,
                        value: Box::new(Expr::Match {
                            scrutinee: Box::new(lookup),
                            arms: lowered_arms,
                            span: *span,
                        }),
                        body: Box::new(cont),
                        span: *span,
                    }),
                    span: *span,
                });
            }

            // Case 2: `match (sub_var) { M::Alive => ..., M::Dead => ... }` -> match `sub_var.__state`!
            if let Expr::Var(sv, _) = scrutinee
                && let Some(TapeKind::SubMachine(mname)) = tape_kinds.get(sv)
            {
                let cur_sv = cur.get(sv).cloned().unwrap_or_else(|| sv.clone());
                let st_enum = format!("{mname}__State");
                let scr = Expr::Field {
                    base: Box::new(Expr::Var(cur_sv, *span)),
                    field: "__state".to_owned(),
                    span: *span,
                };
                let branch_finish =
                    |cm: &BTreeMap<String, String>, _ctx: &mut ComposeContext<'_>| {
                        current_tapes_tuple(tape_names, cm, *span)
                    };
                let mut lowered_arms = Vec::with_capacity(arms.len());
                for (pat, body) in arms {
                    let rew_pat = rewrite_state_match_pat(pat, mname, &st_enum);
                    let arm_expr = lower_stmt_slice(
                        compose_name,
                        body,
                        tape_names,
                        tape_kinds,
                        cur,
                        &branch_finish,
                        ctx,
                    )?;
                    lowered_arms.push((rew_pat, arm_expr));
                }
                let merged_vars: Vec<String> = tape_names.iter().map(|t| ctx.fresh(t)).collect();
                let merged_pat = build_tuple_pat(&merged_vars, *span);
                let merged_cur: BTreeMap<String, String> = tape_names
                    .iter()
                    .zip(merged_vars.iter())
                    .map(|(t, v)| (t.clone(), v.clone()))
                    .collect();
                let cont = lower_stmt_slice(
                    compose_name,
                    rest,
                    tape_names,
                    tape_kinds,
                    &merged_cur,
                    finish,
                    ctx,
                )?;
                return Ok(Expr::Let {
                    pat: merged_pat,
                    ty: None,
                    value: Box::new(Expr::Match {
                        scrutinee: Box::new(scr),
                        arms: lowered_arms,
                        span: *span,
                    }),
                    body: Box::new(cont),
                    span: *span,
                });
            }

            // Case 3: General `match (expr)` (may itself invoke a guarded sub-machine rule!)
            let (after_scr_cur, scr_binds, scr_val) =
                lower_effectful_expr(compose_name, scrutinee, tape_names, tape_kinds, cur, ctx)?;
            let branch_finish = |cm: &BTreeMap<String, String>, _ctx: &mut ComposeContext<'_>| {
                current_tapes_tuple(tape_names, cm, *span)
            };
            let mut lowered_arms = Vec::with_capacity(arms.len());
            for (pat, body) in arms {
                let arm_expr = lower_stmt_slice(
                    compose_name,
                    body,
                    tape_names,
                    tape_kinds,
                    &after_scr_cur,
                    &branch_finish,
                    ctx,
                )?;
                lowered_arms.push((pat.clone(), arm_expr));
            }
            let merged_vars: Vec<String> = tape_names.iter().map(|t| ctx.fresh(t)).collect();
            let merged_pat = build_tuple_pat(&merged_vars, *span);
            let merged_cur: BTreeMap<String, String> = tape_names
                .iter()
                .zip(merged_vars.iter())
                .map(|(t, v)| (t.clone(), v.clone()))
                .collect();
            let cont =
                lower_stmt_slice(compose_name, rest, tape_names, tape_kinds, &merged_cur, finish, ctx)?;
            let mut body = Expr::Let {
                pat: merged_pat,
                ty: None,
                value: Box::new(Expr::Match {
                    scrutinee: Box::new(scr_val),
                    arms: lowered_arms,
                    span: *span,
                }),
                body: Box::new(cont),
                span: *span,
            };
            for (bpat, bval) in scr_binds.into_iter().rev() {
                body = Expr::Let {
                    pat: bpat,
                    ty: None,
                    value: Box::new(bval),
                    body: Box::new(body),
                    span: *span,
                };
            }
            Ok(body)
        }
        ComposeStmt::For {
            pat,
            iter,
            body,
            span,
        } => {
            let iter_low = subst_cur_vars(&lower_compose_expr(iter, tape_kinds, ctx), cur);
            // If `iter` is a `Map` variable (or `Map::reduce_by_key`), iterate via `Map::entries(iter)`!
            let list_expr = if is_map_expr(iter, tape_kinds) {
                Expr::QualCall {
                    ns: "Map".to_owned(),
                    op: "entries".to_owned(),
                    args: Some(vec![iter_low]),
                    span: *span,
                }
            } else {
                iter_low
            };
            let acc_var = ctx.fresh("for_acc");
            let elem_var = ctx.fresh("for_el");
            let loop_tape_vars: Vec<String> = tape_names.iter().map(|t| ctx.fresh(t)).collect();
            let loop_cur: BTreeMap<String, String> = tape_names
                .iter()
                .zip(loop_tape_vars.iter())
                .map(|(t, v)| (t.clone(), v.clone()))
                .collect();
            let loop_finish = |cm: &BTreeMap<String, String>, _ctx: &mut ComposeContext<'_>| {
                current_tapes_tuple(tape_names, cm, *span)
            };
            let loop_body =
                lower_stmt_slice(compose_name, body, tape_names, tape_kinds, &loop_cur, &loop_finish, ctx)?;
            let fold_step = Expr::Let {
                pat: build_tuple_pat(&loop_tape_vars, *span),
                ty: None,
                value: Box::new(Expr::Var(acc_var.clone(), *span)),
                body: Box::new(Expr::Let {
                    pat: pat.clone(),
                    ty: None,
                    value: Box::new(Expr::Var(elem_var.clone(), *span)),
                    body: Box::new(loop_body),
                    span: *span,
                }),
                span: *span,
            };
            let fold_expr = Expr::ListFold {
                list: Box::new(list_expr),
                init: Box::new(current_tapes_tuple(tape_names, cur, *span)),
                acc_var,
                elem_var,
                body: Box::new(fold_step),
                span: *span,
            };
            let after_vars: Vec<String> = tape_names.iter().map(|t| ctx.fresh(t)).collect();
            let after_cur: BTreeMap<String, String> = tape_names
                .iter()
                .zip(after_vars.iter())
                .map(|(t, v)| (t.clone(), v.clone()))
                .collect();
            let cont =
                lower_stmt_slice(compose_name, rest, tape_names, tape_kinds, &after_cur, finish, ctx)?;
            Ok(Expr::Let {
                pat: build_tuple_pat(&after_vars, *span),
                ty: None,
                value: Box::new(fold_expr),
                body: Box::new(cont),
                span: *span,
            })
        }
        // (`ComposeStmt::Emit` handled above alongside `Discard`)
        ComposeStmt::While { cond, body, span } => {
            let helper_name = format!("{compose_name}__while_{}", ctx.fresh("w"));
            let mut fn_params = Vec::with_capacity(tape_names.len());
            let mut param_tys = Vec::with_capacity(tape_names.len());
            for t in tape_names {
                let ty = tape_kind_lowered_ty(tape_kinds.get(t));
                param_tys.push(ty.clone());
                fn_params.push(Param {
                    name: t.clone(),
                    ty,
                    span: *span,
                });
            }
            let tuple_ret_ty = build_tuple_type(&param_tys);
            let loop_cur: BTreeMap<String, String> = tape_names
                .iter()
                .map(|t| (t.clone(), t.clone()))
                .collect();
            let cond_low = lower_compose_expr(cond, tape_kinds, ctx);
            let recurse_finish = |cm: &BTreeMap<String, String>, _ctx: &mut ComposeContext<'_>| {
                let call_args: Vec<Expr> = tape_names
                    .iter()
                    .map(|t| Expr::Var(cm.get(t).cloned().unwrap_or_else(|| t.clone()), *span))
                    .collect();
                Expr::Call {
                    callee: helper_name.clone(),
                    args: call_args,
                    span: *span,
                }
            };
            let then_br = lower_stmt_slice(
                compose_name,
                body,
                tape_names,
                tape_kinds,
                &loop_cur,
                &recurse_finish,
                ctx,
            )?;
            let else_br = current_tapes_tuple(tape_names, &loop_cur, *span);
            ctx.fns.push(FnDecl {
                name: helper_name.clone(),
                type_params: Vec::new(),
                is_partial: true,
                decreases: None,
                requires: None,
                params: fn_params,
                ret_ty: tuple_ret_ty,
                body: Expr::If {
                    cond: Box::new(cond_low),
                    then_br: Box::new(then_br),
                    else_br: Box::new(else_br),
                    span: *span,
                },
                span: *span,
            });
            let init_args: Vec<Expr> = tape_names
                .iter()
                .map(|t| Expr::Var(cur.get(t).cloned().unwrap_or_else(|| t.clone()), *span))
                .collect();
            let call_expr = Expr::Call {
                callee: helper_name,
                args: init_args,
                span: *span,
            };
            let after_vars: Vec<String> = tape_names.iter().map(|t| ctx.fresh(t)).collect();
            let after_cur: BTreeMap<String, String> = tape_names
                .iter()
                .zip(after_vars.iter())
                .map(|(t, v)| (t.clone(), v.clone()))
                .collect();
            let cont = lower_stmt_slice(
                compose_name,
                rest,
                tape_names,
                tape_kinds,
                &after_cur,
                finish,
                ctx,
            )?;
            Ok(Expr::Let {
                pat: build_tuple_pat(&after_vars, *span),
                ty: None,
                value: Box::new(call_expr),
                body: Box::new(cont),
                span: *span,
            })
        }
    }
}

pub(super) fn is_map_expr(expr: &Expr, tape_kinds: &BTreeMap<String, TapeKind>) -> bool {
    match expr {
        Expr::Var(v, _) => matches!(
            tape_kinds.get(v),
            Some(TapeKind::MapSubMachine(_, _) | TapeKind::Plain(TypeExpr::Map(_, _)))
        ),
        Expr::QualCall { ns, op, .. } if ns == "Map" && (op == "reduce_by_key" || op == "retain" || op == "empty" || op == "insert") => true,
        _ => false,
    }
}
