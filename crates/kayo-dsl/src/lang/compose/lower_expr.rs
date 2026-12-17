#![forbid(unsafe_code)]
//! Lowering effectful sub-machine / pool calls, `handle` blocks, and pure expressions inside `compose`.

use super::lower::{build_tuple_pat, current_tapes_tuple, lower_stmt_slice};
use super::rewrite::subst_cur_vars;
use super::synth::{ensure_machine_synthesized, state_pat_to_pat};
use super::{ComposeContext, TapeKind};
use crate::lang::ast::{ComposeHandleArm, Expr, FnDecl, Param, Pat, TypeExpr};
use crate::lang::span::{LangError, Span};
use std::collections::BTreeMap;

type EffectfulLowerResult = Result<(BTreeMap<String, String>, Vec<(Pat, Expr)>, Expr), LangError>;

/// Lower an expression that may update one or more sub-machine tapes (such as `sub.rule(args)`,
/// `sub.mcycle() handle { ... }`, `Map::map_step(coll, ...)`, or `Pool::map_step(coll, ...)`).
#[expect(clippy::too_many_lines, clippy::large_stack_frames, reason = "lowers sub-machine calls, handle blocks, and map_step")]
pub(super) fn lower_effectful_expr(
    compose_name: &str,
    expr: &Expr,
    tape_names: &[String],
    tape_kinds: &BTreeMap<String, TapeKind>,
    cur: &BTreeMap<String, String>,
    ctx: &mut ComposeContext<'_>,
) -> EffectfulLowerResult {
    let sp = expr.span();

    // 1. Direct rule call `sub.rule(args...)` (with nested sub-machine calls in `args` supported!)
    if let Expr::MethodCall {
        base, method, args, ..
    } = expr
        && let Expr::Var(sv, _) = base.as_ref()
        && let Some(TapeKind::SubMachine(mname)) = tape_kinds.get(sv)
    {
        let mut next_cur = cur.clone();
        let mut binds = Vec::new();
        let mut lowered_args = Vec::with_capacity(args.len() + 1);
        let cur_sv = next_cur.get(sv).cloned().unwrap_or_else(|| sv.to_owned());
        lowered_args.push(Expr::Var(cur_sv, sp));
        for a in args {
            let (ac, ab, av) =
                lower_effectful_expr(compose_name, a, tape_names, tape_kinds, &next_cur, ctx)?;
            next_cur = ac;
            binds.extend(ab);
            lowered_args.push(av);
        }
        // Re-fetch receiver in case an arg updated another tape (or same tape)
        lowered_args[0] = Expr::Var(next_cur.get(sv).cloned().unwrap_or_else(|| sv.clone()), sp);

        let next_sv = ctx.fresh(sv);
        let ret_var = ctx.fresh("ret");
        if method == "step" {
            // `sub.step()` -> `match (M__step_once(sub)) { Some(n) => n, None => sub }`
            let recv_expr = lowered_args[0].clone();
            let step_call = Expr::Call {
                callee: format!("{mname}__step_once"),
                args: vec![recv_expr.clone()],
                span: sp,
            };
            let n_tmp = ctx.fresh("st_next");
            binds.push((
                Pat::Var(next_sv.clone(), sp),
                Expr::Match {
                    scrutinee: Box::new(step_call),
                    arms: vec![
                        (
                            Pat::Some(Box::new(Pat::Var(n_tmp.clone(), sp)), sp),
                            Expr::Var(n_tmp, sp),
                        ),
                        (Pat::None(sp), recv_expr),
                    ],
                    span: sp,
                },
            ));
            next_cur.insert(sv.clone(), next_sv);
            return Ok((next_cur, binds, Expr::Unit(sp)));
        }
        let call = Expr::Call {
            callee: format!("{mname}__call_{method}"),
            args: lowered_args,
            span: sp,
        };
        binds.push((
            Pat::Tuple(
                Box::new(Pat::Var(next_sv.clone(), sp)),
                Box::new(Pat::Var(ret_var.clone(), sp)),
                sp,
            ),
            call,
        ));
        next_cur.insert(sv.clone(), next_sv);
        return Ok((next_cur, binds, Expr::Var(ret_var, sp)));
    }

    // 2. Lexically handled call `cpu.mcycle() handle { WaitingMem { addr } => cpu.recv_mem(bus.read(addr)), }`
    if let Expr::MethodHandle {
        base,
        method,
        args,
        arms,
        ..
    } = expr
        && let Expr::Var(sv, _) = base.as_ref()
        && let Some(TapeKind::SubMachine(mname)) = tape_kinds.get(sv)
    {
        return lower_method_handle(
            compose_name,
            sv,
            mname,
            method,
            args,
            arms,
            tape_names,
            tape_kinds,
            cur,
            sp,
            ctx,
        );
    }

    // 3. `Map::map_step(map_tape, |k, elem| body)` -> threads updated map AND returns `List<(K, Out)>`!
    if let Expr::QualCall {
        ns,
        op,
        args: Some(args),
        ..
    } = expr
        && (ns == "Map" || ns == "Pool")
        && op == "map_step"
        && args.len() == 2
        && let Expr::Var(coll, _) = &args[0]
        && let Expr::Lambda { params, body, .. } = &args[1]
        && params.len() == 2
    {
        let (mname, is_pool) = match tape_kinds.get(coll) {
            Some(TapeKind::MapSubMachine(_, m)) => (m.clone(), false),
            Some(TapeKind::PoolSubMachine(m)) => (m.clone(), true),
            _ => {
                let low = subst_cur_vars(&lower_compose_expr(expr, tape_kinds, ctx), cur);
                return Ok((cur.clone(), Vec::new(), low));
            }
        };
        let cur_coll = cur.get(coll).cloned().unwrap_or_else(|| coll.clone());
        let items_expr = if is_pool {
            Expr::Field {
                base: Box::new(Expr::Var(cur_coll.clone(), sp)),
                field: "items".to_owned(),
                span: sp,
            }
        } else {
            Expr::Var(cur_coll.clone(), sp)
        };
        let k_var = match &params[0] {
            Pat::Var(k, _) => k.clone(),
            _ => ctx.fresh("mk"),
        };
        let elem_var = match &params[1] {
            Pat::Var(e, _) => e.clone(),
            _ => ctx.fresh("mel"),
        };
        let mut inner_tk = tape_kinds.clone();
        inner_tk.insert(elem_var.clone(), TapeKind::SubMachine(mname.clone()));
        let mut inner_cur = cur.clone();
        inner_cur.insert(elem_var.clone(), elem_var.clone());
        let (after_el_cur, el_binds, el_out) = lower_effectful_expr(
            compose_name,
            body,
            std::slice::from_ref(&elem_var),
            &inner_tk,
            &inner_cur,
            ctx,
        )?;
        let upd_el = after_el_cur
            .get(&elem_var)
            .cloned()
            .unwrap_or_else(|| elem_var.clone());

        let acc_var = ctx.fresh("ms_acc");
        let acc_m = ctx.fresh("ms_m");
        let acc_out = ctx.fresh("ms_out");
        let entry_var = ctx.fresh("ms_kv");

        let mut step_body = Expr::Tuple(
            Box::new(Expr::QualCall {
                ns: "Map".to_owned(),
                op: "insert".to_owned(),
                args: Some(vec![
                    Expr::Var(acc_m.clone(), sp),
                    Expr::Var(k_var.clone(), sp),
                    Expr::Var(upd_el, sp),
                ]),
                span: sp,
            }),
            Box::new(Expr::QualCall {
                ns: "List".to_owned(),
                op: "push".to_owned(),
                args: Some(vec![
                    Expr::Var(acc_out.clone(), sp),
                    Expr::Tuple(
                        Box::new(Expr::Var(k_var.clone(), sp)),
                        Box::new(el_out),
                        sp,
                    ),
                ]),
                span: sp,
            }),
            sp,
        );
        for (bp, bv) in el_binds.into_iter().rev() {
            step_body = Expr::Let {
                pat: bp,
                ty: None,
                value: Box::new(bv),
                body: Box::new(step_body),
                span: sp,
            };
        }
        let fold_step = Expr::Let {
            pat: Pat::Tuple(
                Box::new(Pat::Var(acc_m, sp)),
                Box::new(Pat::Var(acc_out, sp)),
                sp,
            ),
            ty: None,
            value: Box::new(Expr::Var(acc_var.clone(), sp)),
            body: Box::new(Expr::Let {
                pat: Pat::Tuple(
                    Box::new(Pat::Var(k_var, sp)),
                    Box::new(Pat::Var(elem_var, sp)),
                    sp,
                ),
                ty: None,
                value: Box::new(Expr::Var(entry_var.clone(), sp)),
                body: Box::new(step_body),
                span: sp,
            }),
            span: sp,
        };
        let fold = Expr::ListFold {
            list: Box::new(Expr::QualCall {
                ns: "Map".to_owned(),
                op: "entries".to_owned(),
                args: Some(vec![items_expr]),
                span: sp,
            }),
            init: Box::new(Expr::Tuple(
                Box::new(Expr::QualCall {
                    ns: "Map".to_owned(),
                    op: "empty".to_owned(),
                    args: Some(Vec::new()),
                    span: sp,
                }),
                Box::new(Expr::List(Vec::new(), sp)),
                sp,
            )),
            acc_var,
            elem_var: entry_var,
            body: Box::new(fold_step),
            span: sp,
        };
        let next_items = ctx.fresh("ms_items");
        let out_list = ctx.fresh("ms_res");
        let mut binds = vec![(
            Pat::Tuple(
                Box::new(Pat::Var(next_items.clone(), sp)),
                Box::new(Pat::Var(out_list.clone(), sp)),
                sp,
            ),
            fold,
        )];
        let mut next_cur = cur.clone();
        if is_pool {
            let next_pool = ctx.fresh(coll);
            binds.push((
                Pat::Var(next_pool.clone(), sp),
                Expr::StructLit {
                    name: format!("Pool__{mname}"),
                    base: Some(Box::new(Expr::Var(cur_coll, sp))),
                    fields: vec![("items".to_owned(), Expr::Var(next_items, sp))],
                    span: sp,
                },
            ));
            next_cur.insert(coll.clone(), next_pool);
        } else {
            next_cur.insert(coll.clone(), next_items);
        }
        return Ok((next_cur, binds, Expr::Var(out_list, sp)));
    }

    // 4. `match (sub_var) { M::Alive => expr1, M::Dead => expr2 }` inside an expression (like `Map::map_step` body!)
    if let Expr::Match {
        scrutinee, arms, ..
    } = expr
        && let Expr::Var(sv, _) = scrutinee.as_ref()
        && let Some(TapeKind::SubMachine(mname)) = tape_kinds.get(sv)
    {
        let cur_sv = cur.get(sv).cloned().unwrap_or_else(|| sv.clone());
        let st_enum = format!("{mname}__State");
        let mut lowered_arms = Vec::with_capacity(arms.len());
        for (pat, body) in arms {
            let rew_pat = rewrite_state_match_pat(pat, mname, &st_enum);
            let (ac, ab, av) =
                lower_effectful_expr(compose_name, body, tape_names, tape_kinds, cur, ctx)?;
            let upd_sv = ac.get(sv).cloned().unwrap_or_else(|| cur_sv.clone());
            let mut arm_e = Expr::Tuple(Box::new(Expr::Var(upd_sv, sp)), Box::new(av), sp);
            for (bp, bv) in ab.into_iter().rev() {
                arm_e = Expr::Let {
                    pat: bp,
                    ty: None,
                    value: Box::new(bv),
                    body: Box::new(arm_e),
                    span: sp,
                };
            }
            lowered_arms.push((rew_pat, arm_e));
        }
        let next_sv = ctx.fresh(sv);
        let out_v = ctx.fresh("m_out");
        let m_expr = Expr::Match {
            scrutinee: Box::new(Expr::Field {
                base: Box::new(Expr::Var(cur_sv, sp)),
                field: "__state".to_owned(),
                span: sp,
            }),
            arms: lowered_arms,
            span: sp,
        };
        let mut next_cur = cur.clone();
        next_cur.insert(sv.clone(), next_sv.clone());
        return Ok((
            next_cur,
            vec![(
                Pat::Tuple(
                    Box::new(Pat::Var(next_sv, sp)),
                    Box::new(Pat::Var(out_v.clone(), sp)),
                    sp,
                ),
                m_expr,
            )],
            Expr::Var(out_v, sp),
        ));
    }

    // 4b. `let pat = value; body` inside an effectful expression (e.g. `Map::map_step` arm body!)
    if let Expr::Let {
        pat,
        ty: _,
        value,
        body,
        span,
    } = expr
    {
        let (c1, mut b1, v1) =
            lower_effectful_expr(compose_name, value, tape_names, tape_kinds, cur, ctx)?;
        b1.push((pat.clone(), v1));
        let (c2, b2, v2) =
            lower_effectful_expr(compose_name, body, tape_names, tape_kinds, &c1, ctx)?;
        b1.extend(b2);
        let _ = span;
        return Ok((c2, b1, v2));
    }

    // 4c. General `match (scrut) { pat => body, ... }` inside an effectful expression:
    // thread all `tape_names` cleanly across every arm so nested sub-machine calls/matches work!
    if let Expr::Match {
        scrutinee, arms, ..
    } = expr
    {
        let (c_scrut, mut binds, scrut_v) =
            lower_effectful_expr(compose_name, scrutinee, tape_names, tape_kinds, cur, ctx)?;
        let mut lowered_arms = Vec::with_capacity(arms.len());
        for (pat, body) in arms {
            let (ac, ab, av) =
                lower_effectful_expr(compose_name, body, tape_names, tape_kinds, &c_scrut, ctx)?;
            let mut arm_e = Expr::Tuple(
                Box::new(current_tapes_tuple(tape_names, &ac, sp)),
                Box::new(av),
                sp,
            );
            for (bp, bv) in ab.into_iter().rev() {
                arm_e = Expr::Let {
                    pat: bp,
                    ty: None,
                    value: Box::new(bv),
                    body: Box::new(arm_e),
                    span: sp,
                };
            }
            lowered_arms.push((pat.clone(), arm_e));
        }
        let fresh_names: Vec<String> = tape_names.iter().map(|t| ctx.fresh(t)).collect();
        let out_v = ctx.fresh("em_out");
        let m_expr = Expr::Match {
            scrutinee: Box::new(scrut_v),
            arms: lowered_arms,
            span: sp,
        };
        binds.push((
            Pat::Tuple(
                Box::new(build_tuple_pat(&fresh_names, sp)),
                Box::new(Pat::Var(out_v.clone(), sp)),
                sp,
            ),
            m_expr,
        ));
        let mut next_cur = c_scrut;
        for (t, fv) in tape_names.iter().zip(fresh_names) {
            next_cur.insert(t.clone(), fv);
        }
        return Ok((next_cur, binds, Expr::Var(out_v, sp)));
    }

    // 4d. General `if cond { then_br } else { else_br }` inside an effectful expression:
    if let Expr::If {
        cond,
        then_br,
        else_br,
        ..
    } = expr
    {
        let (c_cond, mut binds, cond_v) =
            lower_effectful_expr(compose_name, cond, tape_names, tape_kinds, cur, ctx)?;
        let (tc, tb, tv) =
            lower_effectful_expr(compose_name, then_br, tape_names, tape_kinds, &c_cond, ctx)?;
        let mut then_e = Expr::Tuple(
            Box::new(current_tapes_tuple(tape_names, &tc, sp)),
            Box::new(tv),
            sp,
        );
        for (bp, bv) in tb.into_iter().rev() {
            then_e = Expr::Let {
                pat: bp,
                ty: None,
                value: Box::new(bv),
                body: Box::new(then_e),
                span: sp,
            };
        }
        let (ec, eb, ev) =
            lower_effectful_expr(compose_name, else_br, tape_names, tape_kinds, &c_cond, ctx)?;
        let mut else_e = Expr::Tuple(
            Box::new(current_tapes_tuple(tape_names, &ec, sp)),
            Box::new(ev),
            sp,
        );
        for (bp, bv) in eb.into_iter().rev() {
            else_e = Expr::Let {
                pat: bp,
                ty: None,
                value: Box::new(bv),
                body: Box::new(else_e),
                span: sp,
            };
        }
        let fresh_names: Vec<String> = tape_names.iter().map(|t| ctx.fresh(t)).collect();
        let out_v = ctx.fresh("ei_out");
        let if_expr = Expr::If {
            cond: Box::new(cond_v),
            then_br: Box::new(then_e),
            else_br: Box::new(else_e),
            span: sp,
        };
        binds.push((
            Pat::Tuple(
                Box::new(build_tuple_pat(&fresh_names, sp)),
                Box::new(Pat::Var(out_v.clone(), sp)),
                sp,
            ),
            if_expr,
        ));
        let mut next_cur = c_cond;
        for (t, fv) in tape_names.iter().zip(fresh_names) {
            next_cur.insert(t.clone(), fv);
        }
        return Ok((next_cur, binds, Expr::Var(out_v, sp)));
    }

    // 5. Plain pure expression (may still contain `Map::reduce_by_key` / `List::filter_map` / `M::init` / `Pool::empty`)
    let low = subst_cur_vars(&lower_compose_expr(expr, tape_kinds, ctx), cur);
    Ok((cur.clone(), Vec::new(), low))
}

#[expect(clippy::too_many_arguments, clippy::too_many_lines, clippy::large_stack_frames, reason = "lowers lexical handle { StatePat => ... } into Stage-0 recursive helper")]
pub(super) fn lower_method_handle(
    compose_name: &str,
    sv: &str,
    mname: &str,
    method: &str,
    args: &[Expr],
    arms: &[ComposeHandleArm],
    tape_names: &[String],
    tape_kinds: &BTreeMap<String, TapeKind>,
    cur: &BTreeMap<String, String>,
    sp: Span,
    ctx: &mut ComposeContext<'_>,
) -> EffectfulLowerResult {
    let st_enum = format!("{mname}__State");
    let mut next_cur = cur.clone();
    let mut binds = Vec::new();

    // First execute the initial step/call on `sv`
    let (ret_var_opt, is_loop) = if method == "run" {
        (None, true)
    } else if method == "step" {
        let cur_sv = next_cur.get(sv).cloned().unwrap_or_else(|| sv.to_owned());
        let next_sv = ctx.fresh(sv);
        let n_tmp = ctx.fresh("mh_n");
        binds.push((
            Pat::Var(next_sv.clone(), sp),
            Expr::Match {
                scrutinee: Box::new(Expr::Call {
                    callee: format!("{mname}__step_once"),
                    args: vec![Expr::Var(cur_sv.clone(), sp)],
                    span: sp,
                }),
                arms: vec![
                    (
                        Pat::Some(Box::new(Pat::Var(n_tmp.clone(), sp)), sp),
                        Expr::Var(n_tmp, sp),
                    ),
                    (Pat::None(sp), Expr::Var(cur_sv, sp)),
                ],
                span: sp,
            },
        ));
        next_cur.insert(sv.to_owned(), next_sv);
        (None, false)
    } else {
        // Named rule call (e.g. `cpu.mcycle()` or `cpu.instr()`), then handle any yielded state!
        let mut call_args = vec![Expr::Var(
            next_cur.get(sv).cloned().unwrap_or_else(|| sv.to_owned()),
            sp,
        )];
        for a in args {
            call_args.push(subst_cur_vars(&lower_compose_expr(a, tape_kinds, ctx), &next_cur));
        }
        let next_sv = ctx.fresh(sv);
        let ret_v = ctx.fresh("mh_ret");
        binds.push((
            Pat::Tuple(
                Box::new(Pat::Var(next_sv.clone(), sp)),
                Box::new(Pat::Var(ret_v.clone(), sp)),
                sp,
            ),
            Expr::Call {
                callee: format!("{mname}__call_{method}"),
                args: call_args,
                span: sp,
            },
        ));
        next_cur.insert(sv.to_owned(), next_sv);
        (Some(ret_v), true)
    };

    if is_loop {
        // Synthesize a `partial fn` loop that runs `M__step_once` + matching `handle` arms until stuck!
        let helper_name = format!("{compose_name}__handle_{}", ctx.fresh("run"));
        let mut fn_params = Vec::new();
        let mut param_tys = Vec::new();
        for t in tape_names {
            let ty = tape_kind_lowered_ty(tape_kinds.get(t));
            param_tys.push(ty.clone());
            fn_params.push(Param {
                name: t.clone(),
                ty,
                span: sp,
            });
        }
        let tuple_ret_ty = build_tuple_type(&param_tys);
        let loop_cur: BTreeMap<String, String> = tape_names
            .iter()
            .map(|t| (t.clone(), t.clone()))
            .collect();
        let recurse_finish = |cm: &BTreeMap<String, String>, _ctx: &mut ComposeContext<'_>| {
            let call_args: Vec<Expr> = tape_names
                .iter()
                .map(|t| Expr::Var(cm.get(t).cloned().unwrap_or_else(|| t.clone()), sp))
                .collect();
            Expr::Call {
                callee: helper_name.clone(),
                args: call_args,
                span: sp,
            }
        };
        let mut handle_match_arms = Vec::new();
        for arm in arms {
            let pat = state_pat_to_pat(&st_enum, &arm.state_pat, sp);
            let arm_body = lower_stmt_slice(
                compose_name,
                &arm.body,
                tape_names,
                tape_kinds,
                &loop_cur,
                &recurse_finish,
                ctx,
            )?;
            handle_match_arms.push((pat, arm_body));
        }
        handle_match_arms.push((Pat::Wild(sp), current_tapes_tuple(tape_names, &loop_cur, sp)));
        let step_next_var = ctx.fresh("hstep");
        let rec_after_step_args: Vec<Expr> = tape_names
            .iter()
            .map(|t| {
                if t == sv {
                    Expr::Var(step_next_var.clone(), sp)
                } else {
                    Expr::Var(t.clone(), sp)
                }
            })
            .collect();
        let helper_body = Expr::Match {
            scrutinee: Box::new(Expr::Call {
                callee: format!("{mname}__step_once"),
                args: vec![Expr::Var(sv.to_owned(), sp)],
                span: sp,
            }),
            arms: vec![
                (
                    Pat::Some(Box::new(Pat::Var(step_next_var, sp)), sp),
                    Expr::Call {
                        callee: helper_name.clone(),
                        args: rec_after_step_args,
                        span: sp,
                    },
                ),
                (
                    Pat::None(sp),
                    Expr::Match {
                        scrutinee: Box::new(Expr::Field {
                            base: Box::new(Expr::Var(sv.to_owned(), sp)),
                            field: "__state".to_owned(),
                            span: sp,
                        }),
                        arms: handle_match_arms,
                        span: sp,
                    },
                ),
            ],
            span: sp,
        };
        ctx.fns.push(FnDecl {
            name: helper_name.clone(),
            type_params: Vec::new(),
            is_partial: true,
            decreases: None,
            requires: None,
            params: fn_params,
            ret_ty: tuple_ret_ty,
            body: helper_body,
            span: sp,
        });
        let call_args: Vec<Expr> = tape_names
            .iter()
            .map(|t| Expr::Var(next_cur.get(t).cloned().unwrap_or_else(|| t.clone()), sp))
            .collect();
        let after_vars: Vec<String> = tape_names.iter().map(|t| ctx.fresh(t)).collect();
        binds.push((
            build_tuple_pat(&after_vars, sp),
            Expr::Call {
                callee: helper_name,
                args: call_args,
                span: sp,
            },
        ));
        for (t, v) in tape_names.iter().zip(after_vars) {
            next_cur.insert(t.clone(), v);
        }
        return Ok((
            next_cur,
            binds,
            ret_var_opt.map_or(Expr::Unit(sp), |rv| Expr::Var(rv, sp)),
        ));
    }

    // Single-shot `handle` after `step` or named rule (`cpu.mcycle() handle { WaitingMem { addr } => cpu.recv_mem(bus.read(addr)) }`):
    let branch_finish = |cm: &BTreeMap<String, String>, _ctx: &mut ComposeContext<'_>| {
        current_tapes_tuple(tape_names, cm, sp)
    };
    let mut handle_match_arms = Vec::new();
    for arm in arms {
        let pat = state_pat_to_pat(&st_enum, &arm.state_pat, sp);
        let arm_body = lower_stmt_slice(
            compose_name,
            &arm.body,
            tape_names,
            tape_kinds,
            &next_cur,
            &branch_finish,
            ctx,
        )?;
        handle_match_arms.push((pat, arm_body));
    }
    handle_match_arms.push((Pat::Wild(sp), current_tapes_tuple(tape_names, &next_cur, sp)));
    let cur_sv = next_cur.get(sv).cloned().unwrap_or_else(|| sv.to_owned());
    let after_vars: Vec<String> = tape_names.iter().map(|t| ctx.fresh(t)).collect();
    binds.push((
        build_tuple_pat(&after_vars, sp),
        Expr::Match {
            scrutinee: Box::new(Expr::Field {
                base: Box::new(Expr::Var(cur_sv, sp)),
                field: "__state".to_owned(),
                span: sp,
            }),
            arms: handle_match_arms,
            span: sp,
        },
    ));
    for (t, v) in tape_names.iter().zip(after_vars) {
        next_cur.insert(t.clone(), v);
    }
    let out_expr = ret_var_opt.map_or_else(|| Expr::Unit(sp), |v| Expr::Var(v, sp));
    Ok((next_cur, binds, out_expr))
}

pub(super) fn tape_kind_lowered_ty(kind: Option<&TapeKind>) -> TypeExpr {
    match kind {
        Some(TapeKind::Plain(ty)) => ty.clone(),
        Some(TapeKind::SubMachine(m)) => TypeExpr::Named(format!("{m}__Inst"), Vec::new()),
        Some(TapeKind::MapSubMachine(k, m)) => TypeExpr::Map(
            Box::new(k.clone()),
            Box::new(TypeExpr::Named(format!("{m}__Inst"), Vec::new())),
        ),
        Some(TapeKind::PoolSubMachine(m)) => TypeExpr::Named(format!("Pool__{m}"), Vec::new()),
        None => TypeExpr::Unit,
    }
}

pub(super) fn build_tuple_type(tys: &[TypeExpr]) -> TypeExpr {
    if tys.is_empty() {
        return TypeExpr::Unit;
    }
    let mut acc = tys[tys.len() - 1].clone();
    for t in tys[..tys.len() - 1].iter().rev() {
        acc = TypeExpr::Tuple(Box::new(t.clone()), Box::new(acc));
    }
    acc
}

pub(super) fn rewrite_state_match_pat(pat: &Pat, mname: &str, st_enum: &str) -> Pat {
    match pat {
        Pat::Ctor {
            enum_name,
            variant,
            args,
            span,
        } if enum_name == mname => Pat::Ctor {
            enum_name: st_enum.to_owned(),
            variant: variant.clone(),
            args: args.clone(),
            span: *span,
        },
        Pat::CtorStruct {
            enum_name,
            variant,
            fields,
            span,
        } if enum_name == mname => Pat::CtorStruct {
            enum_name: st_enum.to_owned(),
            variant: variant.clone(),
            fields: fields.clone(),
            span: *span,
        },
        other => other.clone(),
    }
}

/// Lower pure sub-expressions inside `compose` (rewriting `M::init({ ... })`, `sub is M::State`,
/// and `Pool::empty()` into Stage-0 `StructLit` / `IsPat` expressions).
#[expect(clippy::too_many_lines, reason = "recursive expression lowering inside compose")]
pub(super) fn lower_compose_expr(
    expr: &Expr,
    tape_kinds: &BTreeMap<String, TapeKind>,
    ctx: &mut ComposeContext<'_>,
) -> Expr {
    let sp = expr.span();
    match expr {
        Expr::MachineInit {
            machine, fields, ..
        } => {
            if let Some(m) = ctx.machines.get(machine).cloned() {
                ensure_machine_synthesized(machine, ctx);
                let mut f_inits: Vec<(String, Expr)> = fields
                    .iter()
                    .map(|(k, v)| (k.clone(), lower_compose_expr(v, tape_kinds, ctx)))
                    .collect();
                if !m.states.is_empty() {
                    let init_st = &m.states[0];
                    f_inits.insert(
                        0,
                        (
                            "__state".to_owned(),
                            Expr::QualCall {
                                ns: format!("{machine}__State"),
                                op: init_st.name.clone(),
                                args: None,
                                span: sp,
                            },
                        ),
                    );
                }
                return Expr::StructLit {
                    name: format!("{machine}__Inst"),
                    base: None,
                    fields: f_inits,
                    span: sp,
                };
            }
            expr.clone()
        }
        Expr::IsPat { expr: inner, pat, .. } => {
            if let Expr::Var(v, _) = inner.as_ref()
                && let Some(TapeKind::SubMachine(mname)) = tape_kinds.get(v)
            {
                let st_enum = format!("{mname}__State");
                return Expr::IsPat {
                    expr: Box::new(Expr::Field {
                        base: Box::new(Expr::Var(v.clone(), sp)),
                        field: "__state".to_owned(),
                        span: sp,
                    }),
                    pat: rewrite_state_match_pat(pat, mname, &st_enum),
                    span: sp,
                };
            }
            Expr::IsPat {
                expr: Box::new(lower_compose_expr(inner, tape_kinds, ctx)),
                pat: pat.clone(),
                span: sp,
            }
        }
        Expr::Tuple(a, b, _) => Expr::Tuple(
            Box::new(lower_compose_expr(a, tape_kinds, ctx)),
            Box::new(lower_compose_expr(b, tape_kinds, ctx)),
            sp,
        ),
        Expr::Some(x, _) => Expr::Some(Box::new(lower_compose_expr(x, tape_kinds, ctx)), sp),
        Expr::Ok(x, _) => Expr::Ok(Box::new(lower_compose_expr(x, tape_kinds, ctx)), sp),
        Expr::Err(x, _) => Expr::Err(Box::new(lower_compose_expr(x, tape_kinds, ctx)), sp),
        Expr::Unary { op, expr: x, .. } => Expr::Unary {
            op: *op,
            expr: Box::new(lower_compose_expr(x, tape_kinds, ctx)),
            span: sp,
        },
        Expr::Binary { op, lhs, rhs, .. } => Expr::Binary {
            op: *op,
            lhs: Box::new(lower_compose_expr(lhs, tape_kinds, ctx)),
            rhs: Box::new(lower_compose_expr(rhs, tape_kinds, ctx)),
            span: sp,
        },
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => Expr::If {
            cond: Box::new(lower_compose_expr(cond, tape_kinds, ctx)),
            then_br: Box::new(lower_compose_expr(then_br, tape_kinds, ctx)),
            else_br: Box::new(lower_compose_expr(else_br, tape_kinds, ctx)),
            span: sp,
        },
        Expr::Match {
            scrutinee, arms, ..
        } => Expr::Match {
            scrutinee: Box::new(lower_compose_expr(scrutinee, tape_kinds, ctx)),
            arms: arms
                .iter()
                .map(|(p, b)| (p.clone(), lower_compose_expr(b, tape_kinds, ctx)))
                .collect(),
            span: sp,
        },
        Expr::Let {
            pat, ty, value, body, ..
        } => Expr::Let {
            pat: pat.clone(),
            ty: ty.clone(),
            value: Box::new(lower_compose_expr(value, tape_kinds, ctx)),
            body: Box::new(lower_compose_expr(body, tape_kinds, ctx)),
            span: sp,
        },
        Expr::Call { callee, args, .. } => Expr::Call {
            callee: callee.clone(),
            args: args
                .iter()
                .map(|a| lower_compose_expr(a, tape_kinds, ctx))
                .collect(),
            span: sp,
        },
        Expr::QualCall {
            ns,
            op,
            args: Some(args),
            ..
        } => Expr::QualCall {
            ns: ns.clone(),
            op: op.clone(),
            args: Some(
                args.iter()
                    .map(|a| lower_compose_expr(a, tape_kinds, ctx))
                    .collect(),
            ),
            span: sp,
        },
        Expr::Lambda { params, body, .. } => Expr::Lambda {
            params: params.clone(),
            body: Box::new(lower_compose_expr(body, tape_kinds, ctx)),
            span: sp,
        },
        Expr::StructLit {
            name, base, fields, ..
        } => Expr::StructLit {
            name: name.clone(),
            base: base
                .as_ref()
                .map(|b| Box::new(lower_compose_expr(b, tape_kinds, ctx))),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), lower_compose_expr(v, tape_kinds, ctx)))
                .collect(),
            span: sp,
        },
        Expr::CtorStruct {
            enum_name,
            variant,
            fields,
            ..
        } => Expr::CtorStruct {
            enum_name: enum_name.clone(),
            variant: variant.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), lower_compose_expr(v, tape_kinds, ctx)))
                .collect(),
            span: sp,
        },
        Expr::List(es, _) => Expr::List(
            es.iter()
                .map(|e| lower_compose_expr(e, tape_kinds, ctx))
                .collect(),
            sp,
        ),
        Expr::Field { base, field, .. } => Expr::Field {
            base: Box::new(lower_compose_expr(base, tape_kinds, ctx)),
            field: field.clone(),
            span: sp,
        },
        Expr::Discard(inner, _) => {
            Expr::Discard(Box::new(lower_compose_expr(inner, tape_kinds, ctx)), sp)
        }
        _ => expr.clone(),
    }
}
