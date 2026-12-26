#![forbid(unsafe_code)]
//! Expression, function/law call, and temporal match evaluation for `core_eval`.

use super::grammar::{grammar_highlight, grammar_parse, grammar_parse_str};
use super::machine::{
    eval_init_tapes, init_machine_state, invoke_input_rule, next_machine_step, run_machine_loop,
};
use super::pattern::{Scope, eval_query_clauses, match_into};
use super::stdlib::{apply_binop, checked_int, coerce_type, eval_qual_call};
use super::{
    CallDepthGuard, Env, EvalFlow, StepFlow, Val, World, eval_hook_binds, kayo_int_limbs,
    with_hooks, with_mode,
};
use crate::lang::val::{CtorStructVal, CtorVal, StepVal, StructVal};
use crate::lang::core_ir::{
    BinOp, BitField, Expr, FieldPat, FnDecl, HandleArm, LawBody, LawDecl, Pat, QueryClause,
    StatePat, TypeExpr, UnOp, VarId,
};

use crate::lang::grammar_lr::lex_grammar_source;
use crate::lang::val::ListVal;
use std::collections::BTreeMap;
use std::rc::Rc;
use std::sync::Arc;

#[expect(clippy::too_many_lines, reason = "exhaustive core expression dispatch")]
pub(super) fn eval_expr(expr: &Expr, w: &World<'_>, env: &mut Env) -> EvalFlow {
    if let Some(stop) = w.check_cancel_tick() {
        return stop;
    }
    if let Some(stop) = w.charge_work(1) {
        return stop;
    }
    let _depth_guard = match w.enter_depth() {
        Ok(guard) => guard,
        Err(stop) => return stop,
    };
    match expr {
        Expr::Unit(_) => {
            w.last_node_id.set(None);
            EvalFlow::Ok(Val::Unit)
        }
        Expr::Int(n, _) => {
            w.last_node_id.set(None);
            EvalFlow::Ok(coerce_type(
                &expr.ty().repr().unwrap_or(TypeExpr::Int),
                Val::Z((*n).into()),
            ))
        }
        Expr::BigInt(n, _) => {
            w.last_node_id.set(None);
            if w.budget.is_some() {
                let digits = n.trim_start_matches('-').len();
                if let Some(stop) = w.charge_limbs(digits / 20) {
                    return stop;
                }
            }
            let z: kayo_native_rt::KayoInt = n.parse().expect("validated numeral");
            if let Some(stop) = w.charge_limbs(kayo_int_limbs(&z)) {
                return stop;
            }
            EvalFlow::Ok(coerce_type(
                &expr.ty().repr().unwrap_or(TypeExpr::Int),
                Val::Z(z),
            ))
        }
        Expr::Float(fw, bits, _) => {
            w.last_node_id.set(None);
            EvalFlow::Ok(match fw {
                crate::lang::core_ir::FloatWidth::F32 => {
                    #[expect(
                        clippy::cast_possible_truncation,
                        reason = "F32 bit patterns occupy the low 32 bits"
                    )]
                    let b = *bits as u32;
                    Val::F32(kayo_native_rt::KayoF32::from_bits(b))
                }
                crate::lang::core_ir::FloatWidth::F64 => {
                    Val::F64(kayo_native_rt::KayoF64::from_bits(*bits))
                }
            })
        }
        Expr::Bool(b, _) => {
            w.last_node_id.set(None);
            EvalFlow::Ok(Val::Bool(*b))
        }
        Expr::Str(s, _) => {
            w.last_node_id.set(None);
            if !s.is_empty()
                && let Some(stop) = w.charge_bytes(s.len())
            {
                return stop;
            }
            EvalFlow::Ok(Val::str(s.clone()))
        }
        Expr::Const(n, _) => {
            w.last_node_id.set(None);
            let res = w.resolve_const(n);
            if matches!(res, EvalFlow::Ok(_)) {
                w.last_node_id.set(None);
            }
            res
        }
        Expr::ConstParam { .. } => EvalFlow::Refused("unbound-const-param".into()),
        Expr::Coerce {
            value,
            src,
            result_ty,
            ..
        } => {
            let crate::lang::core_ir::CoreTy::Int(dst) = result_ty else {
                unreachable!("verified integer conversion")
            };
            let target = crate::lang::core_ir::QualTarget::Builtin(
                crate::lang::core_ir::BuiltinOp::IntCast(*src, *dst),
            );
            eval_qual_call_expr(expr, &target, Some(std::slice::from_ref(value.as_ref())), w, env)
        }
        Expr::Var(x, _) => {
            w.last_node_id.set(env.get_node_id(x.id));
            env.read(x.id)
                .map_or_else(|| EvalFlow::Refused("unbound-var".to_owned()), EvalFlow::Ok)
        }
        Expr::Some(e, _) => {
            w.last_node_id.set(None);
            match eval_expr(e, w, env) {
                EvalFlow::Ok(v) => {
                    if let Some(stop) = w.charge_bytes(std::mem::size_of::<Val>()) {
                        return stop;
                    }
                    if let Some(nid) = w.last_node_id.get() {
                        let syn_id = w.alloc_origin_wrapper(nid);
                        w.last_node_id.set(Some(syn_id));
                    }
                    EvalFlow::Ok(Val::Some(Box::new(v)))
                }
                other => other,
            }
        }
        Expr::None(_) => {
            w.last_node_id.set(None);
            EvalFlow::Ok(Val::None)
        }
        Expr::Ok(e, _) => {
            w.last_node_id.set(None);
            match eval_expr(e, w, env) {
                EvalFlow::Ok(v) => {
                    if let Some(stop) = w.charge_bytes(std::mem::size_of::<Val>()) {
                        return stop;
                    }
                    if let Some(nid) = w.last_node_id.get() {
                        let syn_id = w.alloc_origin_wrapper(nid);
                        w.last_node_id.set(Some(syn_id));
                    }
                    EvalFlow::Ok(Val::Ok(Box::new(v)))
                }
                other => other,
            }
        }
        Expr::Err(e, _) => {
            w.last_node_id.set(None);
            match eval_expr(e, w, env) {
                EvalFlow::Ok(v) => {
                    if let Some(stop) = w.charge_bytes(std::mem::size_of::<Val>()) {
                        return stop;
                    }
                    let origin = w
                        .last_node_id.get()
                        .or_else(|| w.origin_stack.borrow().last().copied());
                    if let Some(nid) = origin {
                        let syn_id = w.alloc_origin_wrapper(nid);
                        w.last_node_id.set(Some(syn_id));
                    } else {
                        w.last_node_id.set(None);
                    }
                    EvalFlow::Ok(Val::Err(Box::new(v)))
                }
                other => other,
            }
        }
        Expr::Tuple(a, b, _) => eval_tuple(a, b, w, env),
        Expr::Quantifier {
            universal: true,
            var,
            list_id,
            pred,
            ..
        } => eval_quantifier(true, var, list_id, pred, w, env),
        Expr::Quantifier {
            universal: false,
            var,
            list_id,
            pred,
            ..
        } => eval_quantifier(false, var, list_id, pred, w, env),
        Expr::MachineInit {
            machine,
            fields,
            hook_binds,
            ..
        } => eval_machine_init(machine, fields, hook_binds, w, env),
        Expr::MachineRun {
            machine,
            fields,
            handle_arms,
            hook_binds,
            ..
        } => eval_machine_run(machine, fields, handle_arms, hook_binds, w, env),
        Expr::MethodCall {
            base, method, args, ..
        } => eval_method_call(base, method, args, w, env),
        Expr::ListFold {
            list,
            init,
            acc_var,
            elem_var,
            body,
            ..
        } => eval_list_fold(list, init, acc_var, elem_var, body, w, env),
        Expr::Assert { cond, rest, .. } => eval_assert(cond, rest.as_deref(), w, env),
        Expr::QualCall {
            target,
            args,
            ..
        } => eval_qual_call_expr(expr, target, args.as_deref(), w, env),
        Expr::CtorStruct {
            enum_name,
            variant,
            fields,
            ..
        } => eval_ctor_struct(enum_name, variant, fields, w, env),
        Expr::StructLit {
            name, base, fields, ..
        } => eval_struct_lit(name, base.as_deref(), fields, w, env),
        Expr::List(es, _) => eval_list_lit(es, w, env),
        Expr::ListCons { head, tail, .. } => eval_list_cons(head, tail, w, env),
        Expr::Field { base, field, .. } => eval_field(base, field, w, env),
        Expr::Try(e, _, _) => eval_try(e, w, env),
        Expr::Let {
            pat,
            ty,
            value,
            body,
            ..
        } => eval_let(pat, ty.as_deref(), value, body, w, env),
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => match eval_expr(cond, w, env) {
            EvalFlow::Ok(Val::Bool(true)) => {
                if let Some(rc) = &w.rich_cov {
                    rc.borrow_mut().record_if_branch(expr, true);
                }
                w.last_node_id.set(None);
                eval_expr(then_br, w, env)
            }
            EvalFlow::Ok(Val::Bool(false)) => {
                if let Some(rc) = &w.rich_cov {
                    rc.borrow_mut().record_if_branch(expr, false);
                }
                w.last_node_id.set(None);
                eval_expr(else_br, w, env)
            }
            EvalFlow::Ok(_) => EvalFlow::Refused("if-non-bool".to_owned()),
            other => other,
        },
        Expr::Match {
            scrutinee, arms, ..
        } => eval_match(expr, scrutinee, arms, w, env),
        Expr::TemporalMatch {
            trace,
            s1,
            mid,
            s2,
            clauses,
            then_br,
            else_br,
            ..
        } => eval_temporal_match(trace, s1, mid, s2, clauses, then_br, else_br, w, env),
        Expr::Call {
            target,
            callee,
            args,
            ..
        } => eval_call_expr(target, callee, args, w, env),
        Expr::Unary { op, expr, .. } => {
            let out = match (op, eval_expr(expr, w, env)) {
                (UnOp::Not, EvalFlow::Ok(Val::Bool(b))) => EvalFlow::Ok(Val::Bool(!b)),
                (UnOp::Not, EvalFlow::Ok(_)) => EvalFlow::Refused("not-non-bool".to_owned()),
                (UnOp::Neg, EvalFlow::Ok(Val::Z(n))) => EvalFlow::Ok(Val::Z(-n)),
                (UnOp::Neg, EvalFlow::Ok(Val::F32(x))) => EvalFlow::Ok(Val::F32(x.ieee_neg())),
                (UnOp::Neg, EvalFlow::Ok(Val::F64(x))) => EvalFlow::Ok(Val::F64(x.ieee_neg())),
                (UnOp::Neg, EvalFlow::Ok(Val::Int(width, n))) => n.checked_neg().map_or_else(
                    || EvalFlow::Refused("int-overflow".to_owned()),
                    |v| checked_int(width, v),
                ),
                (UnOp::Neg, EvalFlow::Ok(_)) => EvalFlow::Refused("neg-non-int".to_owned()),
                (_, other) => return other,
            };
            if matches!(out, EvalFlow::Ok(_)) {
                w.last_node_id.set(None);
            }
            out
        }
        Expr::Binary { op, lhs, rhs, .. } => eval_binary(expr, *op, lhs, rhs, w, env),
        Expr::IsPat { expr, pat, .. } => match eval_expr(expr, w, env) {
            EvalFlow::Ok(v) => {
                w.last_node_id.set(None);
                EvalFlow::Ok(Val::Bool(match_into(
                    pat,
                    &v,
                    &mut Env::new(),
                    Scope::All,
                    None,
                    None,
                )))
            }
            other => other,
        },
    }
}

pub(super) fn eval_tuple(a: &Expr, b: &Expr, w: &World<'_>, env: &mut Env) -> EvalFlow {
    w.last_node_id.set(None);
    let v1 = match eval_expr(a, w, env) {
        EvalFlow::Ok(v) => v,
        other => return other,
    };
    let n1 = w.last_node_id.get();
    w.last_node_id.set(None);
    let v2 = match eval_expr(b, w, env) {
        EvalFlow::Ok(v) => v,
        other => return other,
    };
    let n2 = w.last_node_id.get();
    if let Some(stop) = w.charge_bytes(2 * std::mem::size_of::<Val>()) {
        return stop;
    }
    if n1.is_some() || n2.is_some() {
        let span = w.merged_span([n1, n2].into_iter().flatten());
        let syn_id = w.alloc_cst_node(crate::lang::cst::CstSpanNode::new(
            span,
            vec![n1.unwrap_or(0), n2.unwrap_or(0)],
            BTreeMap::new(),
        ));
        w.last_node_id.set(Some(syn_id));
    } else {
        w.last_node_id.set(None);
    }
    EvalFlow::Ok(Val::Tuple(Box::new(v1), Box::new(v2)))
}

/// Value of the list a `forall`/`exists` quantifies over: a local binding, else a top-level `const`.
///
/// Shared by expression quantifiers and temporal `requires forall` clauses.
pub(super) fn resolve_quantified_list(list_id: &VarId, w: &World<'_>, env: &Env) -> EvalFlow {
    if let Some(v) = env.get(list_id.id) {
        EvalFlow::Ok(v.clone())
    } else if w.const_index.contains_key(&list_id.name_hint) {
        w.resolve_const(&list_id.name_hint)
    } else {
        EvalFlow::Refused(format!("unbound-var:{}", list_id.name_hint))
    }
}

pub(super) fn eval_quantifier(
    is_forall: bool,
    var: &VarId,
    list_id: &VarId,
    pred: &Expr,
    w: &World<'_>,
    env: &mut Env,
) -> EvalFlow {
    let list_v = match resolve_quantified_list(list_id, w, env) {
        EvalFlow::Ok(v) => v,
        other => return other,
    };
    let Val::List(elems) = list_v else {
        let code = if is_forall {
            "forall-non-list"
        } else {
            "exists-non-list"
        };
        return EvalFlow::Refused(code.to_owned());
    };
    let elem_nids: Vec<Option<u64>> = env
        .get_node_id(list_id.id)
        .and_then(|nid| {
            w.cst_nodes.borrow().get(&nid).map(|n| {
                n.child_slice()
                    .iter()
                    .map(|&id| (id != 0).then_some(id))
                    .collect()
            })
        })
        .unwrap_or_default();
    for (idx, el) in elems.iter().enumerate() {
        let el_nid = elem_nids.get(idx).copied().flatten();
        w.last_node_id.set(None);
        let res = env.scoped(|env| {
            env.insert_with_node(var.id, el.clone(), el_nid);
            eval_expr(pred, w, env)
        });
        match res {
            EvalFlow::Ok(Val::Bool(b)) if b != is_forall => {
                w.last_node_id.set(None);
                return EvalFlow::Ok(Val::Bool(b));
            }
            EvalFlow::Ok(Val::Bool(_)) => {}
            EvalFlow::Ok(_) => {
                let code = if is_forall {
                    "forall-non-bool"
                } else {
                    "exists-non-bool"
                };
                return EvalFlow::Refused(code.to_owned());
            }
            other => return other,
        }
    }
    w.last_node_id.set(None);
    EvalFlow::Ok(Val::Bool(is_forall))
}

pub(super) fn eval_machine_init(
    machine: &str,
    fields: &[(String, Expr)],
    hook_binds: &[crate::lang::core_ir::HookBind],
    w: &World<'_>,
    env: &mut Env,
) -> EvalFlow {
    if w.mode != 2 {
        return EvalFlow::Refused("machine-run-in-world1".to_owned());
    }
    let Some(&m) = w.machines.get(machine) else {
        return EvalFlow::Refused("unknown-machine".to_owned());
    };
    let extra = match eval_hook_binds(hook_binds, w, env) {
        Ok(h) => h,
        Err(flow) => return flow,
    };
    let w2 = with_hooks(w, extra);
    let init_tapes = match eval_init_tapes(fields, m, &w2, env) {
        Ok(t) => t,
        Err(flow) => return flow,
    };
    let init_st = init_machine_state(m, &w.program.machines);
    w.last_node_id.set(None);
    EvalFlow::Ok(Val::List(
        vec![Val::step(StepVal {
            machine: m.name.clone(),
            tapes: init_tapes,
            state: init_st,
            event: Val::None,
        })]
        .into(),
    ))
}

pub(super) fn eval_machine_run_last(
    machine: &str,
    fields: &[(String, Expr)],
    handle_arms: &[HandleArm],
    hook_binds: &[crate::lang::core_ir::HookBind],
    w: &World<'_>,
    env: &mut Env,
) -> EvalFlow {
    if w.mode != 2 {
        return EvalFlow::Refused("machine-run-in-world1".to_owned());
    }
    let Some(&m) = w.machines.get(machine) else {
        return EvalFlow::Refused("unknown-machine".to_owned());
    };
    let extra = match eval_hook_binds(hook_binds, w, env) {
        Ok(h) => h,
        Err(flow) => return flow,
    };
    let w2 = with_hooks(w, extra);
    let mut tapes = match eval_init_tapes(fields, m, &w2, env) {
        Ok(t) => t,
        Err(flow) => return flow,
    };
    let mut cur_st = init_machine_state(m, &w.program.machines);
    let mut last_event = Val::None;
    let rule_world = with_mode(&w2, 1);
    let mut prev_rule_id: Option<u32> = None;
    let mut taken: u64 = 0;
    loop {
        if let Some(stop) = w.check_cancel_tick() {
            return stop;
        }
        if let Some(stop) = w2.charge_work(1) {
            return stop;
        }
        let step = match next_machine_step(m, &tapes, &cur_st, handle_arms, env, &rule_world, &w2) {
            Ok(Some(step)) => step,
            Ok(None) => break,
            Err(flow) => return flow,
        };
        if taken == w.limits.machine_steps {
            return EvalFlow::Incomplete(w.limits.fuel_exhausted_reason());
        }
        taken += 1;
        if let Some(cur_rid) = step.fired_rule_id {
            if let (Some(prev_rid), Some(rc)) = (prev_rule_id, &w2.rich_cov) {
                rc.borrow_mut().record_rule_window(prev_rid, cur_rid);
            }
            prev_rule_id = Some(cur_rid);
        }
        tapes = step.tapes;
        cur_st = step.state;
        last_event = step.event;
    }
    w.last_node_id.set(None);
    EvalFlow::Ok(Val::step(StepVal {
        machine: m.name.clone(),
        tapes,
        state: cur_st,
        event: last_event,
    }))
}

pub(super) fn eval_machine_run(
    machine: &str,
    fields: &[(String, Expr)],
    handle_arms: &[HandleArm],
    hook_binds: &[crate::lang::core_ir::HookBind],
    w: &World<'_>,
    env: &mut Env,
) -> EvalFlow {
    if w.mode != 2 {
        return EvalFlow::Refused("machine-run-in-world1".to_owned());
    }
    let Some(&m) = w.machines.get(machine) else {
        return EvalFlow::Refused("unknown-machine".to_owned());
    };
    let extra = match eval_hook_binds(hook_binds, w, env) {
        Ok(h) => h,
        Err(flow) => return flow,
    };
    let w2 = with_hooks(w, extra);
    let init_tapes = match eval_init_tapes(fields, m, &w2, env) {
        Ok(t) => t,
        Err(flow) => return flow,
    };
    let init_st = init_machine_state(m, &w.program.machines);
    let trace = ListVal::from(vec![Val::step(StepVal {
        machine: m.name.clone(),
        tapes: init_tapes.clone(),
        state: init_st.clone(),
        event: Val::None,
    })]);
    let res = run_machine_loop(m, init_tapes, init_st, handle_arms, env, trace, &w2);
    w.last_node_id.set(None);
    res
}

pub(super) fn eval_method_call(
    base: &Expr,
    method: &str,
    args: &[Expr],
    w: &World<'_>,
    env: &mut Env,
) -> EvalFlow {
    if w.mode != 2 {
        return EvalFlow::Refused("machine-run-in-world1".to_owned());
    }
    let base_v = match eval_expr(base, w, env) {
        EvalFlow::Ok(v) => v,
        other => return other,
    };
    let mut arg_vals = Vec::with_capacity(args.len());
    for a in args {
        match eval_expr(a, w, env) {
            EvalFlow::Ok(v) => arg_vals.push(v),
            other => return other,
        }
    }
    let Val::List(mut trace) = base_v else {
        return EvalFlow::Refused("invalid-trace-method".to_owned());
    };
    let Some(Val::Step(last)) = trace.last().cloned() else {
        return EvalFlow::Refused("invalid-trace-method".to_owned());
    };
    let StepVal { machine, tapes, state, .. } = &*last;
    let Some(&m) = w.machines.get(machine) else {
        return EvalFlow::Refused("unknown-machine".to_owned());
    };
    if method == "resume" && arg_vals.is_empty() {
        let res = run_machine_loop(m, tapes.clone(), state.clone(), &[], env, trace, w);
        w.last_node_id.set(None);
        return res;
    }
    match invoke_input_rule(m, method, arg_vals, tapes, state, w) {
        StepFlow::Stepped(step) => {
            trace.push(Val::step(StepVal {
                machine: m.name.clone(),
                tapes: step.tapes,
                state: step.state,
                event: step.event,
            }));
            w.last_node_id.set(None);
            EvalFlow::Ok(Val::List(trace))
        }
        StepFlow::Stuck => EvalFlow::Refused("input-rule-not-enabled".to_owned()),
        StepFlow::Refused(r) => EvalFlow::Refused(r),
        StepFlow::Incomplete(r) => EvalFlow::Incomplete(r),
        StepFlow::SoundnessFault(r) => EvalFlow::SoundnessFault(r),
    }
}

pub(super) fn eval_list_fold(
    list: &Expr,
    init: &Expr,
    acc_var: &VarId,
    elem_var: &VarId,
    body: &Expr,
    w: &World<'_>,
    env: &mut Env,
) -> EvalFlow {
    w.last_node_id.set(None);
    let list_v = match eval_expr(list, w, env) {
        EvalFlow::Ok(v) => v,
        other => return other,
    };
    let list_nid = w.last_node_id.get();
    let Val::List(elems) = list_v else {
        return EvalFlow::Refused("fold-non-list".to_owned());
    };
    let elem_nids: Vec<Option<u64>> = list_nid
        .and_then(|nid| {
            w.cst_nodes.borrow().get(&nid).map(|n| {
                n.child_slice()
                    .iter()
                    .map(|&id| (id != 0).then_some(id))
                    .collect()
            })
        })
        .unwrap_or_default();
    w.last_node_id.set(None);
    let mut acc = match eval_expr(init, w, env) {
        EvalFlow::Ok(v) => v,
        other => return other,
    };
    let mut acc_nid = w.last_node_id.get();
    for (idx, el) in elems.iter().enumerate() {
        if let Some(stop) = charge_call_fuel(w) {
            return stop;
        }
        let el_nid = elem_nids.get(idx).copied().flatten();
        w.last_node_id.set(None);
        let res = env.scoped(|env| {
            env.insert_with_node(acc_var.id, acc, acc_nid);
            env.insert_with_node(elem_var.id, el.clone(), el_nid);
            eval_expr(body, w, env)
        });
        acc = match res {
            EvalFlow::Ok(v) => v,
            other => return other,
        };
        acc_nid = w.last_node_id.get();
    }
    w.last_node_id.set(acc_nid);
    EvalFlow::Ok(acc)
}

pub(super) fn eval_assert(cond: &Expr, rest: Option<&Expr>, w: &World<'_>, env: &mut Env) -> EvalFlow {
    match eval_expr(cond, w, env) {
        EvalFlow::Ok(Val::Bool(true)) => {
            w.last_node_id.set(None);
            rest.map_or(EvalFlow::Ok(Val::Unit), |r| eval_expr(r, w, env))
        }
        EvalFlow::Ok(Val::Bool(false)) => EvalFlow::Refused("assertion-failed".to_owned()),
        EvalFlow::Ok(_) => EvalFlow::Refused("assert-non-bool".to_owned()),
        other => other,
    }
}

/// The guarded primitive that `expr` applies, when coverage records it.
fn covered_prim(expr: &Expr, w: &World<'_>) -> Option<crate::lang::coverage::PrimOp> {
    w.rich_cov.as_ref()?.borrow().prim_at(expr)
}

/// Records the `ok` or `trap` outcome of the guarded primitive `expr` and returns its result `out`.
///
/// `decided` is [`PrimOp::operands_trap`](crate::lang::coverage::PrimOp::operands_trap).
fn record_prim_outcome(
    expr: &Expr,
    prim: crate::lang::coverage::PrimOp,
    decided: Option<bool>,
    out: EvalFlow,
    w: &World<'_>,
) -> EvalFlow {
    let trap = decided.unwrap_or_else(|| prim.result_traps(&out));
    if let Some(rc) = &w.rich_cov {
        rc.borrow_mut().record_prim(expr, trap);
    }
    out
}

pub(super) fn eval_qual_call_expr(
    expr: &Expr,
    target: &crate::lang::core_ir::QualTarget,
    args: Option<&[Expr]>,
    w: &World<'_>,
    env: &mut Env,
) -> EvalFlow {
    let Some(arg_exprs) = args else {
        w.last_node_id.set(None);
        return match target {
            crate::lang::core_ir::QualTarget::Ctor {
                enum_name, variant, ..
            } => EvalFlow::Ok(Val::ctor(enum_name.clone(), variant.clone(), Vec::new())),
            crate::lang::core_ir::QualTarget::Builtin(_)
            | crate::lang::core_ir::QualTarget::Hook { .. } => {
                EvalFlow::Refused("unknown-qual-call".to_owned())
            }
        };
    };
    let mut vals = Vec::with_capacity(arg_exprs.len());
    let mut arg_nids = Vec::with_capacity(arg_exprs.len());
    for a in arg_exprs {
        w.last_node_id.set(None);
        match eval_expr(a, w, env) {
            EvalFlow::Ok(v) => {
                vals.push(v);
                arg_nids.push(w.last_node_id.get());
            }
            other => return other,
        }
    }
    let out = if let Some(prim) = covered_prim(expr, w) {
        let decided = prim.operands_trap(&vals);
        record_prim_outcome(expr, prim, decided, eval_qual_call(target, vals, w), w)
    } else {
        eval_qual_call(target, vals, w)
    };
    if matches!(out, EvalFlow::Ok(_)) {
        if matches!(target, crate::lang::core_ir::QualTarget::Ctor { .. })
            && arg_nids.iter().any(Option::is_some)
        {
            let children: Vec<u64> = arg_nids.into_iter().map(|n| n.unwrap_or(0)).collect();
            let span = w.merged_span(children.iter().copied());
            let syn_id = w.alloc_cst_node(crate::lang::cst::CstSpanNode::new(
                span,
                children,
                BTreeMap::new(),
            ));
            w.last_node_id.set(Some(syn_id));
        } else {
            w.last_node_id.set(None);
        }
    }
    out
}

pub(super) fn eval_ctor_struct(
    enum_name: &str,
    variant: &str,
    fields: &[(String, Expr)],
    w: &World<'_>,
    env: &mut Env,
) -> EvalFlow {
    if !fields.is_empty()
        && let Some(stop) =
            w.charge_bytes(fields.len().saturating_mul(std::mem::size_of::<Val>()))
    {
        return stop;
    }
    let decl_fields = w
        .program
        .enums
        .iter()
        .find(|e| e.name == enum_name)
        .and_then(|e| e.variants.iter().find(|v| v.name == variant))
        .and_then(|v| match &v.kind {
            crate::lang::core_ir::VariantKind::Struct(fs) => Some(fs.as_slice()),
            _ => None,
        });
    let mut map = BTreeMap::new();
    let mut field_nids = BTreeMap::new();
    for (k, e) in fields {
        w.last_node_id.set(None);
        match eval_expr(e, w, env) {
            EvalFlow::Ok(v) => {
                if let Some(nid) = w.last_node_id.get() {
                    field_nids.insert(k.clone(), nid);
                }
                let decl = decl_fields.and_then(|fs| fs.iter().find(|f| f.name == *k));
                let v = match decl {
                    Some(f) => match w.coerce_and_check(&f.ty, v, || format!("field `{k}` of `{enum_name}::{variant}`")) {
                        Ok(v) => v,
                        Err(fault) => return fault.into(),
                    },
                    None => v,
                };
                map.insert(k.clone(), v);
            }
            other => return other,
        }
    }
    if field_nids.is_empty() {
        w.last_node_id.set(None);
    } else {
        let span = w.merged_span(field_nids.values().copied());
        let syn_id = w.alloc_cst_node(crate::lang::cst::CstSpanNode::new(
            span,
            Vec::new(),
            field_nids,
        ));
        w.last_node_id.set(Some(syn_id));
    }
    EvalFlow::Ok(Val::ctor_struct(
        enum_name,
        variant,
        map,
    ))
}

pub(super) fn eval_struct_lit(
    name: &str,
    base: Option<&Expr>,
    fields: &[(String, Expr)],
    w: &World<'_>,
    env: &mut Env,
) -> EvalFlow {
    let decl_fields = w
        .program
        .structs
        .iter()
        .find(|s| s.name == name)
        .map(|s| s.fields.as_slice());
    let mut field_nids = BTreeMap::new();
    let mut map = if let Some(b) = base {
        w.last_node_id.set(None);
        match eval_expr(b, w, env) {
            EvalFlow::Ok(Val::Struct(sv)) => {
                if Arc::strong_count(&sv) > 1
                    && let Some(stop) = w.charge_bytes(
                        sv.fields.len().saturating_mul(std::mem::size_of::<Val>()),
                    )
                {
                    return stop;
                }
                if let Some(base_nid) = w.last_node_id.get()
                    && let Some(node) = w.cst_nodes.borrow().get(&base_nid)
                {
                    field_nids.clone_from(&node.fields);
                }
                Arc::unwrap_or_clone(sv).fields
            }
            EvalFlow::Ok(_) => return EvalFlow::Refused("update-non-struct".to_owned()),
            other => return other,
        }
    } else {
        BTreeMap::new()
    };
    if !fields.is_empty()
        && let Some(stop) =
            w.charge_bytes(fields.len().saturating_mul(std::mem::size_of::<Val>()))
    {
        return stop;
    }
    for (k, e) in fields {
        w.last_node_id.set(None);
        match eval_expr(e, w, env) {
            EvalFlow::Ok(v) => {
                if let Some(nid) = w.last_node_id.get() {
                    field_nids.insert(k.clone(), nid);
                } else {
                    field_nids.remove(k);
                }
                let decl = decl_fields.and_then(|fs| fs.iter().find(|f| f.name == *k));
                let v = match decl {
                    Some(f) => match w.coerce_and_check(&f.ty, v, || format!("field `{k}` of `{name}`")) {
                        Ok(v) => v,
                        Err(fault) => return fault.into(),
                    },
                    None => v,
                };
                map.insert(k.clone(), v);
            }
            other => return other,
        }
    }
    if field_nids.is_empty() {
        w.last_node_id.set(None);
    } else {
        let span = w.merged_span(field_nids.values().copied());
        let syn_id = w.alloc_cst_node(crate::lang::cst::CstSpanNode::new(
            span,
            Vec::new(),
            field_nids,
        ));
        w.last_node_id.set(Some(syn_id));
    }
    EvalFlow::Ok(Val::structure(name, map))
}

pub(super) fn eval_list_lit(es: &[Expr], w: &World<'_>, env: &mut Env) -> EvalFlow {
    if !es.is_empty()
        && let Some(stop) = w.charge_bytes(es.len().saturating_mul(std::mem::size_of::<Val>()))
    {
        return stop;
    }
    let mut out = Vec::with_capacity(es.len());
    let mut nids = Vec::with_capacity(es.len());
    let mut has_origin = false;
    for e in es {
        w.last_node_id.set(None);
        match eval_expr(e, w, env) {
            EvalFlow::Ok(v) => {
                let nid = w.last_node_id.get();
                if nid.is_some() {
                    has_origin = true;
                }
                out.push(v);
                nids.push(nid);
            }
            other => return other,
        }
    }
    if has_origin {
        let children: Vec<u64> = nids.into_iter().map(|n| n.unwrap_or(0)).collect();
        let span = w.merged_span(children.iter().copied());
        let syn_id = w.alloc_cst_node(crate::lang::cst::CstSpanNode::new(
            span,
            children,
            BTreeMap::new(),
        ));
        w.last_node_id.set(Some(syn_id));
    } else {
        w.last_node_id.set(None);
    }
    EvalFlow::Ok(Val::List(out.into()))
}

pub(super) fn eval_list_cons(head: &Expr, tail: &Expr, w: &World<'_>, env: &mut Env) -> EvalFlow {
    w.last_node_id.set(None);
    let h = match eval_expr(head, w, env) {
        EvalFlow::Ok(v) => v,
        other => return other,
    };
    let h_nid = w.last_node_id.get();
    w.last_node_id.set(None);
    match eval_expr(tail, w, env) {
        EvalFlow::Ok(Val::List(tl)) => {
            let t_nid = w.last_node_id.get();
            let tl_len = tl.len();
            if let Some(stop) = w.charge_bytes(
                tl_len
                    .saturating_add(1)
                    .saturating_mul(std::mem::size_of::<Val>()),
            ) {
                return stop;
            }
            let tl_children: Option<(std::sync::Arc<[u64]>, usize)> = t_nid.and_then(|id| {
                let nodes = w.cst_nodes.borrow();
                let n = nodes.get(&id)?;
                let sl = n.child_slice();
                sl.iter()
                    .any(|&cid| cid != 0)
                    .then(|| (std::sync::Arc::clone(&n.children), n.children_offset))
            });
            if h_nid.is_some() || tl_children.is_some() {
                let mut children = Vec::with_capacity(1 + tl_len);
                children.push(h_nid.unwrap_or(0));
                if let Some((arc, off)) = tl_children {
                    children.extend_from_slice(arc.get(off..).unwrap_or_default());
                }
                children.resize(1 + tl_len, 0);
                let span = w.merged_span(children.iter().copied());
                let syn_id = w.alloc_cst_node(crate::lang::cst::CstSpanNode::new(
                    span,
                    children,
                    BTreeMap::new(),
                ));
                w.last_node_id.set(Some(syn_id));
            } else {
                w.last_node_id.set(None);
            }
            let mut out = tl.into_vec();
            out.insert(0, h);
            EvalFlow::Ok(Val::List(out.into()))
        }
        EvalFlow::Ok(_) => EvalFlow::Refused("cons-tail-not-list".to_owned()),
        other => other,
    }
}

/// The value and CST node of a `Field` chain rooted at a local variable, borrowed from `env`.
///
/// `None` when `expr` has another shape or a projection fails;
/// the caller then evaluates `expr` normally, which reports the refusal.
fn borrow_chain<'e>(expr: &Expr, w: &World<'_>, env: &'e Env) -> Option<(&'e Val, Option<u64>)> {
    match expr {
        Expr::Var(x, _) => Some((env.get(x.id)?, env.get_node_id(x.id))),
        Expr::Field { base, field, .. } => {
            let (v, nid) = borrow_chain(base, w, env)?;
            borrow_field(v, nid, field, w)
        }
        _ => None,
    }
}

/// Borrowing counterpart of the projections in [`eval_field`] that need no new value.
fn borrow_field<'e>(
    base: &'e Val,
    base_nid: Option<u64>,
    field: &str,
    w: &World<'_>,
) -> Option<(&'e Val, Option<u64>)> {
    match (base, field) {
        (Val::Tuple(a, _), "0") => Some((&**a, w.child_node_id(base_nid, 0))),
        (Val::Tuple(_, b), "1") => Some((&**b, w.child_node_id(base_nid, 1))),
        (Val::Struct(sv), _) => {
            let StructVal { name, fields: m } = &**sv;
            let nid = if name == "Cst" && field == "ast" {
                base_nid
            } else {
                w.field_node_id(base_nid, field)
            };
            Some((m.get(field)?, nid))
        }
        (Val::CtorStruct(csv), _) => {
            let m = &csv.fields;
            Some((m.get(field)?, w.field_node_id(base_nid, field)))
        }
        (Val::Step(step), "state") => Some((&step.state, None)),
        (Val::Step(step), "event") => Some((&step.event, None)),
        (Val::List(vs), "last") => {
            Some((vs.last()?, w.child_node_id(base_nid, vs.len() - 1)))
        }
        (Val::List(vs), "first") => Some((vs.first()?, w.child_node_id(base_nid, 0))),
        _ => None,
    }
}

pub(super) fn eval_field(base: &Expr, field: &str, w: &World<'_>, env: &mut Env) -> EvalFlow {
    if field == "last"
        && let Expr::MachineRun {
            machine,
            fields,
            handle_arms,
            hook_binds,
            ..
        } = base
    {
        return eval_machine_run_last(machine, fields, handle_arms, hook_binds, w, env);
    }
    if let Some((base_v, base_nid)) = borrow_chain(base, w, env)
        && let Some((v, nid)) = borrow_field(base_v, base_nid, field, w)
    {
        w.last_node_id.set(nid);
        return EvalFlow::Ok(v.clone());
    }
    w.last_node_id.set(None);
    let base_res = eval_expr(base, w, env);
    let base_nid = w.last_node_id.get();
    match base_res {
        EvalFlow::Ok(Val::Tuple(a, _)) if field == "0" => {
            w.last_node_id.set(w.child_node_id(base_nid, 0));
            EvalFlow::Ok(*a)
        }
        EvalFlow::Ok(Val::Tuple(_, b)) if field == "1" => {
            w.last_node_id.set(w.child_node_id(base_nid, 1));
            EvalFlow::Ok(*b)
        }
        EvalFlow::Ok(Val::Struct(sv)) => {
            let StructVal { name: sn, fields: m } = &*sv;
            if sn == "Cst" && field == "ast" {
                w.last_node_id.set(base_nid);
            } else {
                w.last_node_id.set(w.field_node_id(base_nid, field));
            }
            m.get(field).cloned().map_or_else(
                || EvalFlow::Refused("missing-field".to_owned()),
                EvalFlow::Ok,
            )
        }
        EvalFlow::Ok(Val::CtorStruct(csv)) => {
            let m = &csv.fields;
            w.last_node_id.set(w.field_node_id(base_nid, field));
            m.get(field).cloned().map_or_else(
                || EvalFlow::Refused("missing-field".to_owned()),
                EvalFlow::Ok,
            )
        }
        EvalFlow::Ok(Val::Step(step)) => {
            w.last_node_id.set(None);
            match field {
                "tapes" => EvalFlow::Ok(Val::structure("Tapes", step.tapes.clone())),
                "state" => EvalFlow::Ok(step.state.clone()),
                "event" => EvalFlow::Ok(step.event.clone()),
                _ => EvalFlow::Refused("missing-field".to_owned()),
            }
        }
        EvalFlow::Ok(Val::List(vs)) if field == "last" && !vs.is_empty() => {
            w.last_node_id.set(w.child_node_id(base_nid, vs.len() - 1));
            EvalFlow::Ok(vs[vs.len() - 1].clone())
        }
        EvalFlow::Ok(Val::List(vs)) if field == "first" && !vs.is_empty() => {
            w.last_node_id.set(w.child_node_id(base_nid, 0));
            EvalFlow::Ok(vs[0].clone())
        }
        EvalFlow::Ok(_) => {
            w.last_node_id.set(None);
            EvalFlow::Refused("missing-field".to_owned())
        }
        other => other,
    }
}

pub(super) fn eval_try(e: &Expr, w: &World<'_>, env: &mut Env) -> EvalFlow {
    w.last_node_id.set(None);
    match eval_expr(e, w, env) {
        EvalFlow::Ok(Val::Some(v)) => {
            let child = w.child_node_id(w.last_node_id.get(), 0);
            w.last_node_id.set(child);
            EvalFlow::Ok(*v)
        }
        EvalFlow::Ok(Val::None) => {
            w.last_node_id.set(None);
            EvalFlow::PropNone
        }
        EvalFlow::Ok(Val::Ok(v)) => {
            if w.mode == 1 {
                EvalFlow::Refused("result-try-in-rule".to_owned())
            } else {
                let child = w.child_node_id(w.last_node_id.get(), 0);
                w.last_node_id.set(child);
                EvalFlow::Ok(*v)
            }
        }
        EvalFlow::Ok(Val::Err(err_v)) => {
            if w.mode == 1 {
                EvalFlow::Refused("result-try-in-rule".to_owned())
            } else {
                if w.last_node_id.get().is_none()
                    && let Some(stack_nid) = w.origin_stack.borrow().last().copied()
                {
                    let syn_id = w.alloc_origin_wrapper(stack_nid);
                    w.last_node_id.set(Some(syn_id));
                }
                EvalFlow::PropErr(*err_v)
            }
        }
        EvalFlow::Ok(_) => EvalFlow::Refused("try-non-option-result".to_owned()),
        other => other,
    }
}

pub(super) fn eval_let(
    first_pat: &Pat,
    first_ty: Option<&TypeExpr>,
    first_val: &Expr,
    first_body: &Expr,
    w: &World<'_>,
    env: &mut Env,
) -> EvalFlow {
    env.scoped(|env| {
        let mut pat = first_pat;
        let mut ty = first_ty;
        let mut val_expr = first_val;
        let mut body = first_body;
        loop {
            w.last_node_id.set(None);
            let raw_v = match eval_expr(val_expr, w, env) {
                EvalFlow::Ok(v) => v,
                other => return other,
            };
            let nid = w.last_node_id.get();
            let v = match w.coerce_let(ty, raw_v) {
                Ok(v) => v,
                Err(fault) => return fault.into(),
            };
            let scope = Scope::fresh(env);
            if !match_into(pat, &v, env, scope, nid, Some(w)) {
                return EvalFlow::Refused("let-pattern-mismatch".to_owned());
            }
            if let Expr::Let {
                pat: next_pat,
                ty: next_ty,
                value: next_val,
                body: next_body,
                ..
            } = body
            {
                pat = next_pat;
                ty = next_ty.as_deref();
                val_expr = next_val;
                body = next_body;
            } else {
                w.last_node_id.set(None);
                return eval_expr(body, w, env);
            }
        }
    })
}

pub(super) fn eval_match(
    match_expr: &Expr,
    scrutinee: &Expr,
    arms: &[(Pat, Expr)],
    w: &World<'_>,
    env: &mut Env,
) -> EvalFlow {
    w.last_node_id.set(None);
    let v = match eval_expr(scrutinee, w, env) {
        EvalFlow::Ok(v) => v,
        other => return other,
    };
    let nid = w.last_node_id.get();
    for (arm_idx, (p, b)) in arms.iter().enumerate() {
        let m = env.mark();
        let scope = Scope::fresh(env);
        if match_into(p, &v, env, scope, nid, Some(w)) {
            if let Some(rc) = &w.rich_cov {
                rc.borrow_mut().record_match_arm(match_expr, arm_idx);
            }
            w.last_node_id.set(None);
            let res = eval_expr(b, w, env);
            env.undo_to(m);
            return res;
        }
    }
    EvalFlow::Refused("non-exhaustive-match".to_owned())
}

#[expect(clippy::too_many_arguments, reason = "temporal match AST fields")]
pub(super) fn eval_temporal_match(
    trace: &Expr,
    s1: &VarId,
    mid: &VarId,
    s2: &VarId,
    clauses: &[QueryClause],
    then_br: &Expr,
    else_br: &Expr,
    w: &World<'_>,
    env: &mut Env,
) -> EvalFlow {
    let tv = match eval_expr(trace, w, env) {
        EvalFlow::Ok(v) => v,
        other => return other,
    };
    let Val::List(steps) = tv else {
        return EvalFlow::Refused("temporal-match-non-list".to_owned());
    };
    for i in 0..steps.len() {
        for j in (i + 1)..steps.len() {
            if let Some(stop) = w.charge_work(1) {
                return stop;
            }
            let found = env.scoped(|env| {
                env.insert(s1.id, steps[i].clone());
                env.insert(mid.id, Val::List(steps.slice(i + 1, j)));
                env.insert(s2.id, steps[j].clone());
                match eval_query_clauses(clauses, env, w) {
                    super::pattern::QueryClauseFlow::Matched => Some(eval_expr(then_br, w, env)),
                    super::pattern::QueryClauseFlow::Failed => None,
                    super::pattern::QueryClauseFlow::Abort(flow) => Some(flow),
                }
            });
            if let Some(flow) = found {
                return flow;
            }
        }
    }
    eval_expr(else_br, w, env)
}

#[expect(
    clippy::too_many_lines,
    reason = "dispatches grammar, CST, Span, query, and user function calls"
)]
pub(super) fn eval_call_expr(
    target: &crate::lang::core_ir::CalleeTarget,
    callee: &str,
    args: &[Expr],
    w: &World<'_>,
    env: &mut Env,
) -> EvalFlow {
    use crate::lang::core_ir::{BuiltinOp, CalleeTarget, GrammarOp};
    let mut vals = Vec::with_capacity(args.len());
    let mut arg_nids = Vec::with_capacity(args.len());
    for a in args {
        w.last_node_id.set(None);
        match eval_expr(a, w, env) {
            EvalFlow::Ok(v) => {
                vals.push(v);
                arg_nids.push(w.last_node_id.get());
            }
            other => return other,
        }
    }
    w.last_node_id.set(None);
    match target {
        CalleeTarget::Builtin(BuiltinOp::SpanOf) => match vals.as_slice() {
            [Val::Struct(sv)] if sv.name == "Cst" => {
                let fields = &sv.fields;
                match fields.get("span") {
                    Some(sp) => EvalFlow::Ok(sp.clone()),
                    None => EvalFlow::Ok(crate::lang::cst::NodeSpan::default().to_val()),
                }
            }
            [_] => {
                let found = arg_nids
                    .first()
                    .copied()
                    .flatten()
                    .and_then(|nid| w.cst_nodes.borrow().get(&nid).map(|n| n.span));
                EvalFlow::Ok(found.unwrap_or_default().to_val())
            }
            _ => EvalFlow::Ok(crate::lang::cst::NodeSpan::default().to_val()),
        },
        CalleeTarget::Builtin(_) => EvalFlow::Refused("unknown-fn".to_owned()),
        CalleeTarget::Grammar { grammar, op } => {
            let Some(&g) = w.grammars.get(grammar) else {
                return EvalFlow::Refused("unknown-fn".to_owned());
            };
            let out = match op {
                GrammarOp::ParseStr => match vals.as_slice() {
                    [Val::Str(src)] => grammar_parse_str(g, src, w),
                    _ => EvalFlow::Refused("grammar-parse-non-str".to_owned()),
                },
                GrammarOp::ParseCst => match vals.as_slice() {
                    [Val::Str(src)] => {
                        if g.scanner_machine().is_some()
                            || g.is_data_dependent()
                            || matches!(
                                g.source_kind,
                                crate::lang::core_ir::GrammarSourceKind::Bytes
                            )
                        {
                            return EvalFlow::Refused("parse-cst-unsupported-grammar".to_owned());
                        }
                        let Some(tree) = crate::lang::cst::parse_ast_with_spans(g, src) else {
                            return EvalFlow::Ok(Val::None);
                        };
                        let text = src.as_ref().to_owned();
                        {
                            let mut ghits = w.grammar_hits.borrow_mut();
                            for prod_key in tree.fired_productions {
                                *ghits.entry(prod_key).or_default() += 1;
                            }
                        }
                        let offset = w.next_cst_id.get();
                        let max_local = tree.nodes.keys().copied().max().unwrap_or(0);
                        let some_id = offset + max_local + 1;
                        w.next_cst_id.set(some_id + 1);
                        {
                            let mut cst_map = w.cst_nodes.borrow_mut();
                            for (local_id, node) in tree.nodes {
                                let remapped_children: Vec<u64> = node
                                    .child_slice()
                                    .iter()
                                    .map(|&c| if c == 0 { 0 } else { offset + c })
                                    .collect();
                                let remapped_fields = node
                                    .fields
                                    .into_iter()
                                    .map(|(k, c)| (k, if c == 0 { 0 } else { offset + c }))
                                    .collect();
                                cst_map.insert(
                                    offset + local_id,
                                    crate::lang::cst::CstSpanNode::new(
                                        node.span,
                                        remapped_children,
                                        remapped_fields,
                                    ),
                                );
                            }
                            cst_map.insert(
                                some_id,
                                crate::lang::cst::CstSpanNode::new(
                                    tree.root_span,
                                    vec![offset + tree.root_id],
                                    BTreeMap::new(),
                                ),
                            );
                        }
                        w.last_node_id.set(Some(some_id));
                        let mut fields = BTreeMap::new();
                        fields.insert("ast".to_owned(), tree.ast);
                        fields.insert("span".to_owned(), tree.root_span.to_val());
                        fields.insert("text".to_owned(), Val::str(text));
                        EvalFlow::Ok(Val::Some(Box::new(Val::structure("Cst", fields))))
                    }
                    _ => EvalFlow::Refused("grammar-parse-non-str".to_owned()),
                },
                GrammarOp::ParseArena => match vals.as_slice() {
                    [Val::Str(src)] => {
                        if g.scanner_machine().is_some()
                            || g.is_data_dependent()
                            || matches!(
                                g.source_kind,
                                crate::lang::core_ir::GrammarSourceKind::Bytes
                            )
                        {
                            return EvalFlow::Refused("parse-arena-unsupported-grammar".to_owned());
                        }
                        match crate::lang::syntax_tree::parse_grammar_flat_arena(g, src) {
                            Ok(arena) => EvalFlow::Ok(Val::Ok(Box::new(
                                crate::lang::syntax_tree::flat_syntax_arena_to_val(&arena),
                            ))),
                            Err(msg) => EvalFlow::Ok(Val::Err(Box::new(Val::str(msg)))),
                        }
                    }
                    _ => EvalFlow::Refused("grammar-parse-non-str".to_owned()),
                },
                GrammarOp::UnparseCst => match vals.as_slice() {
                    [Val::Struct(sv)] if sv.name == "Cst" => {
                        let fields = &sv.fields;
                        match fields.get("text") {
                            Some(v @ Val::Str(_)) => EvalFlow::Ok(v.clone()),
                            _ => EvalFlow::Refused("missing-field".to_owned()),
                        }
                    }
                    _ => EvalFlow::Refused("missing-field".to_owned()),
                },
                GrammarOp::ParseBytes => match vals.as_slice() {
                    [Val::Bytes(bs)] => match super::grammar_ddg::parse_ddg_bytes(g, bs, w) {
                        Ok(parsed) => {
                            EvalFlow::Ok(parsed.map_or(Val::None, |v| Val::Some(Box::new(v))))
                        }
                        Err(reason) => EvalFlow::Incomplete(reason),
                    },
                    _ => EvalFlow::Refused("grammar-parse-non-bytes".to_owned()),
                },
                GrammarOp::UnparseBytes => match vals.as_slice() {
                    [ast_val] => match super::grammar_ddg::unparse_ddg_bytes(g, ast_val, w) {
                        Some(bs) => EvalFlow::Ok(Val::Bytes(std::sync::Arc::new(bs))),
                        None => EvalFlow::Refused("unparse-failed".to_owned()),
                    },
                    _ => EvalFlow::Refused("unparse-failed".to_owned()),
                },
                GrammarOp::Unparse => match vals.as_slice() {
                    [ast_val] => {
                        let out = if matches!(
                            g.source_kind,
                            crate::lang::core_ir::GrammarSourceKind::Bytes
                        ) {
                            match super::grammar_ddg::unparse_ddg_bytes(g, ast_val, w) {
                                Some(bs) => EvalFlow::Ok(Val::Bytes(std::sync::Arc::new(bs))),
                                None => EvalFlow::Refused("unparse-failed".to_owned()),
                            }
                        } else if g.is_data_dependent() {
                            match super::grammar_ddg::unparse_ddg_str(g, ast_val, w) {
                                Some(s) => EvalFlow::Ok(Val::str(s)),
                                None => EvalFlow::Refused("unparse-failed".to_owned()),
                            }
                        } else {
                            match crate::lang::cst::unparse_ast(g, ast_val) {
                                Some(s) => EvalFlow::Ok(Val::str(s)),
                                None => EvalFlow::Refused("unparse-failed".to_owned()),
                            }
                        };
                        if matches!(out, EvalFlow::Ok(_))
                            && let Some(rc) = &w.rich_cov
                        {
                            record_ast_unparse_hits(&g.name, ast_val, &mut rc.borrow_mut());
                        }
                        out
                    }
                    _ => EvalFlow::Refused("unparse-failed".to_owned()),
                },
                GrammarOp::Lex => match vals.as_slice() {
                    [Val::Str(src)] => {
                        if let Some(mname) = g.scanner_machine() {
                            let toks = super::grammar_ddg::run_world1_scanner(mname, src, w)
                                .unwrap_or_default();
                            EvalFlow::Ok(Val::List(toks.into()))
                        } else {
                            let lexed = lex_grammar_source(g, src)
                                .into_iter()
                                .map(Val::str)
                                .collect();
                            EvalFlow::Ok(Val::List(lexed))
                        }
                    }
                    _ => EvalFlow::Refused("grammar-lex-non-str".to_owned()),
                },
                GrammarOp::Parse => match vals.as_slice() {
                    [Val::Bytes(bs)] => match super::grammar_ddg::parse_ddg_bytes(g, bs, w) {
                        Ok(parsed) => {
                            EvalFlow::Ok(parsed.map_or(Val::None, |v| Val::Some(Box::new(v))))
                        }
                        Err(reason) => EvalFlow::Incomplete(reason),
                    },
                    [Val::List(toks)] => grammar_parse(g, toks, w),
                    _ => EvalFlow::Refused("grammar-parse-non-list".to_owned()),
                },
                GrammarOp::Highlight => match vals.as_slice() {
                    [Val::List(toks)] => {
                        EvalFlow::Ok(Val::List(grammar_highlight(g, toks).into()))
                    }
                    _ => EvalFlow::Refused("grammar-highlight-non-list".to_owned()),
                },
            };
            w.grammar_fault.borrow_mut().take().unwrap_or(out)
        }
        CalleeTarget::Fn(name) => {
            let Some(&f) = w.fns.get(name) else {
                return EvalFlow::Refused("unknown-fn".to_owned());
            };
            if let Some((m, r)) = w.program.origins.rule_helper(name) {
                *w.rule_hits
                    .borrow_mut()
                    .entry(format!("{m}::{r}"))
                    .or_default() += 1;
            }
            eval_call_fn_with_origins(f, vals, &arg_nids, env, w)
        }
        CalleeTarget::Mapping { mapping, dir } => {
            let fn_name = format!("{mapping}{}", dir.suffix());
            let Some(&f) = w.fns.get(&fn_name) else {
                return EvalFlow::Refused("unknown-fn".to_owned());
            };
            eval_call_fn_with_origins(f, vals, &arg_nids, env, w)
        }
        CalleeTarget::Query(name) => {
            let Some(&q) = w.queries.get(name) else {
                return EvalFlow::Refused("unknown-fn".to_owned());
            };
            if w.mode != 2 {
                return EvalFlow::Refused("query-in-where".to_owned());
            }
            let mut qenv = Env::new();
            for (idx, (p, v)) in q.params.iter().zip(vals).enumerate() {
                let nid = arg_nids.get(idx).copied().flatten();
                if let Err(fault) = w.bind_param(name, p, v, nid, &mut qenv) {
                    return fault.into();
                }
            }
            let _origin_guard = OriginStackGuard::push(w, deepest_arg_origin(w, &arg_nids));
            w.last_node_id.set(None);
            finish_fn_call(&q.name, &q.ret_ty, eval_expr(&q.body, w, &mut qenv), w)
        }
        CalleeTarget::Law(name) => {
            let _ = callee;
            if w.program.relations.iter().any(|r| r.name == *name) {
                return EvalFlow::Refused(super::RELATION_IN_EXEC.to_owned());
            }
            let Some(&l) = w.laws.get(name) else {
                return EvalFlow::Refused("unknown-fn".to_owned());
            };
            if w.mode != 2 {
                return EvalFlow::Refused("unknown-fn".to_owned());
            }
            eval_call_law(l, vals, w)
        }
    }
}

pub(super) fn eval_binary(
    expr: &Expr,
    op: BinOp,
    lhs: &Expr,
    rhs: &Expr,
    w: &World<'_>,
    env: &mut Env,
) -> EvalFlow {
    match op {
        BinOp::And => match eval_expr(lhs, w, env) {
            EvalFlow::Ok(Val::Bool(false)) => {
                w.last_node_id.set(None);
                EvalFlow::Ok(Val::Bool(false))
            }
            EvalFlow::Ok(Val::Bool(true)) => {
                let res = eval_expr(rhs, w, env);
                if matches!(res, EvalFlow::Ok(_)) {
                    w.last_node_id.set(None);
                }
                res
            }
            EvalFlow::Ok(_) => EvalFlow::Refused("and-non-bool".to_owned()),
            other => other,
        },
        BinOp::Or => match eval_expr(lhs, w, env) {
            EvalFlow::Ok(Val::Bool(true)) => {
                w.last_node_id.set(None);
                EvalFlow::Ok(Val::Bool(true))
            }
            EvalFlow::Ok(Val::Bool(false)) => {
                let res = eval_expr(rhs, w, env);
                if matches!(res, EvalFlow::Ok(_)) {
                    w.last_node_id.set(None);
                }
                res
            }
            EvalFlow::Ok(_) => EvalFlow::Refused("or-non-bool".to_owned()),
            other => other,
        },
        BinOp::Implies => match eval_expr(lhs, w, env) {
            EvalFlow::Ok(Val::Bool(false)) => {
                w.last_node_id.set(None);
                EvalFlow::Ok(Val::Bool(true))
            }
            EvalFlow::Ok(Val::Bool(true)) => {
                let res = eval_expr(rhs, w, env);
                if matches!(res, EvalFlow::Ok(_)) {
                    w.last_node_id.set(None);
                }
                res
            }
            EvalFlow::Ok(_) => EvalFlow::Refused("implies-non-bool".to_owned()),
            other => other,
        },
        _ => {
            let v1 = match eval_expr(lhs, w, env) {
                EvalFlow::Ok(v) => v,
                other => return other,
            };
            let v2 = match eval_expr(rhs, w, env) {
                EvalFlow::Ok(v) => v,
                other => return other,
            };
            if let Some(stop) = charge_binop_budget(op, &v1, &v2, w) {
                return stop;
            }
            let apply = |v1: Val, v2: Val| match crate::lang::val::prims::eval_binop(op, &v1, &v2) {
                Some(out) => crate::lang::val::prims::into_flow(out),
                None => apply_binop(op, v1, v2),
            };
            let out = if let Some(prim) = covered_prim(expr, w) {
                let args = [v1, v2];
                let decided = prim.operands_trap(&args);
                let [v1, v2] = args;
                record_prim_outcome(expr, prim, decided, apply(v1, v2), w)
            } else {
                apply(v1, v2)
            };
            if let EvalFlow::Ok(Val::Z(ref z)) = out
                && let Some(stop) = w.charge_limbs(kayo_int_limbs(z))
            {
                return stop;
            }
            if matches!(out, EvalFlow::Ok(_)) {
                w.last_node_id.set(None);
            }
            out
        }
    }
}

fn charge_binop_budget(op: BinOp, v1: &Val, v2: &Val, w: &World<'_>) -> Option<EvalFlow> {
    if let (Val::Z(a), Val::Z(b)) = (v1, v2)
        && (matches!(a, kayo_native_rt::KayoInt::Big(_))
            || matches!(b, kayo_native_rt::KayoInt::Big(_)))
    {
        match op {
            BinOp::Add | BinOp::Sub => {
                let limbs = kayo_int_limbs(a).max(kayo_int_limbs(b));
                return w
                    .charge_limbs(limbs)
                    .or_else(|| w.charge_work(u64::try_from(limbs).unwrap_or(u64::MAX)));
            }
            BinOp::Mul => {
                let (la, lb) = (kayo_int_limbs(a), kayo_int_limbs(b));
                if la > 0 && lb > 0 {
                    let result_limbs = la.saturating_add(lb);
                    let work = u64::try_from(la.saturating_mul(lb)).unwrap_or(u64::MAX);
                    return w.charge_limbs(result_limbs).or_else(|| w.charge_work(work));
                }
                return None;
            }
            BinOp::Div | BinOp::Rem => {
                let limbs = kayo_int_limbs(a);
                return w.charge_work(u64::try_from(limbs).unwrap_or(u64::MAX));
            }
            _ => {}
        }
    }
    w.budget.as_ref()?;
    match (op, v1, v2) {
        (BinOp::Concat, Val::List(a), Val::List(b)) => {
            let elems = if a.is_unique() {
                b.len()
            } else {
                a.len().saturating_add(b.len())
            };
            w.charge_bytes(elems.saturating_mul(std::mem::size_of::<Val>()))
        }
        (BinOp::Concat, Val::Bytes(a), Val::Bytes(b)) => {
            let bytes = if Arc::strong_count(a) == 1 {
                b.len()
            } else {
                a.len().saturating_add(b.len())
            };
            w.charge_bytes(bytes)
        }
        (BinOp::Concat, Val::Str(a), Val::Str(b)) => {
            let bytes = if Arc::strong_count(a) == 1 {
                b.len()
            } else {
                a.len().saturating_add(b.len())
            };
            w.charge_bytes(bytes)
        }
        _ => None,
    }
}

struct FnFrameGuard<'a> {
    cov: Option<&'a Rc<std::cell::RefCell<crate::lang::coverage::RichCoverageCollector>>>,
    fid: Option<u32>,
}

impl Drop for FnFrameGuard<'_> {
    fn drop(&mut self) {
        if let Some(rc) = self.cov {
            rc.borrow_mut().exit_fn(self.fid);
        }
    }
}

fn record_ast_unparse_hits(
    grammar: &str,
    val: &Val,
    cov: &mut crate::lang::coverage::RichCoverageCollector,
) {
    match val {
        Val::Ctor(cv) => {
            let CtorVal { enum_name: en, variant: vn, args } = &**cv;
            cov.record_grammar_unparse(&format!("{grammar}::{en}::{vn}"));
            for a in args {
                record_ast_unparse_hits(grammar, a, cov);
            }
        }
        Val::CtorStruct(csv) => {
            let CtorStructVal { enum_name: en, variant: vn, fields } = &**csv;
            cov.record_grammar_unparse(&format!("{grammar}::{en}::{vn}"));
            for v in fields.values() {
                record_ast_unparse_hits(grammar, v, cov);
            }
        }
        Val::List(vs) => {
            for v in vs {
                record_ast_unparse_hits(grammar, v, cov);
            }
        }
        Val::Some(v) | Val::Ok(v) | Val::Err(v) => record_ast_unparse_hits(grammar, v, cov),
        Val::Tuple(a, b) => {
            record_ast_unparse_hits(grammar, a, cov);
            record_ast_unparse_hits(grammar, b, cov);
        }
        _ => {}
    }
}

struct OriginStackGuard<'a> {
    stack: &'a Rc<std::cell::RefCell<Vec<u64>>>,
    pushed: bool,
}

impl<'a> OriginStackGuard<'a> {
    fn push(w: &'a World<'_>, origin: Option<u64>) -> Self {
        let pushed = if let Some(nid) = origin {
            w.origin_stack.borrow_mut().push(nid);
            true
        } else {
            false
        };
        Self {
            stack: &w.origin_stack,
            pushed,
        }
    }
}

impl Drop for OriginStackGuard<'_> {
    fn drop(&mut self) {
        if self.pushed {
            self.stack.borrow_mut().pop();
        }
    }
}

fn deepest_arg_origin(w: &World<'_>, arg_nids: &[Option<u64>]) -> Option<u64> {
    let nodes = w.cst_nodes.borrow();
    let mut best: Option<(u64, bool, usize)> = None;
    for &opt_id in arg_nids {
        let Some(id) = opt_id.filter(|&id| id != 0) else {
            continue;
        };
        let Some(node) = nodes.get(&id) else {
            continue;
        };
        let has_span = node.span.line > 0 || node.span.end > node.span.start;
        let len = node.span.end.saturating_sub(node.span.start);
        let better = match best {
            None => true,
            Some((_, best_has, best_len)) => {
                (has_span && !best_has) || (has_span == best_has && len < best_len)
            }
        };
        if better {
            best = Some((id, has_span, len));
        }
    }
    best.map(|(id, _, _)| id)
}

/// Syntactic read counts of the enclosing frame's locals in a list of argument expressions.
///
/// Reads of a binding made inside the arguments are not reads of the frame's binding with that ID.
/// A read that may run more than once, or that a machine or temporal scope may observe,
/// counts as [`Self::REPEATED`], which rules out a move.
#[derive(Default)]
struct LocalUses {
    reads: BTreeMap<u32, u32>,
    bound: Vec<u32>,
    repeated: bool,
}

impl LocalUses {
    const REPEATED: u32 = 2;

    /// The frame locals that evaluating `args` in order reads at most once.
    fn single_use_ids(args: &[Expr]) -> impl Iterator<Item = u32> {
        let mut uses = Self::default();
        for a in args {
            uses.expr(a);
        }
        uses.reads.into_iter().filter_map(|(id, n)| (n == 1).then_some(id))
    }

    fn read(&mut self, v: &VarId) {
        if !self.bound.contains(&v.id) {
            let n = self.reads.entry(v.id).or_default();
            *n = n.saturating_add(if self.repeated { Self::REPEATED } else { 1 });
        }
    }

    fn bind(&mut self, v: &VarId) {
        self.bound.push(v.id);
    }

    fn scoped(&mut self, f: impl FnOnce(&mut Self)) {
        let depth = self.bound.len();
        f(self);
        self.bound.truncate(depth);
    }

    fn repeated(&mut self, f: impl FnOnce(&mut Self)) {
        let outer = std::mem::replace(&mut self.repeated, true);
        f(self);
        self.repeated = outer;
    }

    fn hook_binds(&mut self, binds: &[crate::lang::core_ir::HookBind]) {
        for b in binds {
            for a in &b.args {
                self.expr(a);
            }
            self.expr(&b.result);
        }
    }

    #[expect(clippy::too_many_lines, reason = "exhaustive binder-aware expression scan")]
    fn expr(&mut self, e: &Expr) {
        match e {
            Expr::Var(v, _) => self.read(v),
            Expr::Let {
                pat, value, body, ..
            } => {
                self.expr(value);
                self.scoped(|s| {
                    s.pat(pat);
                    s.expr(body);
                });
            }
            Expr::Match {
                scrutinee, arms, ..
            } => {
                self.expr(scrutinee);
                for (p, body) in arms {
                    self.scoped(|s| {
                        s.pat(p);
                        s.expr(body);
                    });
                }
            }
            Expr::IsPat { expr, pat, .. } => {
                self.expr(expr);
                self.scoped(|s| s.pat(pat));
            }
            Expr::Quantifier {
                var, list_id, pred, ..
            } => self.repeated(|s| {
                s.read(list_id);
                s.scoped(|s| {
                    s.bind(var);
                    s.expr(pred);
                });
            }),
            Expr::ListFold {
                list,
                init,
                acc_var,
                elem_var,
                body,
                ..
            } => self.repeated(|s| {
                s.expr(list);
                s.expr(init);
                s.scoped(|s| {
                    s.bind(acc_var);
                    s.bind(elem_var);
                    s.expr(body);
                });
            }),
            Expr::TemporalMatch {
                trace,
                s1,
                mid,
                s2,
                clauses,
                then_br,
                else_br,
                ..
            } => self.repeated(|s| {
                s.expr(trace);
                s.scoped(|s| {
                    s.bind(s1);
                    s.bind(mid);
                    s.bind(s2);
                    for c in clauses {
                        s.clause(c);
                    }
                    s.expr(then_br);
                });
                s.expr(else_br);
            }),
            Expr::MachineInit {
                fields, hook_binds, ..
            } => self.repeated(|s| {
                for (_, x) in fields {
                    s.expr(x);
                }
                s.hook_binds(hook_binds);
            }),
            Expr::MachineRun {
                fields,
                handle_arms,
                hook_binds,
                ..
            } => self.repeated(|s| {
                for (_, x) in fields {
                    s.expr(x);
                }
                for arm in handle_arms {
                    for v in &arm.captures {
                        s.read(v);
                    }
                    s.scoped(|s| {
                        match &arm.state_pat {
                            StatePat::Unit(_) => {}
                            StatePat::Tuple(_, ps) => ps.iter().for_each(|p| s.pat(p)),
                            StatePat::Struct(_, fs) => s.field_pats(fs),
                        }
                        s.expr(&arm.arg);
                    });
                }
                s.hook_binds(hook_binds);
            }),
            Expr::ConstParam { .. }
            | Expr::Unit(_)
            | Expr::Int(..)
            | Expr::BigInt(..)
            | Expr::Float(..)
            | Expr::Bool(..)
            | Expr::Str(..)
            | Expr::Const(..)
            | Expr::None(_)
            | Expr::Coerce { .. }
            | Expr::Tuple(..)
            | Expr::Some(..)
            | Expr::Ok(..)
            | Expr::Err(..)
            | Expr::QualCall { .. }
            | Expr::CtorStruct { .. }
            | Expr::StructLit { .. }
            | Expr::List(..)
            | Expr::ListCons { .. }
            | Expr::Call { .. }
            | Expr::MethodCall { .. }
            | Expr::Field { .. }
            | Expr::Try(..)
            | Expr::Assert { .. }
            | Expr::If { .. }
            | Expr::Unary { .. }
            | Expr::Binary { .. } => {
                crate::lang::core_ir::for_each_child(e, &mut |child| self.expr(child));
            }
        }
    }

    fn clause(&mut self, c: &QueryClause) {
        match c {
            QueryClause::Requires(e) => self.expr(e),
            QueryClause::RequiresForall { var, list_id, pred } => {
                self.read(list_id);
                self.scoped(|s| {
                    s.bind(var);
                    s.expr(pred);
                });
            }
            QueryClause::Let(p, e) => {
                self.expr(e);
                self.pat(p);
            }
        }
    }

    /// An `x @ p` or bit-field occurrence of a name already in scope compares against it,
    /// so it counts as a read before it binds.
    fn pat(&mut self, p: &Pat) {
        match p {
            Pat::EqVar(v) => self.read(v),
            Pat::Bind(v) => self.bind(v),
            Pat::At(v, inner) => {
                self.read(v);
                self.bind(v);
                self.pat(inner);
            }
            Pat::Bits(fields) => {
                for f in fields {
                    if let BitField::Var { name, .. } = f {
                        self.read(name);
                        self.bind(name);
                    }
                }
            }
            Pat::Or(a, b) => {
                let depth = self.bound.len();
                self.pat(a);
                let left = self.bound.split_off(depth);
                self.pat(b);
                self.bound.extend(left);
            }
            Pat::Tuple(a, b) | Pat::ListCons { head: a, tail: b } => {
                self.pat(a);
                self.pat(b);
            }
            Pat::Some(q) | Pat::Ok(q) | Pat::Err(q) | Pat::ListSingle(q) => self.pat(q),
            Pat::Ctor { args, .. } => args.iter().for_each(|q| self.pat(q)),
            Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => self.field_pats(fields),
            Pat::Wild
            | Pat::Int(_)
            | Pat::BigZ(_)
            | Pat::U256(_)
            | Pat::Float(..)
            | Pat::Bool(_)
            | Pat::Str(_)
            | Pat::None
            | Pat::ListEmpty => {}
        }
    }

    fn field_pats(&mut self, fields: &[FieldPat]) {
        for f in fields {
            match f {
                FieldPat::Named(_, p) => self.pat(p),
                FieldPat::Shorthand(v) => self.bind(v),
                FieldPat::Rest => {}
            }
        }
    }
}

enum TailStep {
    Done(EvalFlow),
    SelfTailCall(Vec<Val>, Vec<Option<u64>>),
}

/// Evaluate `expr` in tail position of `self_name`, returning `TailStep::SelfTailCall(args, nids)`
/// whenever a direct self-recursive call is reached through `If` / `Let` / `Match` without
/// growing the Rust stack.
fn eval_tail_body(mut expr: &Expr, self_name: &str, w: &World<'_>, env: &mut Env) -> TailStep {
    'tail: loop {
        match expr {
            Expr::Call {
                target: crate::lang::core_ir::CalleeTarget::Fn(name),
                args,
                ..
            } if name == self_name => {
                for id in LocalUses::single_use_ids(args) {
                    env.allow_move(id);
                }
                let mut vals = Vec::with_capacity(args.len());
                let mut nids = Vec::with_capacity(args.len());
                for a in args {
                    w.last_node_id.set(None);
                    match eval_expr(a, w, env) {
                        EvalFlow::Ok(v) => {
                            vals.push(v);
                            nids.push(w.last_node_id.get());
                        }
                        other => return TailStep::Done(other),
                    }
                }
                w.last_node_id.set(None);
                if let Some(rc) = &w.rich_cov {
                    let mut cov = rc.borrow_mut();
                    let fid = cov.enter_fn(name);
                    cov.exit_fn(fid);
                }
                return TailStep::SelfTailCall(vals, nids);
            }
            Expr::If {
                cond,
                then_br,
                else_br,
                ..
            } => match eval_expr(cond, w, env) {
                EvalFlow::Ok(Val::Bool(true)) => {
                    if let Some(rc) = &w.rich_cov {
                        rc.borrow_mut().record_if_branch(expr, true);
                    }
                    expr = then_br;
                }
                EvalFlow::Ok(Val::Bool(false)) => {
                    if let Some(rc) = &w.rich_cov {
                        rc.borrow_mut().record_if_branch(expr, false);
                    }
                    expr = else_br;
                }
                EvalFlow::Ok(_) => {
                    return TailStep::Done(EvalFlow::Refused("non-bool-cond".to_owned()));
                }
                other => return TailStep::Done(other),
            },
            Expr::Let {
                pat,
                ty,
                value,
                body,
                ..
            } => {
                w.last_node_id.set(None);
                let v = match eval_expr(value, w, env) {
                    EvalFlow::Ok(v) => match w.coerce_let(ty.as_deref(), v) {
                        Ok(v) => v,
                        Err(fault) => return TailStep::Done(fault.into()),
                    },
                    other => return TailStep::Done(other),
                };
                let src_node_id = w.last_node_id.get();
                if !match_into(pat, &v, env, Scope::All, src_node_id, Some(w)) {
                    return TailStep::Done(EvalFlow::Refused("let-pattern-mismatch".to_owned()));
                }
                expr = body;
            }
            Expr::Match {
                scrutinee, arms, ..
            } => {
                w.last_node_id.set(None);
                let sv = match eval_expr(scrutinee, w, env) {
                    EvalFlow::Ok(v) => v,
                    other => return TailStep::Done(other),
                };
                let src_node_id = w.last_node_id.get();
                for (arm_idx, (pat, arm)) in arms.iter().enumerate() {
                    if match_into(pat, &sv, env, Scope::All, src_node_id, Some(w)) {
                        if let Some(rc) = &w.rich_cov {
                            rc.borrow_mut().record_match_arm(expr, arm_idx);
                        }
                        expr = arm;
                        continue 'tail;
                    }
                }
                return TailStep::Done(EvalFlow::Refused("non-exhaustive-match".to_owned()));
            }
            _ => {
                w.last_node_id.set(None);
                return TailStep::Done(eval_expr(expr, w, env));
            }
        }
    }
}

/// Evaluates a World-1 boolean guard (`fn requires` or `rule where requires`) with exact
/// short-circuit semantics, recording packed MC/DC & non-vacuity vectors when `rich_cov` is active.
pub(super) fn eval_guard_with_mcdc(
    expr: &Expr,
    world: &World<'_>,
    env: &mut Env,
    guard_id: Option<u32>,
) -> EvalFlow {
    let Some(gid) = guard_id else {
        return eval_expr(expr, world, env);
    };
    let atom_count = kayo_lang_core::lang::coverage::count_guard_atoms(expr);
    if atom_count == 0 {
        return eval_expr(expr, world, env);
    }
    let record_atoms = atom_count <= kayo_lang_core::lang::coverage::MAX_MCDC_ATOMS;
    let mut atom_bits: u64 = 0;
    let mut next_atom: usize = 0;
    let flow = eval_mcdc_rec(
        expr,
        world,
        env,
        &mut atom_bits,
        &mut next_atom,
        record_atoms,
        true,
    );
    if let EvalFlow::Ok(Val::Bool(decision)) = &flow
        && let Some(rc) = &world.rich_cov
    {
        let packed = kayo_lang_core::lang::coverage::pack_guard_mcdc(
            if record_atoms { atom_count } else { 0 },
            atom_bits,
            *decision,
        );
        rc.borrow_mut().record_guard_vec(gid, packed);
    }
    flow
}

fn eval_mcdc_rec(
    expr: &Expr,
    world: &World<'_>,
    env: &mut Env,
    atom_bits: &mut u64,
    next_atom: &mut usize,
    record_atoms: bool,
    top_implies_pos: bool,
) -> EvalFlow {
    match expr {
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } => {
            let lv = match eval_mcdc_rec(lhs, world, env, atom_bits, next_atom, record_atoms, false)
            {
                EvalFlow::Ok(Val::Bool(b)) => b,
                other => return other,
            };
            if !lv {
                *next_atom += kayo_lang_core::lang::coverage::count_guard_atoms(rhs);
                return EvalFlow::Ok(Val::Bool(false));
            }
            eval_mcdc_rec(rhs, world, env, atom_bits, next_atom, record_atoms, false)
        }
        Expr::Binary {
            op: BinOp::Or,
            lhs,
            rhs,
            ..
        } => {
            let lv = match eval_mcdc_rec(lhs, world, env, atom_bits, next_atom, record_atoms, false)
            {
                EvalFlow::Ok(Val::Bool(b)) => b,
                other => return other,
            };
            if lv {
                *next_atom += kayo_lang_core::lang::coverage::count_guard_atoms(rhs);
                return EvalFlow::Ok(Val::Bool(true));
            }
            eval_mcdc_rec(rhs, world, env, atom_bits, next_atom, record_atoms, false)
        }
        Expr::Binary {
            op: BinOp::Implies,
            lhs,
            rhs,
            ..
        } => {
            let lv = match eval_mcdc_rec(lhs, world, env, atom_bits, next_atom, record_atoms, false)
            {
                EvalFlow::Ok(Val::Bool(b)) => b,
                other => return other,
            };
            if !lv {
                *next_atom += kayo_lang_core::lang::coverage::count_guard_atoms(rhs);
                if top_implies_pos {
                    *atom_bits |= kayo_lang_core::lang::coverage::GUARD_VACUOUS_BIT;
                }
                return EvalFlow::Ok(Val::Bool(true));
            }
            eval_mcdc_rec(
                rhs,
                world,
                env,
                atom_bits,
                next_atom,
                record_atoms,
                top_implies_pos,
            )
        }
        Expr::Unary {
            op: UnOp::Not,
            expr: inner,
            ..
        } => match eval_mcdc_rec(inner, world, env, atom_bits, next_atom, record_atoms, false) {
            EvalFlow::Ok(Val::Bool(b)) => EvalFlow::Ok(Val::Bool(!b)),
            other => other,
        },
        leaf => {
            let idx = *next_atom;
            *next_atom += 1;
            let flow = eval_expr(leaf, world, env);
            if record_atoms
                && let EvalFlow::Ok(Val::Bool(b)) = &flow
                && idx < kayo_lang_core::lang::coverage::MAX_MCDC_ATOMS
            {
                let code: u64 = if *b { 2 } else { 1 };
                *atom_bits |= code << (1 + 2 * idx);
            }
            flow
        }
    }
}

pub(super) fn eval_call_fn(
    f: &FnDecl,
    args: Vec<Val>,
    caller_env: &Env,
    w: &World<'_>,
) -> EvalFlow {
    eval_call_fn_with_origins(f, args, &[], caller_env, w)
}

pub(super) fn eval_call_fn_with_origins(
    f: &FnDecl,
    args: Vec<Val>,
    arg_nids: &[Option<u64>],
    caller_env: &Env,
    w: &World<'_>,
) -> EvalFlow {
    kayo_par::with_worker_stack(|| eval_call_fn_body(f, args, arg_nids, caller_env, w))
}

fn charge_call_fuel(w: &World<'_>) -> Option<EvalFlow> {
    if let Some(stop) = w.charge_work(1) {
        return Some(stop);
    }
    let Some(left) = w.call_fuel.get().checked_sub(1) else {
        return Some(EvalFlow::Incomplete(
            w.limits.call_fuel_exhausted_reason().to_owned(),
        ));
    };
    w.call_fuel.set(left);
    None
}

fn eval_call_fn_body(
    f: &FnDecl,
    args: Vec<Val>,
    arg_nids: &[Option<u64>],
    caller_env: &Env,
    w: &World<'_>,
) -> EvalFlow {
    let cur_depth = w.call_depth.get();
    if cur_depth >= w.limits.call_depth {
        return EvalFlow::Incomplete(w.limits.call_depth_limit_reason());
    }
    w.call_depth.set(cur_depth + 1);
    let _depth_guard = CallDepthGuard(Rc::clone(&w.call_depth));
    let fid = w
        .rich_cov
        .as_ref()
        .and_then(|rc| {
            let mut cov = rc.borrow_mut();
            let fid = cov.enter_fn(&f.name);
            cov.index_fn(fid, f);
            fid
        });
    let _fn_guard = FnFrameGuard {
        cov: w.rich_cov.as_ref(),
        fid,
    };

    let owned_world;
    let fn_world: &World<'_> = if w.mode == 0 {
        w
    } else {
        owned_world = with_mode(w, 0);
        &owned_world
    };

    let mut cur_args = args;
    let mut cur_nids = arg_nids.to_vec();
    let mut prev_measure = caller_env
        .measure
        .as_ref()
        .filter(|(owner, _)| owner == f.measure_owner())
        .map(|(_, m)| m.clone());

    loop {
        if let Some(stop) = fn_world.check_cancel_tick() {
            return stop;
        }
        let _origin_guard =
            OriginStackGuard::push(fn_world, deepest_arg_origin(fn_world, &cur_nids));
        if let Some(stop) = charge_call_fuel(fn_world) {
            return stop;
        }
        *fn_world
            .fn_hits
            .borrow_mut()
            .entry(f.name.clone())
            .or_default() += 1;

        let mut fenv = Env::with_frame(fn_world.frame_len(f));
        for (idx, (p, v)) in f.params.iter().zip(cur_args).enumerate() {
            let nid = cur_nids.get(idx).copied().flatten();
            if let Err(fault) = fn_world.bind_param(&f.name, p, v, nid, &mut fenv) {
                return fault.into();
            }
        }
        if let Some(req) = &f.requires {
            let gid = fn_world
                .rich_cov
                .as_ref()
                .and_then(|rc| rc.borrow().guard_id(&format!("fn::{}", f.name)));
            match eval_guard_with_mcdc(req, fn_world, &mut fenv, gid) {
                EvalFlow::Ok(Val::Bool(true)) => {}
                EvalFlow::Ok(Val::Bool(false)) => {
                    return EvalFlow::Refused("fn-requires-failed".to_owned());
                }
                other => return other,
            }
        }
        if let Some(meas_expr) = &f.decreases {
            let mval = match eval_expr(meas_expr, fn_world, &mut fenv) {
                EvalFlow::Ok(v) => v,
                other => return other,
            };
            let m = match mval {
                Val::Z(n) => n,
                Val::Int(_, n) => n.into(),
                Val::U256(n) => kayo_native_rt::KayoInt::from_words(n.0),
                Val::List(vs) => (vs.len() as i128).into(),
                _ => (-1).into(),
            };
            if m.negative() {
                return EvalFlow::Refused("decreases-negative".to_owned());
            }
            if let Some(ref prev_m) = prev_measure
                && m >= *prev_m
            {
                return EvalFlow::Refused("decreases-not-decreasing".to_owned());
            }
            prev_measure = Some(m.clone());
            fenv.measure = Some((f.measure_owner().to_owned(), m));
        }
        fn_world.last_node_id.set(None);
        match eval_tail_body(&f.body, &f.name, fn_world, &mut fenv) {
            TailStep::SelfTailCall(next_args, next_nids) => {
                cur_args = next_args;
                cur_nids = next_nids;
            }
            TailStep::Done(res) => return finish_fn_call(&f.name, &f.ret_ty, res, fn_world),
        }
    }
}

pub(super) fn finish_fn_call(
    name: &str,
    ret_ty: &TypeExpr,
    res: EvalFlow,
    w: &World<'_>,
) -> EvalFlow {
    let returned = match res {
        EvalFlow::Ok(v) => coerce_type(ret_ty, v),
        EvalFlow::PropNone => {
            w.last_node_id.set(None);
            Val::None
        }
        EvalFlow::PropErr(e) => {
            if w.last_node_id.get().is_none()
                && let Some(stack_nid) = w.origin_stack.borrow().last().copied()
            {
                let syn_id = w.alloc_origin_wrapper(stack_nid);
                w.last_node_id.set(Some(syn_id));
            }
            Val::Err(Box::new(e))
        }
        stop @ (EvalFlow::Refused(_) | EvalFlow::Incomplete(_) | EvalFlow::SoundnessFault(_)) => {
            return stop;
        },
    };
    match w.check_state_set(&returned, ret_ty, || format!("result of `{name}`")) {
        Ok(()) => EvalFlow::Ok(returned),
        Err(fault) => fault.into(),
    }
}

pub(super) fn eval_call_law(law: &LawDecl, args: Vec<Val>, w: &World<'_>) -> EvalFlow {
    match &law.body {
        LawBody::Expr(e) => eval_expr(e, w, &mut Env::new()),
        LawBody::ForallVal { params, body } => {
            let mut env = Env::new();
            for (p, v) in params.iter().zip(args) {
                if let Err(fault) = w.bind_param(&law.name, p, v, None, &mut env) {
                    return fault.into();
                }
            }
            eval_expr(body, w, &mut env)
        }
        LawBody::Steps { s1, s2, body, .. } => {
            let Some(Val::List(steps)) = args.first() else {
                return EvalFlow::Ok(Val::Bool(true));
            };
            for pair in steps.windows(2) {
                let mut env = Env::new();
                env.insert(law.inputs[s1], pair[0].clone());
                env.insert(law.inputs[s2], pair[1].clone());
                match eval_expr(body, w, &mut env) {
                    EvalFlow::Ok(Val::Bool(true)) => {}
                    EvalFlow::Ok(Val::Bool(false)) => return EvalFlow::Ok(Val::Bool(false)),
                    EvalFlow::Ok(_) => return EvalFlow::Refused("law-non-bool".to_owned()),
                    other => return other,
                }
            }
            EvalFlow::Ok(Val::Bool(true))
        }
        LawBody::Runs {
            first,
            mid,
            last,
            body,
            ..
        } => {
            let Some(Val::List(steps)) = args.first() else {
                return EvalFlow::Ok(Val::Bool(true));
            };
            if steps.len() < 2 {
                return EvalFlow::Ok(Val::Bool(true));
            }
            let mut env = Env::new();
            env.insert(law.inputs[first], steps[0].clone());
            if let Some(mname) = mid {
                env.insert(law.inputs[mname], Val::List(steps.slice(1, steps.len() - 1)));
            }
            env.insert(law.inputs[last], steps[steps.len() - 1].clone());
            eval_expr(body, w, &mut env)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{
        EvalOutcome, NormativeLimits, eval_program_all_tests, eval_program_all_tests_with_limits,
    };

    #[test]
    fn tail_let_mismatch_uses_the_canonical_refusal_code() {
        let core = crate::lang::elaborate_spec(
            "fn first(o: Option<U8>) -> U8 { let Option::Some(x) = o; x }
             test t { first(Option::None) }",
        )
        .expect("valid spec");
        let got: Vec<_> = eval_program_all_tests(&core)
            .into_iter()
            .map(|(_, o)| o)
            .collect();
        assert_eq!(
            got,
            vec![EvalOutcome::Refused("let-pattern-mismatch".to_owned())]
        );
    }

    fn outcomes(src: &str) -> Vec<EvalOutcome> {
        let core = crate::lang::elaborate_spec(src).unwrap_or_else(|e| panic!("{e}\n{src}"));
        eval_program_all_tests(&core).into_iter().map(|(_, o)| o).collect()
    }

    fn refused(code: &str) -> EvalOutcome {
        EvalOutcome::Refused(code.to_owned())
    }

    fn incomplete(reason: &str) -> EvalOutcome {
        EvalOutcome::Incomplete {
            reason: reason.to_owned(),
        }
    }

    #[test]
    fn fold_elements_consume_call_fuel_before_their_body() {
        let run = |body: &str, call_fuel| {
            let core = crate::lang::elaborate_spec(&format!("test t {{ {body} }}"))
                .unwrap_or_else(|e| panic!("{e}\n{body}"));
            let limits = NormativeLimits {
                call_fuel,
                ..NormativeLimits::DEFAULT
            };
            eval_program_all_tests_with_limits(&core, limits).remove(0).1
        };
        let exhausted = incomplete("call-fuel-exhausted");

        let sum = "List::fold([1, 2, 3], 0, |a, x| a + x)";
        assert_eq!(run(sum, 2), exhausted);
        assert!(matches!(run(sum, 3), EvalOutcome::Finished(_)));

        let empty = "let xs: List<Int> = []; List::fold(xs, 0, |a, x| a + x)";
        assert!(matches!(run(empty, 0), EvalOutcome::Finished(_)));

        let refusing_body = "List::fold([1, 2], 0, |a, x| a + 1 / (x - 2))";
        assert_eq!(run(refusing_body, 1), exhausted);
        assert_eq!(run(refusing_body, 2), refused("div-by-zero"));

        let refusing_init = "List::fold([1], 1 / 0, |a, x| a + x)";
        assert_eq!(run(refusing_init, 0), refused("div-by-zero"));
    }

    #[test]
    fn undef_reaches_the_canonical_undef_outcome() {
        use crate::lang::val::{CodeInterner, KayoOut, KayoRun};
        let got = outcomes(
            r#"fn pick(b: Bool) -> U8 { if b { 7 } else { undef("neg_index") } }
               test value { pick(true) }
               test direct { pick(false) }
               test strict { let _: U8 = undef("unused"); 1 }"#,
        );
        assert_eq!(got[1..], ["undef:neg_index", "undef:unused"].map(refused));
        assert!(matches!(&got[0], EvalOutcome::Finished(_)), "{got:?}");
        let mut interner = CodeInterner::default();
        let run = got[1].to_kayo_run(&mut interner);
        let KayoRun::Done(KayoOut::Undef(label)) = run else {
            panic!("expected `undef`");
        };
        assert_eq!(interner.undef_name(label), Some("neg_index"));
    }

    #[test]
    fn exhausted_call_fuel_is_incomplete() {
        let spin = "partial fn spin(x: U8) -> U8 { spin(x) }";
        assert_eq!(
            outcomes(&format!("{spin}\ntest t {{ spin(0) }}")),
            [incomplete("call-fuel-exhausted")]
        );
        assert_eq!(
            outcomes(&format!(
                "{spin}
                 machine M {{ tapes {{ v: U8, }} rule go {{ v: v => v, }} where {{ requires false; }} }}
                 test init {{ M::init({{ v: spin(0) }}) }}
                 test run {{ M::run({{ v: spin(0) }}) }}"
            )),
            [incomplete("call-fuel-exhausted"), incomplete("call-fuel-exhausted")]
        );
    }

    #[test]
    fn grammar_guards_do_not_turn_stops_into_failed_matches() {
        let source = |guard: &str| {
            format!(
                r#"partial fn spin(x: Int) -> Bool {{ spin(x) }}
                   enum E {{ Num(Int) }}
                   tokens Lex {{ Num: Int = "[0-9]+", }}
                   grammar G: Lex <-> E {{
                       E {{ n:Num <-> E::Num(n) where {{ requires {guard}; }}; }}
                   }}
                   test parse {{ G_parse_str("1") is Option::Some(_) }}
                   test unparse {{ G_unparse(E::Num(1)) }}"#
            )
        };
        assert_eq!(outcomes(&source("spin(n)")), [incomplete("call-fuel-exhausted"), incomplete("call-fuel-exhausted")]);
        assert_eq!(outcomes(&source(r#"undef("guard")"#)), [refused("undef:guard"), refused("undef:guard")]);
        assert_eq!(
            outcomes(&source("1 / (n - n) == 1")),
            [EvalOutcome::Finished(crate::lang::val::Val::Bool(false)), refused("unparse-failed")]
        );
    }

    #[test]
    fn relation_calls_are_refused_at_run_time() {
        use crate::lang::core_ir::{CalleeTarget, Expr};
        fn retarget(e: &mut Expr) {
            if let Expr::Call { target, callee, .. } = e
                && callee == "stand_in"
            {
                *target = CalleeTarget::Law("near".to_owned());
                "near".clone_into(callee);
            }
            crate::lang::core_ir::for_each_child_mut(e, &mut retarget);
        }
        let core = crate::lang::elaborate_spec(
            r#"#[proof_only] relation near(a: Int);
               fn stand_in(a: Int) -> Bool { true }
               enum E { Num(Int) }
               tokens Lex { Num: Int = "[0-9]+", }
               grammar G: Lex <-> E {
                   E { n:Num <-> E::Num(n) where { requires stand_in(n); }; }
               }
               test direct { stand_in(1) }
               test guard { G_parse_str("1") is Option::Some(_) }"#,
        )
        .expect("valid spec")
        .try_reseal(|core| {
            for t in &mut core.tests {
                retarget(&mut t.body);
            }
            for guard in core
                .grammars
                .iter_mut()
                .flat_map(|g| &mut g.nonterms)
                .flat_map(|n| &mut n.rules)
                .filter_map(|r| r.guard.as_mut())
            {
                retarget(guard);
            }
        })
        .expect("resealed");
        let got: Vec<_> = eval_program_all_tests(&core).into_iter().map(|(_, o)| o).collect();
        assert_eq!(
            got,
            [refused("proof-only-relation-in-exec"), refused("proof-only-relation-in-exec")]
        );
    }

    mod tail_moves {
        use super::super::super::{Env, function_world};
        use super::super::{LocalUses, TailStep, eval_tail_body};
        use super::{EvalOutcome, outcomes};
        use crate::lang::core_ir::{
            BuiltinOp, CalleeTarget, CoreProgram, CoreTy, Expr, HandleArm, HookBind, IntWidth, Pat,
            QualTarget, QueryClause, StatePat, VarId,
        };
        use crate::lang::val::{FixedIntTag, ListVal, Val};
        use std::collections::BTreeMap;

        fn var(id: u32) -> VarId {
            VarId {
                id,
                name_hint: format!("v{id}"),
            }
        }

        fn read(id: u32) -> Expr {
            Expr::Var(var(id), CoreTy::Unit)
        }

        fn unit() -> Box<Expr> {
            Box::new(Expr::Unit(CoreTy::Unit))
        }

        fn single(args: &[Expr]) -> Vec<u32> {
            LocalUses::single_use_ids(args).collect()
        }

        fn u8s(ns: impl IntoIterator<Item = i128>) -> Val {
            Val::List(ns.into_iter().map(|n| Val::Int(IntWidth::U8, n)).collect())
        }

        fn core(src: &str) -> CoreProgram {
            crate::lang::elaborate_spec(src).unwrap_or_else(|e| panic!("{e}\n{src}"))
        }

        fn tail_args(program: &CoreProgram, body: &Expr, env: &mut Env) -> Vec<Val> {
            let world = function_world(program, &BTreeMap::new());
            match eval_tail_body(body, "go", &world, env) {
                TailStep::SelfTailCall(vals, _) => vals,
                TailStep::Done(_) => panic!("expected a self tail call"),
            }
        }

        #[test]
        fn pushed_accumulator_stays_unique_and_is_not_copied() {
            let program = core(
                "partial fn go(n: U64, acc: List<U8>) -> List<U8> { go(n + 1, List::push(acc, 7)) }",
            );
            let f = &program.fns[0];
            let mut args = vec![Val::Int(IntWidth::U64, 0), Val::List(ListVal::new())];
            let mut buffers = 0;
            for i in 0..5_000_usize {
                let mut env = Env::new();
                let mut before = None;
                for (p, v) in f.params.iter().zip(args) {
                    if let Val::List(xs) = &v {
                        before = Some(xs.as_ptr());
                    }
                    env.insert(p.id, v);
                }
                args = tail_args(&program, &f.body, &mut env);
                let Val::List(xs) = &args[1] else {
                    panic!("expected a list");
                };
                assert!(xs.is_unique());
                assert_eq!(xs.fixed_tag(), Some(FixedIntTag::U8));
                assert_eq!(xs.len(), i + 1);
                buffers += usize::from(before != Some(xs.as_ptr()));
            }
            assert!(buffers <= 16, "{buffers} buffers for 5000 pushes");
        }

        #[test]
        fn long_push_loop_returns_every_element() {
            let got = outcomes(
                "partial fn go(n: U64, acc: List<U8>) -> List<U8> {
                     if n == 20000 { acc } else { go(n + 1, List::push(acc, U64::to_u8(n % 256))) }
                 }
                 test t { go(0, []) }",
            );
            assert_eq!(got, [EvalOutcome::Finished(u8s((0..20_000).map(|n| n % 256)))]);
        }

        #[test]
        fn accumulator_read_again_in_the_arguments_keeps_its_value() {
            let sum = "List::fold(acc, 0, |s, x| s + x)";
            for (extra, want) in [
                (sum, 6),
                ("if (forall x in acc. x < 9) { 1 } else { 0 }", 1),
                ("if (exists x in acc. x == 3) { 1 } else { 0 }", 1),
                ("U64::to_u8(List::len(acc))", 3),
                ("List::fold([1, 1], 0, |s, _| s + List::fold(acc, 0, |t, x| t + x))", 12),
            ] {
                for (args, last, r) in [
                    (format!("List::push(acc, 4), {extra}"), 4, want),
                    (format!("List::push(acc, {extra}), 0"), want, 0),
                ] {
                    let got = outcomes(&format!(
                        "partial fn go(stop: Bool, acc: List<U8>, r: U8) -> (List<U8>, U8) {{
                             if stop {{ (acc, r) }} else {{ go(true, {args}) }}
                         }}
                         test t {{ go(false, [1, 2, 3], 0) }}"
                    ));
                    assert_eq!(
                        got,
                        [EvalOutcome::Finished(Val::Tuple(
                            Box::new(u8s([1, 2, 3, last])),
                            Box::new(Val::Int(IntWidth::U8, r)),
                        ))],
                        "{args}"
                    );
                }
            }
        }

        #[test]
        fn repeated_scopes_disqualify_even_one_read() {
            let list = |b: Expr| Box::new(b);
            let quantifier = |list_id: u32, pred: Expr| Expr::Quantifier {
                universal: true,
                var: var(9),
                list_id: var(list_id),
                pred: Box::new(pred),
                result_ty: CoreTy::Bool,
            };
            let fold = |xs: Expr, init: Expr, body: Expr| Expr::ListFold {
                list: list(xs),
                init: list(init),
                acc_var: var(8),
                elem_var: var(9),
                body: list(body),
                result_ty: CoreTy::Unit,
            };
            let temporal = |trace: Expr, clause: QueryClause, then_br: Expr, else_br: Expr| {
                Expr::TemporalMatch {
                    trace: Box::new(trace),
                    s1: var(6),
                    mid: var(7),
                    s2: var(8),
                    clauses: vec![clause],
                    then_br: Box::new(then_br),
                    else_br: Box::new(else_br),
                    result_ty: CoreTy::Unit,
                }
            };
            let ok = || QueryClause::Requires(*unit());
            let hook = |e: Expr| HookBind {
                hook: "H".into(),
                op: "o".into(),
                args: vec![*unit()],
                result: e,
            };
            let init = |e: Expr, h: Expr| Expr::MachineInit {
                generic_args: Vec::new(),
                machine: "M".into(),
                fields: vec![("f".into(), e)],
                hook_binds: vec![hook(h)],
                result_ty: CoreTy::Unit,
            };
            let run = |e: Expr, arg: Expr| Expr::MachineRun {
                generic_args: Vec::new(),
                machine: "M".into(),
                fields: vec![("f".into(), e)],
                handle_arms: vec![HandleArm {
                    state_pat: StatePat::Tuple("S".into(), vec![Pat::Bind(var(9))]),
                    rule_name: "r".into(),
                    arg,
                    captures: Vec::new(),
                }],
                hook_binds: Vec::new(),
                result_ty: CoreTy::Unit,
            };
            for e in [
                quantifier(1, *unit()),
                quantifier(5, read(1)),
                fold(read(1), *unit(), *unit()),
                fold(*unit(), read(1), *unit()),
                fold(*unit(), *unit(), read(1)),
                temporal(read(1), ok(), *unit(), *unit()),
                temporal(*unit(), ok(), read(1), *unit()),
                temporal(*unit(), ok(), *unit(), read(1)),
                temporal(*unit(), QueryClause::Requires(read(1)), *unit(), *unit()),
                temporal(
                    *unit(),
                    QueryClause::RequiresForall {
                        var: var(9),
                        list_id: var(1),
                        pred: *unit(),
                    },
                    *unit(),
                    *unit(),
                ),
                temporal(*unit(), QueryClause::Let(Pat::EqVar(var(1)), *unit()), *unit(), *unit()),
                init(read(1), *unit()),
                init(*unit(), read(1)),
                run(read(1), *unit()),
                run(*unit(), read(1)),
            ] {
                assert!(!single(std::slice::from_ref(&e)).contains(&1), "{e:?}");
                assert_eq!(single(&[read(2), e.clone(), read(1)]), [2], "{e:?}");
            }
            assert_eq!(single(&[fold(*unit(), *unit(), read(9)), read(9)]), [9]);
            assert_eq!(single(&[run(*unit(), read(9)), read(9)]), [9]);
        }

        #[test]
        fn pattern_equality_is_a_read_and_inner_binders_are_not() {
            let is = |pat: Pat| Expr::IsPat {
                expr: unit(),
                pat,
                result_ty: CoreTy::Bool,
            };
            assert_eq!(single(&[read(1)]), [1]);
            assert!(single(&[read(1), read(1)]).is_empty());
            for pat in [
                Pat::EqVar(var(1)),
                Pat::At(var(1), Box::new(Pat::Wild)),
                Pat::Some(Box::new(Pat::Or(Box::new(Pat::Bind(var(1))), Box::new(Pat::EqVar(var(1)))))),
            ] {
                assert!(single(&[read(1), is(pat)]).is_empty());
            }
            let shadow = |body: Expr| Expr::Let {
                pat: Pat::Bind(var(1)),
                ty: None,
                value: unit(),
                body: Box::new(body),
                result_ty: CoreTy::Unit,
            };
            let twice = Expr::Tuple(Box::new(read(1)), Box::new(read(1)), CoreTy::Unit);
            assert_eq!(single(&[shadow(twice), read(1)]), [1]);
        }

        #[test]
        fn shadowed_slot_is_not_moved_in_place_of_the_outer_one() {
            let program = core("partial fn go(a: (U8, U8), b: List<U8>) -> U8 { go(a, b) }");
            let inner = Expr::Let {
                pat: Pat::Bind(var(1)),
                ty: None,
                value: Box::new(Expr::Bool(true, CoreTy::Bool)),
                body: Box::new(Expr::Tuple(
                    Box::new(read(1)),
                    Box::new(read(1)),
                    CoreTy::Unit,
                )),
                result_ty: CoreTy::Unit,
            };
            let push = Expr::QualCall {
                ns: "List".into(),
                owner: None,
                op: "push".into(),
                builtin: Some(BuiltinOp::ListPush),
                target: QualTarget::Builtin(BuiltinOp::ListPush),
                args: Some(vec![read(1), Expr::Bool(false, CoreTy::Bool)]),
                result_ty: CoreTy::Unit,
            };
            let call = Expr::Call {
                generic_args: Vec::new(),
                builtin: None,
                target: CalleeTarget::Fn("go".into()),
                callee: "go".into(),
                args: vec![inner, push],
                result_ty: CoreTy::Unit,
            };
            let mut env = Env::new();
            env.insert(1, u8s([5]));
            let got = tail_args(&program, &call, &mut env);
            let yes = || Box::new(Val::Bool(true));
            assert_eq!(got[0], Val::Tuple(yes(), yes()));
            assert_eq!(
                got[1],
                Val::List(vec![Val::Int(IntWidth::U8, 5), Val::Bool(false)].into())
            );
            assert_eq!(env.get(1), Some(&Val::Unit));
        }

        #[test]
        fn field_chains_leave_their_root_intact() {
            let got = outcomes(
                "struct In { b: List<U8>, t: (U8, U8) }
                 struct Out { a: In, c: U8 }
                 partial fn go(stop: Bool, s: Out, xs: List<U8>) -> (Out, List<U8>) {
                     if stop { (s, xs) } else { go(true, s, List::push(s.a.b, s.a.t.1)) }
                 }
                 fn one(s: Out) -> U8 { s.a.t.0 }
                 fn ends(s: Out) -> (U8, U8) { (s.a.b.first, s.a.b.last) }
                 fn mk() -> Out { new Out { a: new In { b: [1, 2], t: (3, 4) }, c: 5 } }
                 test same { go(false, mk(), []).0 == mk() }
                 test leaf { go(false, mk(), []).1 }
                 test tuple { one(mk()) }
                 test ends { ends(mk()) }
                 test empty { ends(new Out { a: new In { b: [], t: (3, 4) }, c: 5 }) }",
            );
            let int = |n| Val::Int(IntWidth::U8, n);
            assert_eq!(
                got,
                [
                    EvalOutcome::Finished(Val::Bool(true)),
                    EvalOutcome::Finished(u8s([1, 2, 4])),
                    EvalOutcome::Finished(int(3)),
                    EvalOutcome::Finished(Val::Tuple(Box::new(int(1)), Box::new(int(2)))),
                    super::refused("missing-field"),
                ]
            );
        }
    }

    fn u64_pair(a: u64, b: u64) -> EvalOutcome {
        use crate::lang::core_ir::IntWidth;
        use crate::lang::val::Val;
        EvalOutcome::Finished(Val::Tuple(
            Box::new(Val::Int(IntWidth::U64, i128::from(a))),
            Box::new(Val::Int(IntWidth::U64, i128::from(b))),
        ))
    }

    const CALC_GRAMMAR: &str = r#"
        enum CExpr { Num(Int), Add(CExpr, CExpr) }
        tokens CalcLex {
            #[skip] Ws = "[ \t\r\n]+",
            Num: Int = "[0-9]+",
        }
        grammar CalcG: CalcLex <-> CExpr {
            CExpr {
                Num(n) <-> CExpr::Num(n);
                a:CExpr "+" b:CExpr <-> CExpr::Add(a, b);
                precedence { left CExpr::Add; }
            }
        }
    "#;

    const LIST_GRAMMAR: &str = r#"
        enum Item { Num(Int) }
        enum Doc { Items(List<Item>) }
        tokens ListLex {
            #[skip] Ws = "[ \t\r\n]+",
            Num: Int = "[0-9]+",
        }
        grammar ListG: ListLex <-> Doc {
            Doc {
                xs:Item* <-> Doc::Items(xs);
            }
            Item {
                Num(n) ";" <-> Item::Num(n);
            }
        }
    "#;

    #[test]
    fn origin_call_fn_and_return_preserves_span_of() {
        let spec = format!(
            "{CALC_GRAMMAR}
             fn id_expr(e: CExpr) -> CExpr {{ e }}
             fn span_pair(a: CExpr, b: CExpr) -> (U64, U64) {{
                 let b2 = id_expr(b);
                 (span_of(a).start, span_of(b2).end)
             }}
             test t {{
                 match CalcG_parse_cst(\"10 + 200\") {{
                     Option::Some(cst) => match cst.ast {{
                         CExpr::Add(a, b) => span_pair(a, b),
                         _ => (0, 0),
                     }},
                     Option::None => (0, 0),
                 }}
             }}"
        );
        assert_eq!(outcomes(&spec), vec![u64_pair(0, 8)]);
    }

    #[test]
    fn origin_self_tail_call_preserves_span_of() {
        let spec = format!(
            "{CALC_GRAMMAR}
             fn leftmost_span(e: CExpr) -> (U64, U64) {{
                 match e {{
                     CExpr::Add(a, _) => leftmost_span(a),
                     _ => (span_of(e).start, span_of(e).end),
                 }}
             }}
             test t {{
                 match CalcG_parse_cst(\"100 + 20 + 3\") {{
                     Option::Some(cst) => leftmost_span(cst.ast),
                     Option::None => (0, 0),
                 }}
             }}"
        );
        assert_eq!(outcomes(&spec), vec![u64_pair(0, 3)]);
    }

    #[test]
    fn origin_mapping_and_query_preserve_span_of() {
        let spec = format!(
            "{CALC_GRAMMAR}
             enum Wrap {{ Box(CExpr) }}
             mapping wrap_expr : CExpr <-> Wrap {{
                 e <-> Wrap::Box(e),
             }}
             query query_span(e: CExpr) -> (U64, U64) {{
                 (span_of(e).start, span_of(e).end)
             }}
             test mapping_roundtrip {{
                 match CalcG_parse_cst(\"10 + 200\") {{
                     Option::Some(cst) => match cst.ast {{
                         CExpr::Add(_, b) => match wrap_expr_decode(b) {{
                             Option::Some(wrapped) => {{
                                 let back = wrap_expr_encode(wrapped);
                                 (span_of(back).start, span_of(back).end)
                             }},
                             Option::None => (0, 0),
                         }},
                         _ => (0, 0),
                     }},
                     Option::None => (0, 0),
                 }}
             }}
             test query_arg {{
                 match CalcG_parse_cst(\"10 + 200\") {{
                     Option::Some(cst) => match cst.ast {{
                         CExpr::Add(_, b) => query_span(b),
                         _ => (0, 0),
                     }},
                     Option::None => (0, 0),
                 }}
             }}"
        );
        assert_eq!(outcomes(&spec), vec![u64_pair(5, 8), u64_pair(5, 8)]);
    }

    #[test]
    fn origin_list_fold_preserves_elem_and_acc_span_of() {
        let spec = format!(
            "{LIST_GRAMMAR}
             test fold_elem_spans {{
                 match ListG_parse_cst(\"10; 200; 3000;\") {{
                     Option::Some(cst) => match cst.ast {{
                         Doc::Items(xs) => List::fold(xs, (0, 0), |acc, item| (acc.0 + span_of(item).start, acc.1 + span_of(item).end)),
                     }},
                     Option::None => (0, 0),
                 }}
             }}
             test fold_acc_last {{
                 match ListG_parse_cst(\"10; 200; 3000;\") {{
                     Option::Some(cst) => match cst.ast {{
                         Doc::Items(xs) => {{
                             let picked = List::fold(xs, xs.first, |acc, item| item);
                             (span_of(picked).start, span_of(picked).end)
                         }},
                     }},
                     Option::None => (0, 0),
                 }}
             }}
             test fold_acc_kept {{
                 match ListG_parse_cst(\"10; 200; 3000;\") {{
                     Option::Some(cst) => match cst.ast {{
                         Doc::Items(xs) => {{
                             let kept = List::fold(xs, xs.first, |acc, _| acc);
                             (span_of(kept).start, span_of(kept).end)
                         }},
                     }},
                     Option::None => (0, 0),
                 }}
             }}"
        );
        // "10; 200; 3000;" => 10;: 0..3, 200;: 4..8, 3000;: 9..14 => starts sum = 13, ends sum = 25
        assert_eq!(
            outcomes(&spec),
            vec![u64_pair(13, 25), u64_pair(9, 14), u64_pair(0, 3)]
        );
    }

    #[test]
    fn origin_struct_ctor_struct_tuple_and_field_projections_span_of() {
        let spec = format!(
            "{CALC_GRAMMAR}
             struct Pair {{ lhs: CExpr, rhs: CExpr }}
             enum Tagged {{ Both {{ x: CExpr, y: CExpr }} }}
             test struct_pat_and_field {{
                 match CalcG_parse_cst(\"10 + 200\") {{
                     Option::Some(cst) => match cst.ast {{
                         CExpr::Add(a, b) => {{
                             let p = new Pair {{ lhs: a, rhs: b }};
                             let Pair {{ lhs, rhs: r }} = p;
                             (span_of(lhs).start + span_of(p.lhs).end, span_of(r).start + span_of(p.rhs).end)
                         }},
                         _ => (0, 0),
                     }},
                     Option::None => (0, 0),
                 }}
             }}
             test struct_update_origin {{
                 match CalcG_parse_cst(\"10 + 200\") {{
                     Option::Some(cst) => match cst.ast {{
                         CExpr::Add(a, b) => {{
                             let p = new Pair {{ lhs: a, rhs: b }};
                             let p2 = new Pair {{ ..p, lhs: b }};
                             (span_of(p2.lhs).start, span_of(p2.rhs).end)
                         }},
                         _ => (0, 0),
                     }},
                     Option::None => (0, 0),
                 }}
             }}
             test ctor_struct_pat {{
                 match CalcG_parse_cst(\"10 + 200\") {{
                     Option::Some(cst) => match cst.ast {{
                         CExpr::Add(a, b) => {{
                             let t = Tagged::Both {{ x: a, y: b }};
                             match t {{
                                 Tagged::Both {{ x, y: yr }} => (span_of(x).end, span_of(yr).start),
                             }}
                         }},
                         _ => (0, 0),
                     }},
                     Option::None => (0, 0),
                 }}
             }}
             test tuple_projection_and_pat {{
                 match CalcG_parse_cst(\"10 + 200\") {{
                     Option::Some(cst) => match cst.ast {{
                         CExpr::Add(a, b) => {{
                             let pair = (a, b);
                             let (p0, p1) = pair;
                             (span_of(pair.0).end + span_of(p0).start, span_of(pair.1).start + span_of(p1).end)
                         }},
                         _ => (0, 0),
                     }},
                     Option::None => (0, 0),
                 }}
             }}"
        );
        // a = 0..2, b = 5..8
        assert_eq!(
            outcomes(&spec),
            vec![
                u64_pair(2, 13),
                u64_pair(5, 8),
                u64_pair(2, 5),
                u64_pair(2, 13),
            ]
        );
    }

    #[test]
    fn origin_list_cons_tail_and_first_last_span_of() {
        let spec = format!(
            "{LIST_GRAMMAR}
             test list_cons_tail {{
                 match ListG_parse_cst(\"10; 200; 3000;\") {{
                     Option::Some(cst) => match cst.ast {{
                         Doc::Items(xs) => match xs {{
                             [h, tail @ ..] => match tail {{
                                 [h2, tail2 @ ..] => (span_of(tail).start + span_of(h).start, span_of(tail).end + span_of(h2).start + span_of(tail2).start),
                                 _ => (0, 0),
                             }},
                             _ => (0, 0),
                         }},
                     }},
                     Option::None => (0, 0),
                 }}
             }}
             test list_first_last {{
                 match ListG_parse_cst(\"10; 200; 3000;\") {{
                     Option::Some(cst) => match cst.ast {{
                         Doc::Items(xs) => (span_of(xs.first).end, span_of(xs.last).start),
                     }},
                     Option::None => (0, 0),
                 }}
             }}"
        );
        // "10; 200; 3000;": h=0..3, tail=4..14, h2=4..8, tail2=9..14
        // list_cons_tail: (4 + 0, 14 + 4 + 9) = (4, 27)
        // list_first_last: (3, 9)
        assert_eq!(outcomes(&spec), vec![u64_pair(4, 27), u64_pair(3, 9)]);
    }

    #[test]
    fn origin_result_err_stack_capture_span_of() {
        let spec = format!(
            "{CALC_GRAMMAR}
             fn fail_plain() -> Result<Int, Str> {{ Result::Err(\"plain\") }}
             fn check_leaf(e: CExpr) -> Result<Int, Str> {{
                 match e {{
                     CExpr::Num(n) => if n > 100 {{ Result::Err(\"too-big\") }} else {{ Result::Ok(n) }},
                     CExpr::Add(a, b) => {{
                         let x = check_leaf(a)?;
                         let y = check_leaf(b)?;
                         Result::Ok(x + y)
                     }},
                 }}
             }}
             fn check_via_try(e: CExpr) -> Result<Int, Str> {{
                 let n = fail_plain()?;
                 Result::Ok(n)
             }}
             test direct_err_stack_origin {{
                 match CalcG_parse_cst(\"10 + 200\") {{
                     Option::Some(cst) => match cst.ast {{
                         CExpr::Add(_, b) => {{
                             let r = check_leaf(b);
                             (span_of(r).start, span_of(r).end)
                         }},
                         _ => (0, 0),
                     }},
                     Option::None => (0, 0),
                 }}
             }}
             test propagated_err_captures_failing_leaf_span {{
                 match CalcG_parse_cst(\"10 + 200\") {{
                     Option::Some(cst) => {{
                         let r = check_leaf(cst.ast);
                         (span_of(r).start, span_of(r).end)
                     }},
                     Option::None => (0, 0),
                 }}
             }}
             test try_on_originless_err_captures_enclosing_fn_origin {{
                 match CalcG_parse_cst(\"10 + 200\") {{
                     Option::Some(cst) => match cst.ast {{
                         CExpr::Add(_, b) => {{
                             let r = check_via_try(b);
                             (span_of(r).start, span_of(r).end)
                         }},
                         _ => (0, 0),
                     }},
                     Option::None => (0, 0),
                 }}
             }}
             test direct_payload_origin_in_err {{
                 match CalcG_parse_cst(\"10 + 200\") {{
                     Option::Some(cst) => match cst.ast {{
                         CExpr::Add(a, _) => {{
                             let r: Result<Int, CExpr> = Result::Err(a);
                             (span_of(r).start, span_of(r).end)
                         }},
                         _ => (0, 0),
                     }},
                     Option::None => (0, 0),
                 }}
             }}"
        );
        assert_eq!(
            outcomes(&spec),
            vec![
                u64_pair(5, 8),
                u64_pair(5, 8),
                u64_pair(5, 8),
                u64_pair(0, 2),
            ]
        );
    }

    #[test]
    fn origin_list_tail_destructuring_is_linear_on_2000_elements() {
        let mut input = String::new();
        let mut expected_starts: u64 = 0;
        let mut expected_ends: u64 = 0;
        for i in 0..2_000u64 {
            let item = format!("{i};");
            let s = u64::try_from(input.len()).expect("len fits u64");
            let e = s + u64::try_from(item.len()).expect("len fits u64");
            expected_starts += s;
            expected_ends += e;
            input.push_str(&item);
            input.push(' ');
        }
        let spec = format!(
            "{LIST_GRAMMAR}
             partial fn walk(xs: List<Item>, acc: (U64, U64)) -> (U64, U64) {{
                 match xs {{
                     [] => acc,
                     [h, tail @ ..] => walk(tail, (acc.0 + span_of(h).start, acc.1 + span_of(h).end)),
                 }}
             }}
             test big_list_tail {{
                 match ListG_parse_cst(\"{input}\") {{
                     Option::Some(cst) => match cst.ast {{
                         Doc::Items(xs) => walk(xs, (0, 0)),
                     }},
                     Option::None => (0, 0),
                 }}
             }}"
        );
        assert_eq!(
            outcomes(&spec),
            vec![u64_pair(expected_starts, expected_ends)]
        );
    }

    #[test]
    fn origin_quantifiers_propagate_element_spans_and_clear_last_node_id() {
        let spec = format!(
            "{LIST_GRAMMAR}
             test forall_exists_span_of {{
                 match ListG_parse_cst(\"10; 200; 3000;\") {{
                     Option::Some(cst) => match cst.ast {{
                         Doc::Items(xs) => {{
                             let all_pos = (forall it in xs. span_of(it).end > span_of(it).start);
                             let has_mid = (exists it in xs. span_of(it).start == 4 && span_of(it).end == 8);
                             let leaked = span_of(all_pos).end;
                             let ok: U64 = if all_pos && has_mid {{ 1 }} else {{ 0 }};
                             (ok, leaked)
                         }},
                     }},
                     Option::None => (0, 99),
                 }}
             }}"
        );
        assert_eq!(outcomes(&spec), vec![u64_pair(1, 0)]);
    }
}
