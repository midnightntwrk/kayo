#![forbid(unsafe_code)]
//! Machine initialization, rule/step execution loop, typestate matching, and `handle` arms.

use super::expr::eval_expr;
use super::pattern::{match_field_pats, match_pat};
use super::stdlib::coerce_type;
use super::{Env, EvalFlow, StepFlow, StepResult, Val, World, with_mode};
use crate::lang::core_ir::CoreMachine;
use crate::lang::core_ir::{
    Expr, FieldPat, HandleArm, Pat, RuleDecl, StatePat, StateTrans, TypeExpr, WhereClause,
};
use crate::lang::u256::KayoU256;
use std::collections::BTreeMap;

pub(super) fn init_machine_state(m: &CoreMachine) -> Val {
    match m.states.first() {
        Some(v) => Val::Ctor(m.name.clone(), v.name.clone(), Vec::new()),
        None => Val::Unit,
    }
}

pub(super) fn eval_init_tapes(
    fields: &[(String, Expr)],
    m: &CoreMachine,
    w: &World<'_>,
    env: &Env,
) -> Result<BTreeMap<String, Val>, String> {
    let mut out = BTreeMap::new();
    for (k, e) in fields {
        let v = match eval_expr(e, w, env) {
            EvalFlow::Ok(val) => val,
            EvalFlow::Refused(r) => return Err(r),
            _ => return Err("init-tape-eval-error".to_owned()),
        };
        let coerced = if let Some(t) = m.tapes.iter().find(|t| t.name == *k) {
            coerce_type(&t.ty, v)
        } else {
            v
        };
        out.insert(k.clone(), coerced);
    }
    Ok(out)
}

pub(super) fn run_machine_loop(
    m: &CoreMachine,
    mut tapes: BTreeMap<String, Val>,
    mut cur_st: Val,
    handle_arms: &[HandleArm],
    mut trace: Vec<Val>,
    fuel: usize,
    w: &World<'_>,
) -> EvalFlow {
    let rule_world = with_mode(w, 1);
    for _ in 0..fuel {
        match try_auto_rules(m, &tapes, &cur_st, &rule_world) {
            StepFlow::Stepped(step) => {
                tapes = step.tapes;
                cur_st = step.state;
                trace.push(Val::Step {
                    machine: m.name.clone(),
                    tapes: tapes.clone(),
                    state: Box::new(cur_st.clone()),
                    event: Box::new(step.event),
                });
            }
            StepFlow::Refused(r) => return EvalFlow::Refused(r),
            StepFlow::Incomplete(r) => return EvalFlow::Incomplete(r),
            StepFlow::Stuck => {
                if handle_arms.is_empty() {
                    return EvalFlow::Ok(Val::List(trace));
                }
                match try_handle_arms(handle_arms, m, &tapes, &cur_st, w) {
                    StepFlow::Stepped(step) => {
                        tapes = step.tapes;
                        cur_st = step.state;
                        trace.push(Val::Step {
                            machine: m.name.clone(),
                            tapes: tapes.clone(),
                            state: Box::new(cur_st.clone()),
                            event: Box::new(step.event),
                        });
                    }
                    StepFlow::Stuck => return EvalFlow::Ok(Val::List(trace)),
                    StepFlow::Refused(r) => return EvalFlow::Refused(r),
                    StepFlow::Incomplete(r) => return EvalFlow::Incomplete(r),
                }
            }
        }
    }
    EvalFlow::Incomplete(format!("fuel-exhausted:{fuel}"))
}

pub(super) fn pat_quick_matches(pat: &Pat, val: &Val) -> bool {
    match (pat, val) {
        (
            Pat::Wild
            | Pat::Bind(_)
            | Pat::EqVar(_)
            | Pat::Struct { .. }
            | Pat::Bits(_)
            | Pat::BigInt(_),
            _,
        )
        | (Pat::None, Val::None) => true,
        (Pat::At(_, p), v) => pat_quick_matches(p, v),
        (Pat::Or(p1, p2), v) => pat_quick_matches(p1, v) || pat_quick_matches(p2, v),
        (Pat::Bool(b1), Val::Bool(b2)) => b1 == b2,
        (Pat::Int(n), Val::Z(m)) => *m == (*n).into(),
        (Pat::Int(n), Val::Int(_, m)) => n == m,
        (Pat::Int(n), Val::U256(u)) => KayoU256::from_i128(*n) == Some(*u),
        (Pat::Float(crate::lang::core_ir::FloatWidth::F32, bits), Val::F32(x)) => {
            u64::from(x.to_bits()) == *bits
        }
        (Pat::Float(crate::lang::core_ir::FloatWidth::F64, bits), Val::F64(x)) => {
            x.to_bits() == *bits
        }
        (Pat::Str(s1), Val::Str(s2)) => s1 == s2,
        (Pat::Some(p), Val::Some(v)) | (Pat::Ok(p), Val::Ok(v)) | (Pat::Err(p), Val::Err(v)) => {
            pat_quick_matches(p, v)
        }
        (Pat::Tuple(p1, p2), Val::Tuple(v1, v2)) => {
            pat_quick_matches(p1, v1) && pat_quick_matches(p2, v2)
        }
        (
            Pat::Ctor {
                enum_name: e1,
                variant: v1,
                args: ps,
                ..
            },
            Val::Ctor(e2, v2, vs),
        ) => {
            e1 == e2
                && v1 == v2
                && ps.len() == vs.len()
                && ps.iter().zip(vs).all(|(p, v)| pat_quick_matches(p, v))
        }
        (
            Pat::CtorStruct {
                enum_name: e1,
                variant: v1,
                fields: fps,
                ..
            },
            Val::CtorStruct(e2, v2, map),
        ) => {
            e1 == e2
                && v1 == v2
                && fps.iter().all(|fp| match fp {
                    FieldPat::Rest => true,
                    FieldPat::Named(f, p) => map.get(f).is_some_and(|v| pat_quick_matches(p, v)),
                    FieldPat::Shorthand(f) => map.contains_key(&f.name_hint),
                })
        }
        (Pat::ListEmpty, Val::List(vs)) => vs.is_empty(),
        (Pat::ListSingle(p), Val::List(vs)) => vs.len() == 1 && pat_quick_matches(p, &vs[0]),
        (Pat::ListCons { head, tail, .. }, Val::List(vs)) => {
            !vs.is_empty()
                && pat_quick_matches(head, &vs[0])
                && match tail.as_ref() {
                    Pat::ListEmpty => vs.len() == 1,
                    Pat::ListSingle(p) => vs.len() == 2 && pat_quick_matches(p, &vs[1]),
                    Pat::ListCons { head: h2, .. } => {
                        vs.len() >= 2 && pat_quick_matches(h2, &vs[1])
                    }
                    _ => true,
                }
        }
        _ => false,
    }
}

pub(super) fn try_auto_rules(
    m: &CoreMachine,
    tapes: &BTreeMap<String, Val>,
    cur_st: &Val,
    w: &World<'_>,
) -> StepFlow {
    for r in &m.rules {
        if r.has_input_parens || r.input.is_some() {
            continue;
        }
        let quick_ok = r.diffs.iter().all(|d| {
            tapes
                .get(&d.tape)
                .is_some_and(|tv| pat_quick_matches(&d.pat, tv))
        });
        if !quick_ok {
            continue;
        }
        match try_one_rule(m, r, tapes, cur_st, Env::new(), w) {
            StepFlow::Stuck => {}
            other => return other,
        }
    }
    StepFlow::Stuck
}

pub(super) fn try_handle_arms(
    arms: &[HandleArm],
    m: &CoreMachine,
    tapes: &BTreeMap<String, Val>,
    cur_st: &Val,
    w: &World<'_>,
) -> StepFlow {
    let w2 = with_mode(w, 2);
    for arm in arms {
        if let Some(bind_env) = match_state_pat(&arm.state_pat, &m.name, cur_st, &Env::new()) {
            let arg_v = match eval_expr(&arm.arg, &w2, &bind_env) {
                EvalFlow::Ok(v) => v,
                EvalFlow::Refused(r) => return StepFlow::Refused(r),
                EvalFlow::Incomplete(r) => return StepFlow::Incomplete(r),
                _ => return StepFlow::Refused("handle-arg-eval-error".to_owned()),
            };
            return invoke_input_rule(m, &arm.rule_name, vec![arg_v], tapes, cur_st, w);
        }
    }
    StepFlow::Stuck
}

pub(super) fn invoke_input_rule(
    m: &CoreMachine,
    rule_name: &str,
    arg_vals: Vec<Val>,
    tapes: &BTreeMap<String, Val>,
    cur_st: &Val,
    w: &World<'_>,
) -> StepFlow {
    let Some(rule) = m
        .rules
        .iter()
        .find(|r| r.name == rule_name && (r.has_input_parens || r.input.is_some()))
    else {
        return StepFlow::Refused("unknown-input-rule".to_owned());
    };
    let mut params: Vec<(&String, &TypeExpr)> = Vec::new();
    if let Some((pname, pty)) = &rule.input {
        params.push((pname, pty));
    }
    for (pname, pty) in &rule.extra_inputs {
        params.push((pname, pty));
    }
    if params.len() != arg_vals.len() {
        return StepFlow::Refused("input-rule-arity-mismatch".to_owned());
    }
    let mut init_env = Env::new();
    for ((pname, pty), arg_v) in params.into_iter().zip(arg_vals) {
        init_env.insert(rule.inputs[pname], coerce_type(pty, arg_v));
    }
    let rule_world = with_mode(w, 1);
    match try_one_rule(m, rule, tapes, cur_st, init_env, &rule_world) {
        StepFlow::Stuck => StepFlow::Refused("input-rule-not-enabled".to_owned()),
        other => other,
    }
}

pub(super) fn match_state_pat(sp: &StatePat, mname: &str, cur_st: &Val, env: &Env) -> Option<Env> {
    match (sp, cur_st) {
        (StatePat::Unit(s), Val::Ctor(m2, s2, vs)) if mname == m2 && s == s2 && vs.is_empty() => {
            Some(env.clone())
        }
        (StatePat::Tuple(s, ps), Val::Ctor(m2, s2, vs))
            if mname == m2 && s == s2 && ps.len() == vs.len() =>
        {
            let mut cur = env.clone();
            for (p, v) in ps.iter().zip(vs) {
                cur = match_pat(p, v, &cur)?;
            }
            Some(cur)
        }
        (StatePat::Struct(s, fps), Val::CtorStruct(m2, s2, fm)) if mname == m2 && s == s2 => {
            match_field_pats(fps, fm, env)
        }
        _ => None,
    }
}

pub(super) fn eval_next_state(
    st: Option<&StateTrans>,
    machine: &CoreMachine,
    cur_st: &Val,
    w: &World<'_>,
    env: &Env,
) -> EvalFlow {
    let Some(trans) = st else {
        return EvalFlow::Ok(cur_st.clone());
    };
    eval_state_expr(&trans.to, machine, w, env)
}

pub(super) fn eval_state_expr(
    se: &Expr,
    machine: &CoreMachine,
    w: &World<'_>,
    env: &Env,
) -> EvalFlow {
    match se {
        Expr::QualCall {
            op: s, args: None, ..
        } => EvalFlow::Ok(Val::Ctor(machine.name.clone(), s.clone(), Vec::new())),
        Expr::QualCall {
            op: s,
            args: Some(es),
            ..
        } => {
            let mut vs = Vec::with_capacity(es.len());
            for (e, ty) in es.iter().zip(machine.state_tuple(s)) {
                match eval_expr(e, w, env) {
                    EvalFlow::Ok(v) => vs.push(coerce_type(ty, v)),
                    other => return other,
                }
            }
            EvalFlow::Ok(Val::Ctor(machine.name.clone(), s.clone(), vs))
        }
        Expr::CtorStruct {
            variant: s, fields, ..
        } => {
            let mut fm = BTreeMap::new();
            for (k, e) in fields {
                match eval_expr(e, w, env) {
                    EvalFlow::Ok(v) => {
                        let Some(field) = machine.state_fields(s).iter().find(|f| f.name == *k)
                        else {
                            return EvalFlow::Refused("unknown-struct-field".into());
                        };
                        fm.insert(k.clone(), coerce_type(&field.ty, v));
                    }
                    other => return other,
                }
            }
            EvalFlow::Ok(Val::CtorStruct(machine.name.clone(), s.clone(), fm))
        }
        Expr::If {
            cond,
            then_br: then_st,
            else_br: else_st,
            ..
        } => match eval_expr(cond, w, env) {
            EvalFlow::Ok(Val::Bool(true)) => eval_state_expr(then_st, machine, w, env),
            EvalFlow::Ok(Val::Bool(false)) => eval_state_expr(else_st, machine, w, env),
            EvalFlow::Ok(_) => EvalFlow::Refused("if-non-bool".to_owned()),
            other => other,
        },
        Expr::Match {
            scrutinee, arms, ..
        } => {
            let sv = match eval_expr(scrutinee, w, env) {
                EvalFlow::Ok(v) => v,
                other => return other,
            };
            for (pat, st) in arms {
                if let Some(bindings) = match_pat(pat, &sv, &Env::new()) {
                    let mut arm_env = env.clone();
                    arm_env.extend(bindings);
                    return eval_state_expr(st, machine, w, &arm_env);
                }
            }
            EvalFlow::Refused("non-exhaustive-match".to_owned())
        }
        _ => unreachable!("invalid state expression"),
    }
}

pub(super) fn try_one_rule(
    machine: &CoreMachine,
    rule: &RuleDecl,
    tapes: &BTreeMap<String, Val>,
    cur_st: &Val,
    init_env: Env,
    world: &World<'_>,
) -> StepFlow {
    // 0. Match typestate `From`
    let state = if let Some(st) = &rule.state_trans {
        let Some(e1) = match_state_pat(&st.from, &machine.name, cur_st, &Env::new()) else {
            return StepFlow::Stuck;
        };
        e1
    } else {
        Env::new()
    };

    // 1. Match all tape `before` patterns simultaneously
    let mut env = Env::new();
    for diff in &rule.diffs {
        let Some(tv) = tapes.get(&diff.tape) else {
            return StepFlow::Stuck;
        };
        let Some(e2) = match_pat(&diff.pat, tv, &env) else {
            return StepFlow::Stuck;
        };
        env = e2;
    }

    let mut scope = Env::new();
    for (n, v) in tapes {
        scope.insert(rule.inputs[n], v.clone());
    }
    scope.extend(env);
    scope.extend(state);
    scope.extend(init_env);
    let mut env = scope;
    // 2. Evaluate all `where` clauses atomically
    let mut emitted = Val::None;
    for wc in &rule.where_clauses {
        match wc {
            WhereClause::Requires(cond) => match eval_expr(cond, world, &env) {
                EvalFlow::Ok(Val::Bool(true)) => {}
                EvalFlow::Ok(Val::Bool(false)) | EvalFlow::PropNone => return StepFlow::Stuck,
                EvalFlow::Refused(reason) => return StepFlow::Refused(reason),
                EvalFlow::Incomplete(reason) => return StepFlow::Incomplete(reason),
                _ => return StepFlow::Refused("requires-non-bool".to_owned()),
            },
            WhereClause::Let(pat, expr) => match eval_expr(expr, world, &env) {
                EvalFlow::Ok(val) => {
                    let Some(e2) = match_pat(pat, &val, &Env::new()) else {
                        return StepFlow::Stuck;
                    };
                    env.extend(e2);
                }
                EvalFlow::PropNone => return StepFlow::Stuck,
                EvalFlow::Refused(reason) => return StepFlow::Refused(reason),
                EvalFlow::Incomplete(reason) => return StepFlow::Incomplete(reason),
                EvalFlow::PropErr(_) => return StepFlow::Refused("where-let-error".to_owned()),
            },
            WhereClause::Emit(ev_expr) => match eval_expr(ev_expr, world, &env) {
                EvalFlow::Ok(val) => emitted = Val::Some(Box::new(val)),
                EvalFlow::PropNone => return StepFlow::Stuck,
                EvalFlow::Refused(reason) => return StepFlow::Refused(reason),
                EvalFlow::Incomplete(reason) => return StepFlow::Incomplete(reason),
                EvalFlow::PropErr(_) => return StepFlow::Refused("emit-eval-error".to_owned()),
            },
        }
    }

    // 3. Evaluate target state + ALL `after` RHS expressions against the SAME pre-step env!
    let next_st = match eval_next_state(rule.state_trans.as_ref(), machine, cur_st, world, &env) {
        EvalFlow::Ok(s) => s,
        EvalFlow::PropNone => return StepFlow::Stuck,
        EvalFlow::Refused(reason) => return StepFlow::Refused(reason),
        EvalFlow::Incomplete(reason) => return StepFlow::Incomplete(reason),
        EvalFlow::PropErr(_) => return StepFlow::Refused("state-eval-error".to_owned()),
    };

    let mut next_tapes = tapes.clone();
    for diff in &rule.diffs {
        if let Some(after) = &diff.after {
            match eval_expr(after, world, &env) {
                EvalFlow::Ok(val) => {
                    let coerced =
                        if let Some(t) = machine.tapes.iter().find(|t| t.name == diff.tape) {
                            coerce_type(&t.ty, val)
                        } else {
                            val
                        };
                    next_tapes.insert(diff.tape.clone(), coerced);
                }
                EvalFlow::PropNone => return StepFlow::Stuck,
                EvalFlow::Refused(reason) => return StepFlow::Refused(reason),
                EvalFlow::Incomplete(reason) => return StepFlow::Incomplete(reason),
                EvalFlow::PropErr(_) => return StepFlow::Refused("after-eval-error".to_owned()),
            }
        }
    }

    *world
        .rule_hits
        .borrow_mut()
        .entry(format!("{}::{}", machine.name, rule.name))
        .or_default() += 1;
    StepFlow::Stepped(Box::new(StepResult {
        tapes: next_tapes,
        state: next_st,
        event: emitted,
    }))
}
