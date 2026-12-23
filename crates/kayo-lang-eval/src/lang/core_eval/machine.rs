#![forbid(unsafe_code)]
//! Machine initialization, rule/step execution loop, typestate matching, and `handle` arms.

use super::expr::eval_expr;
use super::pattern::{Scope, match_field_pats, match_into};
use super::stdlib::coerce_type;
use super::{Env, EvalFlow, StepFlow, StepResult, Val, World, with_mode};
use crate::lang::val::ListVal;
use crate::lang::core_ir::CoreMachine;
use crate::lang::core_ir::{
    Expr, FieldPat, HandleArm, Pat, RuleDecl, StatePat, StateTrans, TypeExpr, WhereClause,
};
use crate::lang::u256::KayoU256;
use std::collections::BTreeMap;

/// Initial state of `m`: the first state of its [`CoreMachine::state_enum`], or `()` when stateless.
pub(super) fn init_machine_state(m: &CoreMachine, machines: &[CoreMachine]) -> Val {
    match m.states.first() {
        Some(v) => Val::Ctor(m.state_enum(machines).to_owned(), v.name.clone(), Vec::new()),
        None => Val::Unit,
    }
}

/// Evaluates tape initializers in source order.
///
/// Every non-`Ok` flow propagates unchanged, so a failing `?` completes the enclosing boundary
/// and an exhausted normative limit stays `Incomplete`.
pub(super) fn eval_init_tapes(
    fields: &[(String, Expr)],
    m: &CoreMachine,
    w: &World<'_>,
    env: &mut Env,
) -> Result<BTreeMap<String, Val>, EvalFlow> {
    let mut out = BTreeMap::new();
    for (k, e) in fields {
        let v = match eval_expr(e, w, env) {
            EvalFlow::Ok(val) => val,
            other => return Err(other),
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

/// The next enabled transition of `m`: an automatic rule, else the first matching `handle` arm.
///
/// `Ok(None)` means `m` is quiescent; `Err` carries a refusal or an incomplete outcome.
pub(super) fn next_machine_step(
    m: &CoreMachine,
    tapes: &BTreeMap<String, Val>,
    cur_st: &Val,
    handle_arms: &[HandleArm],
    caller: &Env,
    rule_world: &World<'_>,
    w: &World<'_>,
) -> Result<Option<Box<StepResult>>, EvalFlow> {
    let flow = match try_auto_rules(m, tapes, cur_st, rule_world) {
        StepFlow::Stuck if handle_arms.is_empty() => return Ok(None),
        StepFlow::Stuck => try_handle_arms(handle_arms, caller, m, tapes, cur_st, w),
        other => other,
    };
    match flow {
        StepFlow::Stepped(step) => Ok(Some(step)),
        StepFlow::Stuck => Ok(None),
        StepFlow::Refused(r) => Err(EvalFlow::Refused(r)),
        StepFlow::Incomplete(r) => Err(EvalFlow::Incomplete(r)),
    }
}

/// Runs `m` to quiescence; `caller` is the environment of the `run` site, read by `handle` arms.
///
/// At most `machine_steps` transitions are taken. A run that is quiescent after exactly
/// `machine_steps` transitions is `Ok`; a transition still enabled after that is `Incomplete`.
pub(super) fn run_machine_loop(
    m: &CoreMachine,
    mut tapes: BTreeMap<String, Val>,
    mut cur_st: Val,
    handle_arms: &[HandleArm],
    caller: &Env,
    mut trace: ListVal,
    w: &World<'_>,
) -> EvalFlow {
    let rule_world = with_mode(w, 1);
    let mut prev_rule_id: Option<u32> = None;
    let mut taken: u64 = 0;
    loop {
        let step = match next_machine_step(m, &tapes, &cur_st, handle_arms, caller, &rule_world, w)
        {
            Ok(Some(step)) => step,
            Ok(None) => return EvalFlow::Ok(Val::List(trace)),
            Err(flow) => return flow,
        };
        if taken == w.limits.machine_steps {
            return EvalFlow::Incomplete(w.limits.fuel_exhausted_reason());
        }
        taken += 1;
        if let Some(cur_rid) = step.fired_rule_id {
            if let (Some(prev_rid), Some(rc)) = (prev_rule_id, &w.rich_cov) {
                rc.borrow_mut().record_rule_window(prev_rid, cur_rid);
            }
            prev_rule_id = Some(cur_rid);
        }
        let StepResult {
            tapes: next_tapes,
            state,
            event,
            ..
        } = *step;
        tapes = next_tapes;
        cur_st = state;
        trace.push(Val::Step {
            machine: m.name.clone(),
            tapes: tapes.clone(),
            state: Box::new(cur_st.clone()),
            event: Box::new(event),
        });
    }
}

pub(super) fn pat_quick_matches(pat: &Pat, val: &Val) -> bool {
    match (pat, val) {
        (
            Pat::Wild
            | Pat::Bind(_)
            | Pat::EqVar(_)
            | Pat::Struct { .. }
            | Pat::Bits(_)
            | Pat::BigZ(_)
            | Pat::U256(_),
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
        match try_one_rule(m, r, tapes, cur_st, &Env::new(), w) {
            StepFlow::Stuck => {}
            other => return other,
        }
    }
    StepFlow::Stuck
}

/// Fires the first `handle` arm whose state pattern matches; its argument sees the captured
/// run-site variables of `caller` and the state-pattern binders.
pub(super) fn try_handle_arms(
    arms: &[HandleArm],
    caller: &Env,
    m: &CoreMachine,
    tapes: &BTreeMap<String, Val>,
    cur_st: &Val,
    w: &World<'_>,
) -> StepFlow {
    let w2 = with_mode(w, 2);
    for arm in arms {
        let mut bind_env = Env::new();
        for x in &arm.captures {
            if let Some(v) = caller.get(x.id) {
                bind_env.insert(x.id, v.clone());
            }
        }
        if match_state_pat(&arm.state_pat, m.state_enum(&w.program.machines), cur_st, &mut bind_env) {
            let arg_v = match eval_expr(&arm.arg, &w2, &mut bind_env) {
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
    match try_one_rule(m, rule, tapes, cur_st, &init_env, &rule_world) {
        StepFlow::Stuck => StepFlow::Refused("input-rule-not-enabled".to_owned()),
        other => other,
    }
}

/// Matches a typestate pattern against every live binding of `env`; undoes its bindings on failure.
///
/// `mname` is the machine's [`CoreMachine::state_enum`].
pub(super) fn match_state_pat(sp: &StatePat, mname: &str, cur_st: &Val, env: &mut Env) -> bool {
    let m = env.mark();
    let ok = match (sp, cur_st) {
        (StatePat::Unit(s), Val::Ctor(m2, s2, vs)) => mname == m2 && s == s2 && vs.is_empty(),
        (StatePat::Tuple(s, ps), Val::Ctor(m2, s2, vs))
            if mname == m2 && s == s2 && ps.len() == vs.len() =>
        {
            ps.iter()
                .zip(vs)
                .all(|(p, v)| match_into(p, v, env, Scope::All, None, None))
        }
        (StatePat::Struct(s, fps), Val::CtorStruct(m2, s2, fm)) if mname == m2 && s == s2 => {
            match_field_pats(fps, fm, env, Scope::All)
        }
        _ => false,
    };
    if !ok {
        env.undo_to(m);
    }
    ok
}

pub(super) fn eval_next_state(
    st: Option<&StateTrans>,
    machine: &CoreMachine,
    cur_st: &Val,
    w: &World<'_>,
    env: &mut Env,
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
    env: &mut Env,
) -> EvalFlow {
    let state_enum = machine.state_enum(&w.program.machines);
    match se {
        Expr::QualCall {
            op: s, args: None, ..
        } => EvalFlow::Ok(Val::Ctor(state_enum.to_owned(), s.clone(), Vec::new())),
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
            EvalFlow::Ok(Val::Ctor(state_enum.to_owned(), s.clone(), vs))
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
            EvalFlow::Ok(Val::CtorStruct(state_enum.to_owned(), s.clone(), fm))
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
                let m = env.mark();
                let scope = Scope::fresh(env);
                if match_into(pat, &sv, env, scope, None, None) {
                    let res = eval_state_expr(st, machine, w, env);
                    env.undo_to(m);
                    return res;
                }
            }
            EvalFlow::Refused("non-exhaustive-match".to_owned())
        }
        _ => unreachable!("invalid state expression"),
    }
}

struct RuleFrameGuard<'a> {
    cov: Option<&'a std::rc::Rc<std::cell::RefCell<crate::lang::coverage::RichCoverageCollector>>>,
    rid: Option<u32>,
    committed: bool,
}

impl RuleFrameGuard<'_> {
    fn commit(mut self) -> Option<u32> {
        self.committed = true;
        if let Some(rc) = self.cov {
            rc.borrow_mut().commit_rule(self.rid)
        } else {
            None
        }
    }
}

impl Drop for RuleFrameGuard<'_> {
    fn drop(&mut self) {
        if !self.committed
            && let Some(rc) = self.cov
        {
            rc.borrow_mut().abort_rule(self.rid);
        }
    }
}

fn pool_machine_name(ty: &TypeExpr) -> Option<&str> {
    match ty {
        TypeExpr::Pool(inner) => match inner.as_ref() {
            TypeExpr::Named(m, _) => Some(m.as_str()),
            _ => None,
        },
        TypeExpr::Map(_, val_ty) => match val_ty.as_ref() {
            TypeExpr::Named(s, _) => s.strip_suffix("__State"),
            _ => None,
        },
        _ => None,
    }
}

#[expect(clippy::too_many_lines, reason = "atomic rule match, where-clause, state/tape commit, and Pool coverage")]
pub(super) fn try_one_rule(
    machine: &CoreMachine,
    rule: &RuleDecl,
    tapes: &BTreeMap<String, Val>,
    cur_st: &Val,
    init_env: &Env,
    world: &World<'_>,
) -> StepFlow {
    let mut env = Env::new();
    for (n, v) in tapes {
        if let Some(id) = rule.inputs.get(n) {
            env.insert(*id, v.clone());
        }
    }

    // 0. Match typestate `From`
    if let Some(st) = &rule.state_trans
        && !match_state_pat(&st.from, machine.state_enum(&world.program.machines), cur_st, &mut env)
    {
        return StepFlow::Stuck;
    }

    // 1. Match all tape `before` patterns simultaneously
    for diff in &rule.diffs {
        let Some(tv) = tapes.get(&diff.tape) else {
            return StepFlow::Stuck;
        };
        if !match_into(&diff.pat, tv, &mut env, Scope::All, None, None) {
            return StepFlow::Stuck;
        }
    }

    // Begin rollback-pure rule coverage frame ONLY after state + tape patterns matched.
    let frame_rid = world
        .rich_cov
        .as_ref()
        .and_then(|rc| rc.borrow_mut().begin_rule_match(&machine.name, &rule.name));
    let frame_guard = RuleFrameGuard {
        cov: world.rich_cov.as_ref(),
        rid: frame_rid,
        committed: false,
    };

    env.absorb(init_env);
    // 2. Evaluate all `where` clauses atomically
    let mut emitted = Val::None;
    for (wi, wc) in rule.where_clauses.iter().enumerate() {
        match wc {
            WhereClause::Requires(cond) => {
                let gid = if rule.else_of.is_none() {
                    world.rich_cov.as_ref().and_then(|rc| {
                        rc.borrow()
                            .guard_id(&format!("rule::{}::{}#{wi}", machine.name, rule.name))
                    })
                } else {
                    None
                };
                match super::expr::eval_guard_with_mcdc(cond, world, &mut env, gid) {
                    EvalFlow::Ok(Val::Bool(true)) => {}
                    EvalFlow::Ok(Val::Bool(false)) | EvalFlow::PropNone => return StepFlow::Stuck,
                    EvalFlow::Refused(reason) => return StepFlow::Refused(reason),
                    EvalFlow::Incomplete(reason) => return StepFlow::Incomplete(reason),
                    _ => return StepFlow::Refused("requires-non-bool".to_owned()),
                }
            }
            WhereClause::Let(pat, expr) => match eval_expr(expr, world, &mut env) {
                EvalFlow::Ok(val) => {
                    let scope = Scope::fresh(&env);
                    if !match_into(pat, &val, &mut env, scope, None, None) {
                        return StepFlow::Stuck;
                    }
                }
                EvalFlow::PropNone => return StepFlow::Stuck,
                EvalFlow::Refused(reason) => return StepFlow::Refused(reason),
                EvalFlow::Incomplete(reason) => return StepFlow::Incomplete(reason),
                EvalFlow::PropErr(_) => return StepFlow::Refused("where-let-error".to_owned()),
            },
            WhereClause::Emit(ev_expr) => match eval_expr(ev_expr, world, &mut env) {
                EvalFlow::Ok(val) => emitted = Val::Some(Box::new(val)),
                EvalFlow::PropNone => return StepFlow::Stuck,
                EvalFlow::Refused(reason) => return StepFlow::Refused(reason),
                EvalFlow::Incomplete(reason) => return StepFlow::Incomplete(reason),
                EvalFlow::PropErr(_) => return StepFlow::Refused("emit-eval-error".to_owned()),
            },
        }
    }

    // 3. Evaluate target state + ALL `after` RHS expressions against the SAME pre-step env!
    let next_st = match eval_next_state(rule.state_trans.as_ref(), machine, cur_st, world, &mut env)
    {
        EvalFlow::Ok(s) => s,
        EvalFlow::PropNone => return StepFlow::Stuck,
        EvalFlow::Refused(reason) => return StepFlow::Refused(reason),
        EvalFlow::Incomplete(reason) => return StepFlow::Incomplete(reason),
        EvalFlow::PropErr(_) => return StepFlow::Refused("state-eval-error".to_owned()),
    };

    let mut next_tapes = tapes.clone();
    for diff in &rule.diffs {
        if let Some(after) = &diff.after {
            match eval_expr(after, world, &mut env) {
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

    if let Some(ret) = &rule.ret_expr {
        match eval_expr(ret, world, &mut env) {
            EvalFlow::Ok(_) => {}
            EvalFlow::PropNone => return StepFlow::Stuck,
            EvalFlow::Refused(reason) => return StepFlow::Refused(reason),
            EvalFlow::Incomplete(reason) => return StepFlow::Incomplete(reason),
            EvalFlow::PropErr(_) => return StepFlow::Refused("ret-eval-error".to_owned()),
        }
    }

    *world
        .rule_hits
        .borrow_mut()
        .entry(format!("{}::{}", machine.name, rule.name))
        .or_default() += 1;
    let fired_rule_id = frame_guard.commit();
    if let Some(rc) = &world.rich_cov {
        let mut cov = rc.borrow_mut();
        for t in &machine.tapes {
            if let Some(pm) = pool_machine_name(&t.ty)
                && let (Some(Val::Map(pre_m)), Some(Val::Map(post_m))) =
                    (tapes.get(&t.name), next_tapes.get(&t.name))
            {
                let pre_len = pre_m.len();
                let post_len = post_m.len();
                for len in [pre_len, post_len] {
                    match len {
                        0 => cov.record_pool_event(pm, "size_0"),
                        1 => cov.record_pool_event(pm, "size_1"),
                        _ => cov.record_pool_event(pm, "size_ge2"),
                    }
                }
                if pre_len >= 2 && post_len > 0 && post_len < pre_len {
                    let removed = pre_m.keys().filter(|k| !post_m.contains_key(*k)).count();
                    let changed = pre_m
                        .iter()
                        .filter(|(k, v)| post_m.get(*k).is_some_and(|pv| pv != *v))
                        .count();
                    if removed > 0 && changed > 0 {
                        cov.record_pool_event(pm, "mixed_fate");
                    }
                }
            }
        }
    }
    StepFlow::Stepped(Box::new(StepResult {
        tapes: next_tapes,
        state: next_st,
        event: emitted,
        fired_rule_id,
    }))
}

#[cfg(test)]
mod tests {
    use super::super::{EvalOutcome, Val, eval_program_all_tests};
    use crate::lang::core_ir::IntWidth;

    #[test]
    fn rule_head_name_shared_by_state_and_tape_is_an_equality_constraint() {
        let core = crate::lang::elaborate_spec(
            "machine M {
                 tapes { x: U8, }
                 states { Start, Ready { v: U8 }, terminal Done, }
                 rule begin(): Start -> Ready { v: 7 } { x: n => n, }
                 rule set(): Ready { v } -> Done { x: v => 1, }
             }
             test hit { M::init({ x: 7 }).begin().set().last.tapes.x }
             test miss { M::init({ x: 3 }).begin().set().last.tapes.x }",
        )
        .expect("valid spec");
        let got: Vec<_> = eval_program_all_tests(&core)
            .into_iter()
            .map(|(_, o)| o)
            .collect();
        assert_eq!(got.len(), 2);
        assert_eq!(got[0], EvalOutcome::Finished(Val::Int(IntWidth::U8, 1)));
        assert!(
            matches!(&got[1], EvalOutcome::Refused(r) if r.contains("not-enabled")),
            "{:?}",
            got[1]
        );
    }

    #[test]
    fn rule_ret_expr_is_evaluated_and_its_refusal_refuses_the_rule() {
        let core = crate::lang::elaborate_spec(
            "machine M {
                 tapes { x: U8, d: U8, }
                 rule get() -> U8 { x: n, d: k, } where { n + k }
                 rule peek() -> U8 { x: n, } where { List::get([n], 1)? }
             }
             test ok { M::init({ x: 1, d: 2 }).get().last.tapes.x }
             test overflow { M::init({ x: 200, d: 100 }).get() }
             test stuck { M::init({ x: 1, d: 2 }).peek() }",
        )
        .expect("valid spec");
        let got: Vec<_> = eval_program_all_tests(&core)
            .into_iter()
            .map(|(_, o)| o)
            .collect();
        assert_eq!(got.len(), 3);
        assert_eq!(got[0], EvalOutcome::Finished(Val::Int(IntWidth::U8, 1)));
        assert!(
            matches!(&got[1], EvalOutcome::Refused(r) if r.contains("int-overflow")),
            "{:?}",
            got[1]
        );
        assert!(
            matches!(&got[2], EvalOutcome::Refused(r) if r.contains("not-enabled")),
            "{:?}",
            got[2]
        );
    }
}
