#![forbid(unsafe_code)]
//! Sub-machine `M__Inst` / `M__State`, `Pool<M>`, and one-shot `effect` state-passing synthesis.

use super::{SubmachineContext, TapeKind, pat_is_irrefutable, rule_is_guarded};
use crate::lang::ast::{
    BinOp, BitField, EnumDecl, Expr, FieldDecl, FieldPat, FnDecl, HandleArm, HookBind, Linearity,
    Param, Pat, QueryClause, RuleDecl, StateExpr, StatePat, StructDecl, TypeExpr, UnOp,
    VariantDecl, VariantKind, WhereClause,
};
use crate::lang::span::{LangError, Span};
use crate::lang::stage::StageMachine as CoreMachine;
use std::collections::{BTreeMap, BTreeSet};

/// Build a right-nested N-ary `TypeExpr::Tuple` from 2+ element types (preserving `is_tail`).
pub(super) fn make_nary_tuple_ty(mut elems: Vec<TypeExpr>) -> TypeExpr {
    assert!(elems.len() >= 2, "tuple needs >= 2 elements");
    let mut acc = elems.pop().expect("last elem");
    for (i, prev) in elems.into_iter().rev().enumerate() {
        acc = TypeExpr::Tuple(Box::new(prev), Box::new(acc), i != 0);
    }
    acc
}

/// Build a right-nested N-ary `Expr::Tuple` from 2+ element expressions.
pub(super) fn make_nary_tuple_expr(mut elems: Vec<Expr>, sp: Span) -> Expr {
    assert!(elems.len() >= 2, "tuple needs >= 2 elements");
    let mut acc = elems.pop().expect("last elem");
    for (i, prev) in elems.into_iter().rev().enumerate() {
        acc = Expr::Tuple(Box::new(prev), Box::new(acc), i != 0, sp);
    }
    acc
}

/// Build a right-nested N-ary `Pat::Tuple` from 2+ element patterns.
pub(super) fn make_nary_tuple_pat(mut elems: Vec<Pat>, sp: Span) -> Pat {
    assert!(elems.len() >= 2, "tuple needs >= 2 elements");
    let mut acc = elems.pop().expect("last elem");
    for (i, prev) in elems.into_iter().rev().enumerate() {
        acc = Pat::Tuple(Box::new(prev), Box::new(acc), i != 0, sp);
    }
    acc
}

/// Classify a tape type on a `machine` and synthesize any required `M__Inst` / `Pool__M` helpers.
pub(crate) fn classify_and_synthesize_tape(
    ty: &TypeExpr,
    span: Span,
    ctx: &mut SubmachineContext<'_>,
) -> Result<(TapeKind, TypeExpr), LangError> {
    match ty {
        TypeExpr::Named(mname, args) if args.is_empty() => {
            let base_m = mname.strip_suffix("__Inst").unwrap_or(mname);
            if ctx.machines.contains_key(base_m) {
                ensure_machine_synthesized(base_m, ctx);
                return Ok((
                    TapeKind::SubMachine(base_m.to_owned()),
                    TypeExpr::Named(format!("{base_m}__Inst"), Vec::new()),
                ));
            }
            if let Some(pool_m) = mname.strip_prefix("Pool__")
                && ctx.machines.contains_key(pool_m)
            {
                ensure_machine_synthesized(pool_m, ctx);
                ensure_pool_synthesized(pool_m, ctx);
                return Ok((
                    TapeKind::PoolSubMachine(pool_m.to_owned()),
                    TypeExpr::Named(format!("Pool__{pool_m}"), Vec::new()),
                ));
            }
            Ok((TapeKind::Plain(ty.clone()), ty.clone()))
        }
        TypeExpr::Map(k, v) => {
            if let TypeExpr::Named(mname, args) = v.as_ref()
                && args.is_empty()
            {
                let base_m = mname.strip_suffix("__Inst").unwrap_or(mname);
                if ctx.machines.contains_key(base_m) {
                    ensure_machine_synthesized(base_m, ctx);
                    return Ok((
                        TapeKind::MapSubMachine((**k).clone(), base_m.to_owned()),
                        TypeExpr::Map(
                            k.clone(),
                            Box::new(TypeExpr::Named(format!("{base_m}__Inst"), Vec::new())),
                        ),
                    ));
                }
            }
            Ok((TapeKind::Plain(ty.clone()), ty.clone()))
        }
        TypeExpr::Pool(inner) => {
            if let TypeExpr::Named(mname, args) = inner.as_ref()
                && args.is_empty()
                && ctx.machines.contains_key(mname)
            {
                ensure_machine_synthesized(mname, ctx);
                ensure_pool_synthesized(mname, ctx);
                return Ok((
                    TapeKind::PoolSubMachine(mname.clone()),
                    TypeExpr::Named(format!("Pool__{mname}"), Vec::new()),
                ));
            }
            Err(LangError::refusal(
                "unknown-pool-machine",
                span,
                format!("`Pool<...>` requires a declared `machine` type, got `{inner:?}`"),
            ))
        }
        _ => Ok((TapeKind::Plain(ty.clone()), ty.clone())),
    }
}

/// Synthesize `M__Inst`, `M__State`, `M__is_terminal`, pure callable rule helpers
/// `M__call_<rule>`, `M__step_once`, and `M__call_run` for sub-machine `mname`.
#[expect(
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "sub-machine struct/enum/helper synthesis"
)]
pub(crate) fn ensure_machine_synthesized(mname: &str, ctx: &mut SubmachineContext<'_>) {
    if !ctx.synthesized_machines.insert(mname.to_owned()) {
        return;
    }
    let Some(m) = ctx.machines.get(mname).cloned() else {
        return;
    };
    let sp = Span::default();
    let inst_name = format!("{mname}__Inst");
    let state_enum_name = format!("{mname}__State");
    let inst_ty = TypeExpr::Named(inst_name.clone(), Vec::new());

    // 1. State enum + instance struct
    let mut fields = Vec::new();
    if !m.states.is_empty() {
        ctx.enums.push(EnumDecl {
            name: state_enum_name.clone(),
            type_params: Vec::new(),
            variants: m.states.clone(),
            span: sp,
        });
        fields.push(FieldDecl {
            name: "__state".to_owned(),
            ty: TypeExpr::Named(state_enum_name.clone(), Vec::new()),
            span: sp,
        });
    }
    for t in &m.tapes {
        fields.push(FieldDecl {
            name: t.name.clone(),
            ty: t.ty.clone(),
            span: sp,
        });
    }
    ctx.structs.push(StructDecl {
        name: inst_name.clone(),
        linearity: Linearity::Copyable,
        type_params: Vec::new(),
        fields,
        span: sp,
    });

    // 2. `M__is_terminal(inst: M__Inst) -> Bool`
    let term_variants: Vec<&VariantDecl> = m.states.iter().filter(|v| v.is_terminal).collect();
    let is_term_body = if term_variants.is_empty() {
        Expr::Bool(false, sp)
    } else {
        let mut arms: Vec<(Pat, Expr)> = term_variants
            .iter()
            .map(|v| {
                (
                    variant_wild_pat(&state_enum_name, v, sp),
                    Expr::Bool(true, sp),
                )
            })
            .collect();
        arms.push((Pat::Wild(sp), Expr::Bool(false, sp)));
        Expr::Match {
            scrutinee: Box::new(Expr::Field {
                base: Box::new(Expr::Var("inst".to_owned(), sp)),
                field: "__state".to_owned(),
                span: sp,
            }),
            arms,
            span: sp,
        }
    };
    ctx.fns.push(FnDecl {
        name: format!("{mname}__is_terminal"),
        type_params: Vec::new(),
        is_partial: false,
        decreases: None,
        requires: None,
        params: vec![Param {
            name: "inst".to_owned(),
            ty: inst_ty.clone(),
            span: sp,
        }],
        ret_ty: TypeExpr::Bool,
        body: is_term_body,
        span: sp,
    });

    // 3. Per-rule pure callable helper:
    //   - unguarded + Unit ret  -> M__Inst
    //   - unguarded + R ret     -> (M__Inst, R)
    //   - guarded   + Unit ret  -> Option<M__Inst>
    //   - guarded   + R ret     -> Option<(M__Inst, R)>
    for rule in &m.rules {
        let guarded = rule_is_guarded(rule);
        let has_ret = rule
            .ret_ty
            .as_ref()
            .is_some_and(|t| !matches!(t, TypeExpr::Unit));
        let core_ret = if has_ret {
            let rty = rule.ret_ty.clone().unwrap_or(TypeExpr::Unit);
            TypeExpr::pair(Box::new(inst_ty.clone()), Box::new(rty))
        } else {
            inst_ty.clone()
        };
        let fn_ret = if guarded {
            TypeExpr::Option(Box::new(core_ret))
        } else {
            core_ret
        };
        let mut params = vec![Param {
            name: "__inst".to_owned(),
            ty: inst_ty.clone(),
            span: sp,
        }];
        if let Some((pname, pty)) = &rule.input {
            params.push(Param {
                name: pname.clone(),
                ty: pty.clone(),
                span: sp,
            });
        }
        for (pname, pty) in &rule.extra_inputs {
            params.push(Param {
                name: pname.clone(),
                ty: pty.clone(),
                span: sp,
            });
        }
        let body = build_rule_fn_body(
            &m,
            rule,
            &inst_name,
            &state_enum_name,
            &fn_ret,
            guarded,
            has_ret,
            sp,
        );
        ctx.fns.push(FnDecl {
            name: format!("{mname}__call_{}", rule.name),
            type_params: Vec::new(),
            is_partial: false,
            decreases: None,
            requires: None,
            params,
            ret_ty: fn_ret,
            body,
            span: sp,
        });
    }

    // 4. Autonomous 1-step helper `M__step_once(__inst: M__Inst) -> Option<M__Inst>`
    let auto_rules: Vec<&RuleDecl> = m
        .rules
        .iter()
        .filter(|r| !r.has_input_parens && r.input.is_none())
        .collect();
    let mut step_body = Expr::None(sp);
    for r in auto_rules.into_iter().rev() {
        let try_r = build_auto_rule_try_expr(&m, r, &inst_name, &state_enum_name, sp);
        let next_var = format!("__next_{}", r.name);
        step_body = Expr::Match {
            scrutinee: Box::new(try_r),
            arms: vec![
                (
                    Pat::Some(Box::new(Pat::Var(next_var.clone(), sp)), sp),
                    Expr::Some(Box::new(Expr::Var(next_var, sp)), sp),
                ),
                (Pat::None(sp), step_body),
            ],
            span: sp,
        };
    }
    ctx.fns.push(FnDecl {
        name: format!("{mname}__step_once"),
        type_params: Vec::new(),
        is_partial: false,
        decreases: None,
        requires: None,
        params: vec![Param {
            name: "__inst".to_owned(),
            ty: inst_ty.clone(),
            span: sp,
        }],
        ret_ty: TypeExpr::Option(Box::new(inst_ty.clone())),
        body: step_body,
        span: sp,
    });

    // 5. Autonomous run-to-quiescence helper `M__call_run(__inst: M__Inst) -> M__Inst`
    //    (skip if the machine explicitly declared a user `rule run(...)`!)
    let run_fn_name = format!("{mname}__call_run");
    if !ctx.fns.iter().any(|f| f.name == run_fn_name) {
        let run_next_v = "__run_nxt".to_owned();
        let run_body = Expr::Match {
            scrutinee: Box::new(Expr::Call {
                callee: format!("{mname}__step_once"),
                args: vec![Expr::Var("__inst".to_owned(), sp)],
                span: sp,
            }),
            arms: vec![
                (
                    Pat::Some(Box::new(Pat::Var(run_next_v.clone(), sp)), sp),
                    Expr::Call {
                        callee: run_fn_name.clone(),
                        args: vec![Expr::Var(run_next_v, sp)],
                        span: sp,
                    },
                ),
                (Pat::None(sp), Expr::Var("__inst".to_owned(), sp)),
            ],
            span: sp,
        };
        ctx.fns.push(FnDecl {
            name: run_fn_name,
            type_params: Vec::new(),
            is_partial: true,
            decreases: None,
            requires: None,
            params: vec![Param {
                name: "__inst".to_owned(),
                ty: inst_ty.clone(),
                span: sp,
            }],
            ret_ty: inst_ty,
            body: run_body,
            span: sp,
        });
    }
}

/// Synthesize a pure state-passing function for `handle sub.rule(args...) with Eff => handler_m`
/// (or multi-effect `{ Eff1 => h1, Eff2 => h2 }`).
///
/// Validates that:
/// 1. `sub_m` declares each handled `Eff` in its `[Eff, ...]` capability list (`unknown-effect`).
/// 2. Each `handler_m` implements every `fn op(params) -> Ret` of `effect Eff` as an unguarded
///    callable rule with matching arity and types (`effect-handler-mismatch`).
#[expect(
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "one-shot effect state-threading synthesizer"
)]
pub(crate) fn ensure_effect_handled_rule_synthesized(
    sub_mname: &str,
    rule_name: &str,
    handlers: &[(String, String)],
    span: Span,
    ctx: &mut SubmachineContext<'_>,
) -> Result<(String, bool, bool), LangError> {
    let Some(sub_m) = ctx.machines.get(sub_mname).cloned() else {
        return Err(LangError::refusal(
            "unknown-submachine-rule",
            span,
            format!("unknown sub-machine `{sub_mname}`"),
        ));
    };
    let Some(rule) = sub_m.rules.iter().find(|r| r.name == rule_name).cloned() else {
        return Err(LangError::refusal(
            "unknown-submachine-rule",
            span,
            format!("machine `{sub_mname}` has no rule `{rule_name}`"),
        ));
    };

    // Validate every (effect, handler_machine) binding
    let mut eff_to_handler: BTreeMap<String, (usize, String, BTreeMap<String, bool>)> =
        BTreeMap::new();
    for (idx, (eff_name, h_mname)) in handlers.iter().enumerate() {
        let Some(eff_decl) = ctx.effects.get(eff_name).cloned() else {
            return Err(LangError::refusal(
                "unknown-effect",
                span,
                format!("unknown effect `{eff_name}` in `handle ... with`"),
            ));
        };
        if !sub_m.hooks.contains(eff_name) {
            return Err(LangError::refusal(
                "unknown-effect",
                span,
                format!("machine `{sub_mname}` does not declare effect `[{eff_name}]`"),
            ));
        }
        let Some(h_m) = ctx.machines.get(h_mname).cloned() else {
            return Err(LangError::refusal(
                "effect-handler-mismatch",
                span,
                format!("effect handler `{h_mname}` is not a declared `machine`"),
            ));
        };
        ensure_machine_synthesized(h_mname, ctx);
        let mut op_has_ret = BTreeMap::new();
        for sig in &eff_decl.fns {
            let Some(h_rule) = h_m.rules.iter().find(|r| r.name == sig.name) else {
                return Err(LangError::refusal(
                    "effect-handler-mismatch",
                    span,
                    format!(
                        "handler machine `{h_mname}` does not implement operation `{}` required by effect `{eff_name}`",
                        sig.name
                    ),
                ));
            };
            if rule_is_guarded(h_rule) {
                return Err(LangError::refusal(
                    "effect-handler-mismatch",
                    span,
                    format!(
                        "handler rule `{h_mname}::{}` for effect `{eff_name}` must be unguarded (total)",
                        sig.name
                    ),
                ));
            }
            let h_params: Vec<TypeExpr> = h_rule
                .input
                .iter()
                .chain(h_rule.extra_inputs.iter())
                .map(|(_, ty)| ty.clone())
                .collect();
            let e_params: Vec<TypeExpr> = sig.params.iter().map(|p| p.ty.clone()).collect();
            let h_ret = h_rule.ret_ty.clone().unwrap_or(TypeExpr::Unit);
            if h_params != e_params || h_ret != sig.ret_ty {
                return Err(LangError::refusal(
                    "effect-handler-mismatch",
                    span,
                    format!(
                        "handler rule `{h_mname}::{}` signature does not match effect `{eff_name}::{}`",
                        sig.name, sig.name
                    ),
                ));
            }
            op_has_ret.insert(sig.name.clone(), !matches!(sig.ret_ty, TypeExpr::Unit));
        }
        eff_to_handler.insert(eff_name.clone(), (idx, h_mname.clone(), op_has_ret));
    }

    ensure_machine_synthesized(sub_mname, ctx);
    let guarded = rule_is_guarded(&rule);
    let has_ret = rule
        .ret_ty
        .as_ref()
        .is_some_and(|t| !matches!(t, TypeExpr::Unit));

    let fn_name = specialization_name(sub_mname, rule_name, handlers);
    if !ctx.synthesized_handlers.insert(fn_name.clone()) {
        return Ok((fn_name, guarded, has_ret));
    }

    let saved = std::mem::take(ctx.fresh_counter);
    let sp = Span::default();
    let inst_name = format!("{sub_mname}__Inst");
    let state_enum_name = format!("{sub_mname}__State");
    let inst_ty = TypeExpr::Named(inst_name.clone(), Vec::new());

    let mut params = vec![Param {
        name: "__inst".to_owned(),
        ty: inst_ty.clone(),
        span: sp,
    }];
    let mut h_vars: Vec<String> = Vec::with_capacity(handlers.len());
    let mut ret_tys: Vec<TypeExpr> = vec![inst_ty.clone()];
    for (idx, (_, h_mname)) in handlers.iter().enumerate() {
        let hv = format!("__eff_h{idx}");
        let hty = TypeExpr::Named(format!("{h_mname}__Inst"), Vec::new());
        params.push(Param {
            name: hv.clone(),
            ty: hty.clone(),
            span: sp,
        });
        h_vars.push(hv);
        ret_tys.push(hty);
    }
    if let Some((pname, pty)) = &rule.input {
        params.push(Param {
            name: pname.clone(),
            ty: pty.clone(),
            span: sp,
        });
    }
    for (pname, pty) in &rule.extra_inputs {
        params.push(Param {
            name: pname.clone(),
            ty: pty.clone(),
            span: sp,
        });
    }
    if has_ret {
        ret_tys.push(rule.ret_ty.clone().unwrap_or(TypeExpr::Unit));
    }
    let core_ret_ty = make_nary_tuple_ty(ret_tys);
    let fn_ret_ty = if guarded {
        TypeExpr::Option(Box::new(core_ret_ty))
    } else {
        core_ret_ty
    };

    // Thread handler state through `where_clauses`, `diffs`, `ret_expr`, and `state_trans`!
    let mut cur_h = h_vars.clone();
    let mut threaded_where: Vec<WhereClause> = Vec::new();
    for wc in &rule.where_clauses {
        match wc {
            WhereClause::Requires(cond, wsp) => {
                let (binds, new_cond) = thread_effects_expr(cond, &eff_to_handler, &mut cur_h, ctx);
                for (p, v) in binds {
                    threaded_where.push(WhereClause::Let(p, v, *wsp));
                }
                threaded_where.push(WhereClause::Requires(new_cond, *wsp));
            }
            WhereClause::Let(pat, val, wsp) => {
                let (binds, new_val) = thread_effects_expr(val, &eff_to_handler, &mut cur_h, ctx);
                for (p, v) in binds {
                    threaded_where.push(WhereClause::Let(p, v, *wsp));
                }
                threaded_where.push(WhereClause::Let(pat.clone(), new_val, *wsp));
            }
            WhereClause::Emit(ev, wsp) => {
                let (binds, new_ev) = thread_effects_expr(ev, &eff_to_handler, &mut cur_h, ctx);
                for (p, v) in binds {
                    threaded_where.push(WhereClause::Let(p, v, *wsp));
                }
                threaded_where.push(WhereClause::Emit(new_ev, *wsp));
            }
        }
    }
    let mut upd_fields = Vec::new();
    if let Some(st) = &rule.state_trans {
        let st_expr = state_expr_to_expr(&state_enum_name, &st.to, sp);
        let (binds, new_st) = thread_effects_expr(&st_expr, &eff_to_handler, &mut cur_h, ctx);
        for (p, v) in binds {
            threaded_where.push(WhereClause::Let(p, v, sp));
        }
        upd_fields.push(("__state".to_owned(), new_st));
    }
    for d in &rule.diffs {
        if let Some(after) = &d.after {
            let (binds, new_after) = thread_effects_expr(after, &eff_to_handler, &mut cur_h, ctx);
            for (p, v) in binds {
                threaded_where.push(WhereClause::Let(p, v, sp));
            }
            upd_fields.push((d.tape.clone(), new_after));
        }
    }
    let ret_val_expr = if has_ret {
        let raw_ret = rule.ret_expr.clone().unwrap_or(Expr::Unit(sp));
        let (binds, new_ret) = thread_effects_expr(&raw_ret, &eff_to_handler, &mut cur_h, ctx);
        for (p, v) in binds {
            threaded_where.push(WhereClause::Let(p, v, sp));
        }
        Some(new_ret)
    } else {
        None
    };

    let next_inst = Expr::StructLit {
        name: inst_name,
        base: Some(Box::new(Expr::Var("__inst".to_owned(), sp))),
        fields: upd_fields,
        span: sp,
    };
    let mut out_elems = vec![next_inst];
    for hv in &cur_h {
        out_elems.push(Expr::Var(hv.clone(), sp));
    }
    if let Some(rv) = ret_val_expr {
        out_elems.push(rv);
    }
    let ok_tuple = make_nary_tuple_expr(out_elems, sp);
    let mut inner = if guarded {
        Expr::Some(Box::new(ok_tuple), sp)
    } else {
        ok_tuple
    };

    for wc in threaded_where.iter().rev() {
        match wc {
            WhereClause::Requires(cond, _) => {
                inner = Expr::If {
                    cond: Box::new(cond.clone()),
                    then_br: Box::new(inner),
                    else_br: Box::new(Expr::None(sp)),
                    span: sp,
                };
            }
            WhereClause::Let(pat, val, _) => {
                if pat_is_irrefutable(pat) {
                    inner = Expr::Let {
                        pat: pat.clone(),
                        ty: None,
                        value: Box::new(val.clone()),
                        body: Box::new(inner),
                        span: sp,
                    };
                } else {
                    inner = Expr::Match {
                        scrutinee: Box::new(val.clone()),
                        arms: vec![(pat.clone(), inner), (Pat::Wild(sp), Expr::None(sp))],
                        span: sp,
                    };
                }
            }
            WhereClause::Emit(ev, wsp) => {
                inner = Expr::Let {
                    pat: Pat::Wild(*wsp),
                    ty: None,
                    value: Box::new(ev.clone()),
                    body: Box::new(inner),
                    span: *wsp,
                };
            }
        }
    }

    // Bind tape diffs + untouched tapes + state match
    inner = wrap_rule_tape_and_state_binds(
        &sub_m,
        &rule,
        &state_enum_name,
        guarded,
        inner,
        || {
            if guarded {
                Expr::None(sp)
            } else {
                unreachable_refusal_expr(&fn_ret_ty, sp)
            }
        },
        sp,
    );

    ctx.fns.push(FnDecl {
        name: fn_name.clone(),
        type_params: Vec::new(),
        is_partial: false,
        decreases: None,
        requires: None,
        params,
        ret_ty: fn_ret_ty,
        body: inner,
        span: sp,
    });
    *ctx.fresh_counter = saved;
    Ok((fn_name, guarded, has_ret))
}

/// Thread one-shot effect handler state variables sequentially through an expression.
#[expect(
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "recursive pure state-threading across Expr variants"
)]
fn thread_effects_expr(
    expr: &Expr,
    eff_to_handler: &BTreeMap<String, (usize, String, BTreeMap<String, bool>)>,
    cur_h: &mut Vec<String>,
    ctx: &mut SubmachineContext<'_>,
) -> (Vec<(Pat, Expr)>, Expr) {
    let sp = expr.span();
    match expr {
        Expr::QualCall {
            ns,
            op,
            args: Some(args),
            span,
        } if eff_to_handler.contains_key(ns) => {
            let mut binds = Vec::new();
            let mut new_args = Vec::with_capacity(args.len() + 1);
            for a in args {
                let (mut bs, na) = thread_effects_expr(a, eff_to_handler, cur_h, ctx);
                binds.append(&mut bs);
                new_args.push(na);
            }
            let (idx, h_mname, op_has_ret) = &eff_to_handler[ns];
            let prev_h = cur_h[*idx].clone();
            let next_h = ctx.fresh("eff_h");
            let has_ret = *op_has_ret.get(op).unwrap_or(&true);
            new_args.insert(0, Expr::Var(prev_h, *span));
            let call = Expr::Call {
                callee: format!("{h_mname}__call_{op}"),
                args: new_args,
                span: *span,
            };
            cur_h[*idx].clone_from(&next_h);
            if has_ret {
                let res_v = ctx.fresh("eff_v");
                binds.push((
                    Pat::Tuple(
                        Box::new(Pat::Var(next_h, *span)),
                        Box::new(Pat::Var(res_v.clone(), *span)),
                        false,
                        *span,
                    ),
                    call,
                ));
                (binds, Expr::Var(res_v, *span))
            } else {
                binds.push((Pat::Var(next_h, *span), call));
                (binds, Expr::Unit(*span))
            }
        }
        Expr::Binary { op, lhs, rhs, span }
            if matches!(op, BinOp::And | BinOp::Or | BinOp::Implies) =>
        {
            // Short-circuit boolean operators MUST NOT evaluate `rhs` (or its effects) when `lhs`
            // determines the result. Lower to a handler-merging `if` whenever `rhs` invokes effects.
            let (mut binds, nl) = thread_effects_expr(lhs, eff_to_handler, cur_h, ctx);
            let mut rhs_h = cur_h.clone();
            let (rb, nr) = thread_effects_expr(rhs, eff_to_handler, &mut rhs_h, ctx);
            if rb.is_empty() && rhs_h == *cur_h {
                return (
                    binds,
                    Expr::Binary {
                        op: *op,
                        lhs: Box::new(nl),
                        rhs: Box::new(nr),
                        span: *span,
                    },
                );
            }
            let rhs_out = make_nary_tuple_expr(
                std::iter::once(nr)
                    .chain(rhs_h.iter().map(|h| Expr::Var(h.clone(), *span)))
                    .collect(),
                *span,
            );
            let rhs_branch = wrap_let_binds(rb, rhs_out, *span);
            let short_val = match op {
                BinOp::And => Expr::Bool(false, *span),
                BinOp::Or | BinOp::Implies => Expr::Bool(true, *span),
                _ => unreachable!(),
            };
            let short_branch = make_nary_tuple_expr(
                std::iter::once(short_val)
                    .chain(cur_h.iter().map(|h| Expr::Var(h.clone(), *span)))
                    .collect(),
                *span,
            );
            let (then_br, else_br) = match op {
                BinOp::And | BinOp::Implies => (rhs_branch, short_branch),
                BinOp::Or => (short_branch, rhs_branch),
                _ => unreachable!(),
            };
            let if_e = Expr::If {
                cond: Box::new(nl),
                then_br: Box::new(then_br),
                else_br: Box::new(else_br),
                span: *span,
            };
            let res_v = ctx.fresh("eff_sc");
            let mut pats = vec![Pat::Var(res_v.clone(), *span)];
            for slot in cur_h.iter_mut() {
                let nh = ctx.fresh("eff_h");
                pats.push(Pat::Var(nh.clone(), *span));
                *slot = nh;
            }
            binds.push((make_nary_tuple_pat(pats, *span), if_e));
            (binds, Expr::Var(res_v, *span))
        }
        Expr::Binary { op, lhs, rhs, span } => {
            let (mut b1, l) = thread_effects_expr(lhs, eff_to_handler, cur_h, ctx);
            let (mut b2, r) = thread_effects_expr(rhs, eff_to_handler, cur_h, ctx);
            b1.append(&mut b2);
            (
                b1,
                Expr::Binary {
                    op: *op,
                    lhs: Box::new(l),
                    rhs: Box::new(r),
                    span: *span,
                },
            )
        }
        Expr::Unary { op, expr: x, span } => {
            let (b, nx) = thread_effects_expr(x, eff_to_handler, cur_h, ctx);
            (
                b,
                Expr::Unary {
                    op: *op,
                    expr: Box::new(nx),
                    span: *span,
                },
            )
        }
        Expr::Tuple(a, b, flat, span) => {
            let (mut b1, na) = thread_effects_expr(a, eff_to_handler, cur_h, ctx);
            let (mut b2, nb) = thread_effects_expr(b, eff_to_handler, cur_h, ctx);
            b1.append(&mut b2);
            (b1, Expr::Tuple(Box::new(na), Box::new(nb), *flat, *span))
        }
        Expr::ListCons { head, tail, span } => {
            let (mut b1, nh) = thread_effects_expr(head, eff_to_handler, cur_h, ctx);
            let (mut b2, nt) = thread_effects_expr(tail, eff_to_handler, cur_h, ctx);
            b1.append(&mut b2);
            (
                b1,
                Expr::ListCons {
                    head: Box::new(nh),
                    tail: Box::new(nt),
                    span: *span,
                },
            )
        }
        Expr::List(es, span) => {
            let mut binds = Vec::new();
            let mut nes = Vec::with_capacity(es.len());
            for e in es {
                let (mut b, ne) = thread_effects_expr(e, eff_to_handler, cur_h, ctx);
                binds.append(&mut b);
                nes.push(ne);
            }
            (binds, Expr::List(nes, *span))
        }
        Expr::Call { callee, args, span } => {
            let mut binds = Vec::new();
            let mut nargs = Vec::with_capacity(args.len());
            for a in args {
                let (mut b, na) = thread_effects_expr(a, eff_to_handler, cur_h, ctx);
                binds.append(&mut b);
                nargs.push(na);
            }
            (
                binds,
                Expr::Call {
                    callee: callee.clone(),
                    args: nargs,
                    span: *span,
                },
            )
        }
        Expr::QualCall {
            ns,
            op,
            args: Some(args),
            span,
        } => {
            let mut binds = Vec::new();
            let mut nargs = Vec::with_capacity(args.len());
            for a in args {
                let (mut b, na) = thread_effects_expr(a, eff_to_handler, cur_h, ctx);
                binds.append(&mut b);
                nargs.push(na);
            }
            (
                binds,
                Expr::QualCall {
                    ns: ns.clone(),
                    op: op.clone(),
                    args: Some(nargs),
                    span: *span,
                },
            )
        }
        Expr::Field { base, field, span } => {
            let (b, nb) = thread_effects_expr(base, eff_to_handler, cur_h, ctx);
            (
                b,
                Expr::Field {
                    base: Box::new(nb),
                    field: field.clone(),
                    span: *span,
                },
            )
        }
        Expr::Some(x, span) => {
            let (b, nx) = thread_effects_expr(x, eff_to_handler, cur_h, ctx);
            (b, Expr::Some(Box::new(nx), *span))
        }
        Expr::Ok(x, span) => {
            let (b, nx) = thread_effects_expr(x, eff_to_handler, cur_h, ctx);
            (b, Expr::Ok(Box::new(nx), *span))
        }
        Expr::Err(x, span) => {
            let (b, nx) = thread_effects_expr(x, eff_to_handler, cur_h, ctx);
            (b, Expr::Err(Box::new(nx), *span))
        }
        Expr::Try(x, span) => {
            let (b, nx) = thread_effects_expr(x, eff_to_handler, cur_h, ctx);
            (b, Expr::Try(Box::new(nx), *span))
        }
        Expr::IsPat { expr: x, pat, span } => {
            let (b, nx) = thread_effects_expr(x, eff_to_handler, cur_h, ctx);
            (
                b,
                Expr::IsPat {
                    expr: Box::new(nx),
                    pat: pat.clone(),
                    span: *span,
                },
            )
        }
        Expr::StructLit {
            name,
            base,
            fields,
            span,
        } => {
            let mut binds = Vec::new();
            let nb = base.as_ref().map(|b| {
                let (mut bs, e) = thread_effects_expr(b, eff_to_handler, cur_h, ctx);
                binds.append(&mut bs);
                Box::new(e)
            });
            let mut nfs = Vec::with_capacity(fields.len());
            for (k, v) in fields {
                let (mut bs, nv) = thread_effects_expr(v, eff_to_handler, cur_h, ctx);
                binds.append(&mut bs);
                nfs.push((k.clone(), nv));
            }
            (
                binds,
                Expr::StructLit {
                    name: name.clone(),
                    base: nb,
                    fields: nfs,
                    span: *span,
                },
            )
        }
        Expr::CtorStruct {
            enum_name,
            variant,
            fields,
            span,
        } => {
            let mut binds = Vec::new();
            let mut nfs = Vec::with_capacity(fields.len());
            for (k, v) in fields {
                let (mut bs, nv) = thread_effects_expr(v, eff_to_handler, cur_h, ctx);
                binds.append(&mut bs);
                nfs.push((k.clone(), nv));
            }
            (
                binds,
                Expr::CtorStruct {
                    enum_name: enum_name.clone(),
                    variant: variant.clone(),
                    fields: nfs,
                    span: *span,
                },
            )
        }
        Expr::Let {
            pat,
            ty,
            value,
            body,
            span,
        } => {
            let (mut b1, nv) = thread_effects_expr(value, eff_to_handler, cur_h, ctx);
            let (b2, nb) = thread_effects_expr(body, eff_to_handler, cur_h, ctx);
            let wrapped_body = wrap_let_binds(b2, nb, *span);
            b1.push((pat.clone(), nv));
            if ty.is_some() {
                // Keep explicit type annotation by returning the let directly after b1's prefix
                let last = b1.pop().expect("just pushed");
                return (
                    b1,
                    Expr::Let {
                        pat: last.0,
                        ty: ty.clone(),
                        value: Box::new(last.1),
                        body: Box::new(wrapped_body),
                        span: *span,
                    },
                );
            }
            (b1, wrapped_body)
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            span,
        } => {
            let (mut binds, nc) = thread_effects_expr(cond, eff_to_handler, cur_h, ctx);
            let mut th_h = cur_h.clone();
            let (tb, nt) = thread_effects_expr(then_br, eff_to_handler, &mut th_h, ctx);
            let mut el_h = cur_h.clone();
            let (eb, ne) = thread_effects_expr(else_br, eff_to_handler, &mut el_h, ctx);
            if tb.is_empty() && eb.is_empty() && th_h == *cur_h && el_h == *cur_h {
                return (
                    binds,
                    Expr::If {
                        cond: Box::new(nc),
                        then_br: Box::new(nt),
                        else_br: Box::new(ne),
                        span: *span,
                    },
                );
            }
            let th_out = make_nary_tuple_expr(
                std::iter::once(nt)
                    .chain(th_h.iter().map(|h| Expr::Var(h.clone(), *span)))
                    .collect(),
                *span,
            );
            let el_out = make_nary_tuple_expr(
                std::iter::once(ne)
                    .chain(el_h.iter().map(|h| Expr::Var(h.clone(), *span)))
                    .collect(),
                *span,
            );
            let if_e = Expr::If {
                cond: Box::new(nc),
                then_br: Box::new(wrap_let_binds(tb, th_out, *span)),
                else_br: Box::new(wrap_let_binds(eb, el_out, *span)),
                span: *span,
            };
            let res_v = ctx.fresh("eff_if");
            let mut pats = vec![Pat::Var(res_v.clone(), *span)];
            for slot in cur_h.iter_mut() {
                let nh = ctx.fresh("eff_h");
                pats.push(Pat::Var(nh.clone(), *span));
                *slot = nh;
            }
            binds.push((make_nary_tuple_pat(pats, *span), if_e));
            (binds, Expr::Var(res_v, *span))
        }
        Expr::Match {
            scrutinee,
            arms,
            span,
        } => {
            let (mut binds, ns) = thread_effects_expr(scrutinee, eff_to_handler, cur_h, ctx);
            let mut arm_outs = Vec::with_capacity(arms.len());
            let mut any_changed = false;
            for (pat, body) in arms {
                let mut ah = cur_h.clone();
                let (ab, nb) = thread_effects_expr(body, eff_to_handler, &mut ah, ctx);
                if !ab.is_empty() || ah != *cur_h {
                    any_changed = true;
                }
                arm_outs.push((pat.clone(), ab, nb, ah));
            }
            if !any_changed {
                return (
                    binds,
                    Expr::Match {
                        scrutinee: Box::new(ns),
                        arms: arm_outs.into_iter().map(|(p, _, b, _)| (p, b)).collect(),
                        span: *span,
                    },
                );
            }
            let new_arms: Vec<(Pat, Expr)> = arm_outs
                .into_iter()
                .map(|(p, ab, nb, ah)| {
                    let out = make_nary_tuple_expr(
                        std::iter::once(nb)
                            .chain(ah.iter().map(|h| Expr::Var(h.clone(), *span)))
                            .collect(),
                        *span,
                    );
                    (p, wrap_let_binds(ab, out, *span))
                })
                .collect();
            let match_e = Expr::Match {
                scrutinee: Box::new(ns),
                arms: new_arms,
                span: *span,
            };
            let res_v = ctx.fresh("eff_m");
            let mut pats = vec![Pat::Var(res_v.clone(), *span)];
            for slot in cur_h.iter_mut() {
                let nh = ctx.fresh("eff_h");
                pats.push(Pat::Var(nh.clone(), *span));
                *slot = nh;
            }
            binds.push((make_nary_tuple_pat(pats, *span), match_e));
            (binds, Expr::Var(res_v, *span))
        }
        Expr::Assert { cond, rest, span } => {
            let (mut binds, nc) = thread_effects_expr(cond, eff_to_handler, cur_h, ctx);
            let nr = rest.as_ref().map(|r| {
                let (mut rb, nr) = thread_effects_expr(r, eff_to_handler, cur_h, ctx);
                binds.append(&mut rb);
                Box::new(nr)
            });
            (
                binds,
                Expr::Assert {
                    cond: Box::new(nc),
                    rest: nr,
                    span: *span,
                },
            )
        }
        Expr::Discard(x, span) => {
            let (b, nx) = thread_effects_expr(x, eff_to_handler, cur_h, ctx);
            (b, Expr::Discard(Box::new(nx), *span))
        }
        Expr::Pipe { lhs, rhs, span } => {
            let (mut b1, nl) = thread_effects_expr(lhs, eff_to_handler, cur_h, ctx);
            let (mut b2, nr) = thread_effects_expr(rhs, eff_to_handler, cur_h, ctx);
            b1.append(&mut b2);
            (
                b1,
                Expr::Pipe {
                    lhs: Box::new(nl),
                    rhs: Box::new(nr),
                    span: *span,
                },
            )
        }
        Expr::TupleList(es, span) => {
            let mut binds = Vec::new();
            let mut nes = Vec::with_capacity(es.len());
            for e in es {
                let (mut b, ne) = thread_effects_expr(e, eff_to_handler, cur_h, ctx);
                binds.append(&mut b);
                nes.push(ne);
            }
            (binds, Expr::TupleList(nes, *span))
        }
        Expr::MethodCall {
            base,
            method,
            args,
            span,
        } => {
            let (mut binds, nb) = thread_effects_expr(base, eff_to_handler, cur_h, ctx);
            let mut nargs = Vec::with_capacity(args.len());
            for a in args {
                let (mut b, na) = thread_effects_expr(a, eff_to_handler, cur_h, ctx);
                binds.append(&mut b);
                nargs.push(na);
            }
            (
                binds,
                Expr::MethodCall {
                    base: Box::new(nb),
                    method: method.clone(),
                    args: nargs,
                    span: *span,
                },
            )
        }
        Expr::ListFold {
            list,
            init,
            acc_var,
            elem_var,
            body,
            span,
        } => {
            let (mut binds, nl) = thread_effects_expr(list, eff_to_handler, cur_h, ctx);
            let (mut bi, ni) = thread_effects_expr(init, eff_to_handler, cur_h, ctx);
            binds.append(&mut bi);
            let mut body_h: Vec<String> = (0..cur_h.len())
                .map(|_| ctx.fresh("eff_fh"))
                .collect();
            let init_body_h = body_h.clone();
            let (bb, nb) = thread_effects_expr(body, eff_to_handler, &mut body_h, ctx);
            if bb.is_empty() && body_h == init_body_h {
                return (
                    binds,
                    Expr::ListFold {
                        list: Box::new(nl),
                        init: Box::new(ni),
                        acc_var: acc_var.clone(),
                        elem_var: elem_var.clone(),
                        body: Box::new(nb),
                        span: *span,
                    },
                );
            }
            let packed_acc = ctx.fresh("eff_facc");
            let packed_init = make_nary_tuple_expr(
                std::iter::once(ni)
                    .chain(cur_h.iter().map(|h| Expr::Var(h.clone(), *span)))
                    .collect(),
                *span,
            );
            let unpack_pats: Vec<Pat> = std::iter::once(Pat::Var(acc_var.clone(), *span))
                .chain(init_body_h.iter().map(|h| Pat::Var(h.clone(), *span)))
                .collect();
            let packed_out = make_nary_tuple_expr(
                std::iter::once(nb)
                    .chain(body_h.iter().map(|h| Expr::Var(h.clone(), *span)))
                    .collect(),
                *span,
            );
            let wrapped_body = Expr::Let {
                pat: make_nary_tuple_pat(unpack_pats, *span),
                ty: None,
                value: Box::new(Expr::Var(packed_acc.clone(), *span)),
                body: Box::new(wrap_let_binds(bb, packed_out, *span)),
                span: *span,
            };
            let fold_e = Expr::ListFold {
                list: Box::new(nl),
                init: Box::new(packed_init),
                acc_var: packed_acc,
                elem_var: elem_var.clone(),
                body: Box::new(wrapped_body),
                span: *span,
            };
            let res_v = ctx.fresh("eff_fold");
            let mut res_pats = vec![Pat::Var(res_v.clone(), *span)];
            for slot in cur_h.iter_mut() {
                let nh = ctx.fresh("eff_h");
                res_pats.push(Pat::Var(nh.clone(), *span));
                *slot = nh;
            }
            binds.push((make_nary_tuple_pat(res_pats, *span), fold_e));
            (binds, Expr::Var(res_v, *span))
        }
        Expr::HandleEffect {
            expr: inner,
            handlers,
            span,
        } => {
            let (mut binds, ni) = thread_effects_expr(inner, eff_to_handler, cur_h, ctx);
            let mut nhs = Vec::with_capacity(handlers.len());
            for (ename, hexpr) in handlers {
                let (mut b, nh) = thread_effects_expr(hexpr, eff_to_handler, cur_h, ctx);
                binds.append(&mut b);
                nhs.push((ename.clone(), nh));
            }
            (
                binds,
                Expr::HandleEffect {
                    expr: Box::new(ni),
                    handlers: nhs,
                    span: *span,
                },
            )
        }
        Expr::MachineInit {
            machine,
            fields,
            hook_binds,
            span,
        } => {
            let mut binds = Vec::new();
            let mut nfs = Vec::with_capacity(fields.len());
            for (k, v) in fields {
                let (mut b, nv) = thread_effects_expr(v, eff_to_handler, cur_h, ctx);
                binds.append(&mut b);
                nfs.push((k.clone(), nv));
            }
            let mut nhbs = Vec::with_capacity(hook_binds.len());
            for hb in hook_binds {
                let mut nargs = Vec::with_capacity(hb.args.len());
                for a in &hb.args {
                    let (mut b, na) = thread_effects_expr(a, eff_to_handler, cur_h, ctx);
                    binds.append(&mut b);
                    nargs.push(na);
                }
                let (mut br, nres) = thread_effects_expr(&hb.result, eff_to_handler, cur_h, ctx);
                binds.append(&mut br);
                nhbs.push(HookBind {
                    hook: hb.hook.clone(),
                    op: hb.op.clone(),
                    args: nargs,
                    result: nres,
                    span: hb.span,
                });
            }
            (
                binds,
                Expr::MachineInit {
                    machine: machine.clone(),
                    fields: nfs,
                    hook_binds: nhbs,
                    span: *span,
                },
            )
        }
        Expr::MachineRun {
            machine,
            fields,
            handle_arms,
            hook_binds,
            span,
        } => {
            let mut binds = Vec::new();
            let mut nfs = Vec::with_capacity(fields.len());
            for (k, v) in fields {
                let (mut b, nv) = thread_effects_expr(v, eff_to_handler, cur_h, ctx);
                binds.append(&mut b);
                nfs.push((k.clone(), nv));
            }
            let mut narms = Vec::with_capacity(handle_arms.len());
            for arm in handle_arms {
                let (mut b, na) = thread_effects_expr(&arm.arg, eff_to_handler, cur_h, ctx);
                binds.append(&mut b);
                narms.push(HandleArm {
                    state_pat: arm.state_pat.clone(),
                    rule_name: arm.rule_name.clone(),
                    arg: na,
                    span: arm.span,
                });
            }
            let mut nhbs = Vec::with_capacity(hook_binds.len());
            for hb in hook_binds {
                let mut nargs = Vec::with_capacity(hb.args.len());
                for a in &hb.args {
                    let (mut b, na) = thread_effects_expr(a, eff_to_handler, cur_h, ctx);
                    binds.append(&mut b);
                    nargs.push(na);
                }
                let (mut br, nres) = thread_effects_expr(&hb.result, eff_to_handler, cur_h, ctx);
                binds.append(&mut br);
                nhbs.push(HookBind {
                    hook: hb.hook.clone(),
                    op: hb.op.clone(),
                    args: nargs,
                    result: nres,
                    span: hb.span,
                });
            }
            (
                binds,
                Expr::MachineRun {
                    machine: machine.clone(),
                    fields: nfs,
                    handle_arms: narms,
                    hook_binds: nhbs,
                    span: *span,
                },
            )
        }
        Expr::TemporalMatch {
            trace,
            s1,
            mid,
            s2,
            clauses,
            then_br,
            else_br,
            span,
        } => {
            let (mut binds, nt) = thread_effects_expr(trace, eff_to_handler, cur_h, ctx);
            let mut th_h = cur_h.clone();
            let mut nclauses = Vec::with_capacity(clauses.len());
            let mut tb = Vec::new();
            for c in clauses {
                match c {
                    QueryClause::Let(p, v, csp) => {
                        let (mut b, nv) = thread_effects_expr(v, eff_to_handler, &mut th_h, ctx);
                        for (bp, bv) in b.drain(..) {
                            nclauses.push(QueryClause::Let(bp, bv, *csp));
                        }
                        nclauses.push(QueryClause::Let(p.clone(), nv, *csp));
                    }
                    QueryClause::Requires(e, csp) => {
                        let (mut b, ne) = thread_effects_expr(e, eff_to_handler, &mut th_h, ctx);
                        for (bp, bv) in b.drain(..) {
                            nclauses.push(QueryClause::Let(bp, bv, *csp));
                        }
                        nclauses.push(QueryClause::Requires(ne, *csp));
                    }
                    QueryClause::RequiresForall {
                        var,
                        list_id,
                        pred,
                        span: csp,
                    } => {
                        let mut ph = th_h.clone();
                        let (pb, np) = thread_effects_expr(pred, eff_to_handler, &mut ph, ctx);
                        nclauses.push(QueryClause::RequiresForall {
                            var: var.clone(),
                            list_id: list_id.clone(),
                            pred: wrap_let_binds(pb, np, *csp),
                            span: *csp,
                        });
                    }
                }
            }
            let (mut tb2, nthen) = thread_effects_expr(then_br, eff_to_handler, &mut th_h, ctx);
            tb.append(&mut tb2);
            let mut el_h = cur_h.clone();
            let (eb, nelse) = thread_effects_expr(else_br, eff_to_handler, &mut el_h, ctx);
            if tb.is_empty() && eb.is_empty() && th_h == *cur_h && el_h == *cur_h {
                return (
                    binds,
                    Expr::TemporalMatch {
                        trace: Box::new(nt),
                        s1: s1.clone(),
                        mid: mid.clone(),
                        s2: s2.clone(),
                        clauses: nclauses,
                        then_br: Box::new(nthen),
                        else_br: Box::new(nelse),
                        span: *span,
                    },
                );
            }
            let th_out = make_nary_tuple_expr(
                std::iter::once(nthen)
                    .chain(th_h.iter().map(|h| Expr::Var(h.clone(), *span)))
                    .collect(),
                *span,
            );
            let el_out = make_nary_tuple_expr(
                std::iter::once(nelse)
                    .chain(el_h.iter().map(|h| Expr::Var(h.clone(), *span)))
                    .collect(),
                *span,
            );
            let tm = Expr::TemporalMatch {
                trace: Box::new(nt),
                s1: s1.clone(),
                mid: mid.clone(),
                s2: s2.clone(),
                clauses: nclauses,
                then_br: Box::new(wrap_let_binds(tb, th_out, *span)),
                else_br: Box::new(wrap_let_binds(eb, el_out, *span)),
                span: *span,
            };
            let res_v = ctx.fresh("eff_tm");
            let mut pats = vec![Pat::Var(res_v.clone(), *span)];
            for slot in cur_h.iter_mut() {
                let nh = ctx.fresh("eff_h");
                pats.push(Pat::Var(nh.clone(), *span));
                *slot = nh;
            }
            binds.push((make_nary_tuple_pat(pats, *span), tm));
            (binds, Expr::Var(res_v, *span))
        }
        Expr::Lambda { params, body, span } => {
            let mut lh = cur_h.clone();
            let (lb, nb) = thread_effects_expr(body, eff_to_handler, &mut lh, ctx);
            (
                Vec::new(),
                Expr::Lambda {
                    params: params.clone(),
                    body: Box::new(wrap_let_binds(lb, nb, *span)),
                    span: *span,
                },
            )
        }
        Expr::Forall {
            var,
            list_id,
            pred,
            span,
        } => {
            let mut ph = cur_h.clone();
            let (pb, np) = thread_effects_expr(pred, eff_to_handler, &mut ph, ctx);
            (
                Vec::new(),
                Expr::Forall {
                    var: var.clone(),
                    list_id: list_id.clone(),
                    pred: Box::new(wrap_let_binds(pb, np, *span)),
                    span: *span,
                },
            )
        }
        Expr::Exists {
            var,
            list_id,
            pred,
            span,
        } => {
            let mut ph = cur_h.clone();
            let (pb, np) = thread_effects_expr(pred, eff_to_handler, &mut ph, ctx);
            (
                Vec::new(),
                Expr::Exists {
                    var: var.clone(),
                    list_id: list_id.clone(),
                    pred: Box::new(wrap_let_binds(pb, np, *span)),
                    span: *span,
                },
            )
        }
        Expr::Unit(_)
        | Expr::Int(..)
        | Expr::BigInt(..)
        | Expr::Float(..)
        | Expr::Bool(..)
        | Expr::Str(..)
        | Expr::Var(..)
        | Expr::None(_)
        | Expr::Unconstrained(..)
        | Expr::QualCall { args: None, .. } => {
            let _ = sp;
            (Vec::new(), expr.clone())
        }
    }
}

fn wrap_let_binds(binds: Vec<(Pat, Expr)>, mut body: Expr, sp: Span) -> Expr {
    for (pat, value) in binds.into_iter().rev() {
        body = Expr::Let {
            pat,
            ty: None,
            value: Box::new(value),
            body: Box::new(body),
            span: sp,
        };
    }
    body
}

#[expect(
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "Pool<M> struct and empty/spawn/prune helper synthesis"
)]
pub(crate) fn ensure_pool_synthesized(mname: &str, ctx: &mut SubmachineContext<'_>) {
    if !ctx.synthesized_pools.insert(mname.to_owned()) {
        return;
    }
    let sp = Span::default();
    let pool_name = format!("Pool__{mname}");
    let inst_ty = TypeExpr::Named(format!("{mname}__Inst"), Vec::new());
    let pool_ty = TypeExpr::Named(pool_name.clone(), Vec::new());
    ctx.structs.push(StructDecl {
        name: pool_name.clone(),
        linearity: Linearity::Copyable,
        type_params: Vec::new(),
        fields: vec![
            FieldDecl {
                name: "next_id".to_owned(),
                ty: TypeExpr::U64,
                span: sp,
            },
            FieldDecl {
                name: "items".to_owned(),
                ty: TypeExpr::Map(Box::new(TypeExpr::U64), Box::new(inst_ty.clone())),
                span: sp,
            },
        ],
        span: sp,
    });

    // `Pool__M__empty() -> Pool__M`
    ctx.fns.push(FnDecl {
        name: format!("{pool_name}__empty"),
        type_params: Vec::new(),
        is_partial: false,
        decreases: None,
        requires: None,
        params: Vec::new(),
        ret_ty: pool_ty.clone(),
        body: Expr::StructLit {
            name: pool_name.clone(),
            base: None,
            fields: vec![
                ("next_id".to_owned(), pool_index(0, sp)),
                (
                    "items".to_owned(),
                    Expr::QualCall {
                        ns: "Map".to_owned(),
                        op: "empty".to_owned(),
                        args: Some(Vec::new()),
                        span: sp,
                    },
                ),
            ],
            span: sp,
        },
        span: sp,
    });

    // `Pool__M__spawn(pool: Pool__M, elem: M__Inst) -> Pool__M`
    let spawn_body = Expr::StructLit {
        name: pool_name.clone(),
        base: None,
        fields: vec![
            (
                "next_id".to_owned(),
                Expr::Binary {
                    op: BinOp::Add,
                    lhs: Box::new(Expr::Field {
                        base: Box::new(Expr::Var("pool".to_owned(), sp)),
                        field: "next_id".to_owned(),
                        span: sp,
                    }),
                    rhs: Box::new(pool_index(1, sp)),
                    span: sp,
                },
            ),
            (
                "items".to_owned(),
                Expr::QualCall {
                    ns: "Map".to_owned(),
                    op: "insert".to_owned(),
                    args: Some(vec![
                        Expr::Field {
                            base: Box::new(Expr::Var("pool".to_owned(), sp)),
                            field: "items".to_owned(),
                            span: sp,
                        },
                        Expr::Field {
                            base: Box::new(Expr::Var("pool".to_owned(), sp)),
                            field: "next_id".to_owned(),
                            span: sp,
                        },
                        Expr::Var("elem".to_owned(), sp),
                    ]),
                    span: sp,
                },
            ),
        ],
        span: sp,
    };
    ctx.fns.push(FnDecl {
        name: format!("{pool_name}__spawn"),
        type_params: Vec::new(),
        is_partial: false,
        decreases: None,
        requires: None,
        params: vec![
            Param {
                name: "pool".to_owned(),
                ty: pool_ty.clone(),
                span: sp,
            },
            Param {
                name: "elem".to_owned(),
                ty: inst_ty,
                span: sp,
            },
        ],
        ret_ty: pool_ty.clone(),
        body: spawn_body,
        span: sp,
    });

    // `Pool__M__prune(pool: Pool__M) -> Pool__M`
    let prune_items = Expr::ListFold {
        list: Box::new(Expr::QualCall {
            ns: "Map".to_owned(),
            op: "entries".to_owned(),
            args: Some(vec![Expr::Field {
                base: Box::new(Expr::Var("pool".to_owned(), sp)),
                field: "items".to_owned(),
                span: sp,
            }]),
            span: sp,
        }),
        init: Box::new(Expr::QualCall {
            ns: "Map".to_owned(),
            op: "empty".to_owned(),
            args: Some(Vec::new()),
            span: sp,
        }),
        acc_var: "__p_acc".to_owned(),
        elem_var: "__p_kv".to_owned(),
        body: Box::new(Expr::Let {
            pat: Pat::Tuple(
                Box::new(Pat::Var("__p_k".to_owned(), sp)),
                Box::new(Pat::Var("__p_v".to_owned(), sp)),
                false,
                sp,
            ),
            ty: None,
            value: Box::new(Expr::Var("__p_kv".to_owned(), sp)),
            body: Box::new(Expr::If {
                cond: Box::new(Expr::Unary {
                    op: UnOp::Not,
                    expr: Box::new(Expr::Call {
                        callee: format!("{mname}__is_terminal"),
                        args: vec![Expr::Var("__p_v".to_owned(), sp)],
                        span: sp,
                    }),
                    span: sp,
                }),
                then_br: Box::new(Expr::QualCall {
                    ns: "Map".to_owned(),
                    op: "insert".to_owned(),
                    args: Some(vec![
                        Expr::Var("__p_acc".to_owned(), sp),
                        Expr::Var("__p_k".to_owned(), sp),
                        Expr::Var("__p_v".to_owned(), sp),
                    ]),
                    span: sp,
                }),
                else_br: Box::new(Expr::Var("__p_acc".to_owned(), sp)),
                span: sp,
            }),
            span: sp,
        }),
        span: sp,
    };
    ctx.fns.push(FnDecl {
        name: format!("{pool_name}__prune"),
        type_params: Vec::new(),
        is_partial: false,
        decreases: None,
        requires: None,
        params: vec![Param {
            name: "pool".to_owned(),
            ty: pool_ty.clone(),
            span: sp,
        }],
        ret_ty: pool_ty,
        body: Expr::StructLit {
            name: pool_name,
            base: Some(Box::new(Expr::Var("pool".to_owned(), sp))),
            fields: vec![("items".to_owned(), prune_items)],
            span: sp,
        },
        span: sp,
    });
}

pub(super) fn variant_wild_pat(enum_name: &str, v: &VariantDecl, sp: Span) -> Pat {
    match &v.kind {
        VariantKind::Unit => Pat::Ctor {
            enum_name: enum_name.to_owned(),
            variant: v.name.clone(),
            args: Vec::new(),
            span: sp,
        },
        VariantKind::Tuple(ts) => Pat::Ctor {
            enum_name: enum_name.to_owned(),
            variant: v.name.clone(),
            args: vec![Pat::Wild(sp); ts.len()],
            span: sp,
        },
        VariantKind::Struct(_) => Pat::CtorStruct {
            enum_name: enum_name.to_owned(),
            variant: v.name.clone(),
            fields: vec![FieldPat::Rest],
            span: sp,
        },
    }
}

pub(crate) fn state_pat_to_pat(enum_name: &str, sp_pat: &StatePat, sp: Span) -> Pat {
    match sp_pat {
        StatePat::Unit(v) => Pat::Ctor {
            enum_name: enum_name.to_owned(),
            variant: v.clone(),
            args: Vec::new(),
            span: sp,
        },
        StatePat::Tuple(v, ps) => Pat::Ctor {
            enum_name: enum_name.to_owned(),
            variant: v.clone(),
            args: ps.clone(),
            span: sp,
        },
        StatePat::Struct(v, fps) => Pat::CtorStruct {
            enum_name: enum_name.to_owned(),
            variant: v.clone(),
            fields: fps.clone(),
            span: sp,
        },
    }
}

pub(super) fn state_expr_to_expr(enum_name: &str, se: &StateExpr, sp: Span) -> Expr {
    match se {
        StateExpr::Unit(v) => Expr::QualCall {
            ns: enum_name.to_owned(),
            op: v.clone(),
            args: None,
            span: sp,
        },
        StateExpr::Tuple(v, es) => Expr::QualCall {
            ns: enum_name.to_owned(),
            op: v.clone(),
            args: Some(es.clone()),
            span: sp,
        },
        StateExpr::Struct(v, fields) => Expr::CtorStruct {
            enum_name: enum_name.to_owned(),
            variant: v.clone(),
            fields: fields.clone(),
            span: sp,
        },
        StateExpr::If {
            cond,
            then_st,
            else_st,
        } => Expr::If {
            cond: cond.clone(),
            then_br: Box::new(state_expr_to_expr(enum_name, then_st, sp)),
            else_br: Box::new(state_expr_to_expr(enum_name, else_st, sp)),
            span: sp,
        },
        StateExpr::Match { scrutinee, arms } => Expr::Match {
            scrutinee: scrutinee.clone(),
            arms: arms
                .iter()
                .map(|(p, st)| (p.clone(), state_expr_to_expr(enum_name, st, sp)))
                .collect(),
            span: sp,
        },
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "synthesizes pure submachine rule helper body with exact fallback type"
)]
fn build_rule_fn_body(
    m: &CoreMachine,
    rule: &RuleDecl,
    inst_name: &str,
    state_enum_name: &str,
    fn_ret_ty: &TypeExpr,
    guarded: bool,
    has_ret: bool,
    sp: Span,
) -> Expr {
    let mut upd_fields = Vec::new();
    if let Some(st) = &rule.state_trans {
        upd_fields.push((
            "__state".to_owned(),
            state_expr_to_expr(state_enum_name, &st.to, sp),
        ));
    }
    for d in &rule.diffs {
        if let Some(after) = &d.after {
            upd_fields.push((d.tape.clone(), after.clone()));
        }
    }
    let next_inst = Expr::StructLit {
        name: inst_name.to_owned(),
        base: Some(Box::new(Expr::Var("__inst".to_owned(), sp))),
        fields: upd_fields,
        span: sp,
    };
    let ok_val = if has_ret {
        let ret_val = rule.ret_expr.clone().unwrap_or(Expr::Unit(sp));
        Expr::Tuple(Box::new(next_inst), Box::new(ret_val), false, sp)
    } else {
        next_inst
    };
    let mut inner = if guarded {
        Expr::Some(Box::new(ok_val), sp)
    } else {
        ok_val
    };

    for wc in rule.where_clauses.iter().rev() {
        match wc {
            WhereClause::Requires(cond, _) => {
                inner = Expr::If {
                    cond: Box::new(cond.clone()),
                    then_br: Box::new(inner),
                    else_br: Box::new(Expr::None(sp)),
                    span: sp,
                };
            }
            WhereClause::Let(pat, val, _) => {
                if pat_is_irrefutable(pat) {
                    inner = Expr::Let {
                        pat: pat.clone(),
                        ty: None,
                        value: Box::new(val.clone()),
                        body: Box::new(inner),
                        span: sp,
                    };
                } else {
                    inner = Expr::Match {
                        scrutinee: Box::new(val.clone()),
                        arms: vec![(pat.clone(), inner), (Pat::Wild(sp), Expr::None(sp))],
                        span: sp,
                    };
                }
            }
            WhereClause::Emit(ev, wsp) => {
                inner = Expr::Let {
                    pat: Pat::Wild(*wsp),
                    ty: None,
                    value: Box::new(ev.clone()),
                    body: Box::new(inner),
                    span: *wsp,
                };
            }
        }
    }

    wrap_rule_tape_and_state_binds(
        m,
        rule,
        state_enum_name,
        guarded,
        inner,
        || {
            if guarded {
                Expr::None(sp)
            } else {
                unreachable_refusal_expr(fn_ret_ty, sp)
            }
        },
        sp,
    )
}

/// Rewrite repeated variable binders across tape diffs into fresh `__kayo_eq_{k}` binders and
/// collect `(fresh_var, orig_var)` equality guards so cross-diff `Pat::EqVar` semantics are
/// preserved identically to `CoreMachine` rules.
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive recursive Pat traversal preserving cross-diff EqVar equality"
)]
fn rewrite_cross_diff_eq_pat(
    pat: &Pat,
    seen: &mut BTreeSet<String>,
    eq_counter: &mut usize,
    eqs: &mut Vec<(String, String)>,
) -> Pat {
    match pat {
        Pat::Var(n, sp) => {
            if seen.insert(n.clone()) {
                pat.clone()
            } else {
                let fresh = format!("__kayo_eq_{}", *eq_counter);
                *eq_counter += 1;
                eqs.push((fresh.clone(), n.clone()));
                Pat::Var(fresh, *sp)
            }
        }
        Pat::At(n, inner, sp) => {
            let outer = if seen.insert(n.clone()) {
                n.clone()
            } else {
                let fresh = format!("__kayo_eq_{}", *eq_counter);
                *eq_counter += 1;
                eqs.push((fresh.clone(), n.clone()));
                fresh
            };
            Pat::At(
                outer,
                Box::new(rewrite_cross_diff_eq_pat(inner, seen, eq_counter, eqs)),
                *sp,
            )
        }
        Pat::Tuple(a, b, flat, sp) => Pat::Tuple(
            Box::new(rewrite_cross_diff_eq_pat(a, seen, eq_counter, eqs)),
            Box::new(rewrite_cross_diff_eq_pat(b, seen, eq_counter, eqs)),
            *flat,
            *sp,
        ),
        Pat::TupleList(ps, sp) => Pat::TupleList(
            ps.iter()
                .map(|p| rewrite_cross_diff_eq_pat(p, seen, eq_counter, eqs))
                .collect(),
            *sp,
        ),
        Pat::Some(p, sp) => Pat::Some(
            Box::new(rewrite_cross_diff_eq_pat(p, seen, eq_counter, eqs)),
            *sp,
        ),
        Pat::Ok(p, sp) => Pat::Ok(
            Box::new(rewrite_cross_diff_eq_pat(p, seen, eq_counter, eqs)),
            *sp,
        ),
        Pat::Err(p, sp) => Pat::Err(
            Box::new(rewrite_cross_diff_eq_pat(p, seen, eq_counter, eqs)),
            *sp,
        ),
        Pat::Neg(p, sp) => Pat::Neg(
            Box::new(rewrite_cross_diff_eq_pat(p, seen, eq_counter, eqs)),
            *sp,
        ),
        Pat::ListSingle(p, sp) => Pat::ListSingle(
            Box::new(rewrite_cross_diff_eq_pat(p, seen, eq_counter, eqs)),
            *sp,
        ),
        Pat::ListCons { head, tail, span } => Pat::ListCons {
            head: Box::new(rewrite_cross_diff_eq_pat(head, seen, eq_counter, eqs)),
            tail: Box::new(rewrite_cross_diff_eq_pat(tail, seen, eq_counter, eqs)),
            span: *span,
        },
        Pat::Ctor {
            enum_name,
            variant,
            args,
            span,
        } => Pat::Ctor {
            enum_name: enum_name.clone(),
            variant: variant.clone(),
            args: args
                .iter()
                .map(|p| rewrite_cross_diff_eq_pat(p, seen, eq_counter, eqs))
                .collect(),
            span: *span,
        },
        Pat::CtorStruct {
            enum_name,
            variant,
            fields,
            span,
        } => Pat::CtorStruct {
            enum_name: enum_name.clone(),
            variant: variant.clone(),
            fields: rewrite_cross_diff_fields(fields, *span, seen, eq_counter, eqs),
            span: *span,
        },
        Pat::Struct { name, fields, span } => Pat::Struct {
            name: name.clone(),
            fields: rewrite_cross_diff_fields(fields, *span, seen, eq_counter, eqs),
            span: *span,
        },
        Pat::Bits(bs, sp) => {
            let nbs = bs
                .iter()
                .map(|b| match b {
                    BitField::Var { name, width, span } => {
                        if seen.insert(name.clone()) {
                            b.clone()
                        } else {
                            let fresh = format!("__kayo_eq_{}", *eq_counter);
                            *eq_counter += 1;
                            eqs.push((fresh.clone(), name.clone()));
                            BitField::Var {
                                name: fresh,
                                width: *width,
                                span: *span,
                            }
                        }
                    }
                    BitField::Lit { .. } => b.clone(),
                })
                .collect();
            Pat::Bits(nbs, *sp)
        }
        Pat::Or(a, b, sp) => {
            let mut s1 = seen.clone();
            let mut s2 = seen.clone();
            let na = rewrite_cross_diff_eq_pat(a, &mut s1, eq_counter, eqs);
            let nb = rewrite_cross_diff_eq_pat(b, &mut s2, eq_counter, eqs);
            seen.extend(s1);
            Pat::Or(Box::new(na), Box::new(nb), *sp)
        }
        Pat::Wild(_)
        | Pat::Int(..)
        | Pat::BigInt(..)
        | Pat::Float(..)
        | Pat::Bool(..)
        | Pat::Str(..)
        | Pat::None(_)
        | Pat::ListEmpty(_) => pat.clone(),
    }
}

fn rewrite_cross_diff_fields(
    fields: &[FieldPat],
    sp: Span,
    seen: &mut BTreeSet<String>,
    eq_counter: &mut usize,
    eqs: &mut Vec<(String, String)>,
) -> Vec<FieldPat> {
    fields
        .iter()
        .map(|f| match f {
            FieldPat::Named(n, sub) => FieldPat::Named(
                n.clone(),
                rewrite_cross_diff_eq_pat(sub, seen, eq_counter, eqs),
            ),
            FieldPat::Shorthand(n) => {
                if seen.insert(n.clone()) {
                    FieldPat::Shorthand(n.clone())
                } else {
                    let fresh = format!("__kayo_eq_{}", *eq_counter);
                    *eq_counter += 1;
                    eqs.push((fresh.clone(), n.clone()));
                    FieldPat::Named(n.clone(), Pat::Var(fresh, sp))
                }
            }
            FieldPat::Rest => FieldPat::Rest,
        })
        .collect()
}

fn wrap_rule_tape_and_state_binds(
    m: &CoreMachine,
    rule: &RuleDecl,
    state_enum_name: &str,
    guarded: bool,
    mut inner: Expr,
    fallback: impl Fn() -> Expr,
    sp: Span,
) -> Expr {
    // 1. Forward pass across tape diffs to preserve cross-diff non-linear `Pat::EqVar` equality.
    let mut seen_diff_vars = BTreeSet::new();
    let mut eq_counter = 0usize;
    let mut prepared_diffs = Vec::with_capacity(rule.diffs.len());
    for d in &rule.diffs {
        let mut eqs = Vec::new();
        let pat = rewrite_cross_diff_eq_pat(&d.pat, &mut seen_diff_vars, &mut eq_counter, &mut eqs);
        prepared_diffs.push((&d.tape, pat, eqs));
    }

    // Wrap tape diff patterns (innermost to outermost, so earlier diffs bind before later eq checks).
    for (tape, pat, eqs) in prepared_diffs.into_iter().rev() {
        for (fresh_var, orig_var) in eqs.into_iter().rev() {
            inner = Expr::If {
                cond: Box::new(Expr::Binary {
                    op: BinOp::Eq,
                    lhs: Box::new(Expr::Var(fresh_var, sp)),
                    rhs: Box::new(Expr::Var(orig_var, sp)),
                    span: sp,
                }),
                then_br: Box::new(inner),
                else_br: Box::new(fallback()),
                span: sp,
            };
        }
        let tape_read = Expr::Field {
            base: Box::new(Expr::Var("__inst".to_owned(), sp)),
            field: tape.clone(),
            span: sp,
        };
        if matches!(&pat, Pat::Wild(_)) {
            continue;
        }
        if pat_is_irrefutable(&pat) {
            inner = Expr::Let {
                pat,
                ty: None,
                value: Box::new(tape_read),
                body: Box::new(inner),
                span: sp,
            };
        } else {
            inner = Expr::Match {
                scrutinee: Box::new(tape_read),
                arms: vec![(pat, inner), (Pat::Wild(sp), fallback())],
                span: sp,
            };
        }
    }

    // 2. Bind untouched tapes by name (without shadowing diff-bound vars or input params)
    let bound_in_diffs: BTreeSet<&str> = rule
        .diffs
        .iter()
        .filter_map(|d| match &d.pat {
            Pat::Var(v, _) if v == &d.tape => Some(d.tape.as_str()),
            _ => None,
        })
        .collect();
    for t in m.tapes.iter().rev() {
        if bound_in_diffs.contains(t.name.as_str()) {
            continue;
        }
        let shadows_param = rule.input.as_ref().is_some_and(|(p, _)| p == &t.name)
            || rule.extra_inputs.iter().any(|(p, _)| p == &t.name);
        if shadows_param {
            continue;
        }
        inner = Expr::Let {
            pat: Pat::Var(t.name.clone(), sp),
            ty: None,
            value: Box::new(Expr::Field {
                base: Box::new(Expr::Var("__inst".to_owned(), sp)),
                field: t.name.clone(),
                span: sp,
            }),
            body: Box::new(inner),
            span: sp,
        };
    }

    // 3. Match `From` state pattern if stateful
    if let Some(st) = &rule.state_trans {
        let pat = state_pat_to_pat(state_enum_name, &st.from, sp);
        let mut arms = vec![(pat, inner)];
        if guarded || m.states.len() > 1 {
            arms.push((Pat::Wild(sp), fallback()));
        }
        inner = Expr::Match {
            scrutinee: Box::new(Expr::Field {
                base: Box::new(Expr::Var("__inst".to_owned(), sp)),
                field: "__state".to_owned(),
                span: sp,
            }),
            arms,
            span: sp,
        };
    }

    inner
}

fn build_auto_rule_try_expr(
    m: &CoreMachine,
    rule: &RuleDecl,
    inst_name: &str,
    state_enum_name: &str,
    sp: Span,
) -> Expr {
    let mut upd_fields = Vec::new();
    if let Some(st) = &rule.state_trans {
        upd_fields.push((
            "__state".to_owned(),
            state_expr_to_expr(state_enum_name, &st.to, sp),
        ));
    }
    for d in &rule.diffs {
        if let Some(after) = &d.after {
            upd_fields.push((d.tape.clone(), after.clone()));
        }
    }
    let next_inst = Expr::StructLit {
        name: inst_name.to_owned(),
        base: Some(Box::new(Expr::Var("__inst".to_owned(), sp))),
        fields: upd_fields,
        span: sp,
    };
    let mut inner = Expr::Some(Box::new(next_inst), sp);
    for wc in rule.where_clauses.iter().rev() {
        match wc {
            WhereClause::Requires(cond, _) => {
                inner = Expr::If {
                    cond: Box::new(cond.clone()),
                    then_br: Box::new(inner),
                    else_br: Box::new(Expr::None(sp)),
                    span: sp,
                };
            }
            WhereClause::Let(pat, val, _) => {
                if pat_is_irrefutable(pat) {
                    inner = Expr::Let {
                        pat: pat.clone(),
                        ty: None,
                        value: Box::new(val.clone()),
                        body: Box::new(inner),
                        span: sp,
                    };
                } else {
                    inner = Expr::Match {
                        scrutinee: Box::new(val.clone()),
                        arms: vec![(pat.clone(), inner), (Pat::Wild(sp), Expr::None(sp))],
                        span: sp,
                    };
                }
            }
            WhereClause::Emit(ev, wsp) => {
                inner = Expr::Let {
                    pat: Pat::Wild(*wsp),
                    ty: None,
                    value: Box::new(ev.clone()),
                    body: Box::new(inner),
                    span: *wsp,
                };
            }
        }
    }
    wrap_rule_tape_and_state_binds(m, rule, state_enum_name, true, inner, || Expr::None(sp), sp)
}

/// Fail-closed refusal expression for statically unreachable wrong-state arms in unguarded
/// synthesized helpers (replaces fabricated default values).
fn unreachable_refusal_expr(ret_ty: &TypeExpr, sp: Span) -> Expr {
    Expr::Assert {
        cond: Box::new(Expr::Bool(false, sp)),
        rest: Some(Box::new(Expr::Unconstrained(ret_ty.clone(), sp))),
        span: sp,
    }
}

fn pool_index(n: i128, sp: Span) -> Expr {
    Expr::QualCall {
        ns: "Int".into(),
        op: "to_u64".into(),
        args: Some(vec![Expr::Int(n, sp)]),
        span: sp,
    }
}

/// Build the mangled specialization name for an effect-handled machine method.
#[doc(hidden)]
#[must_use]
pub fn specialization_name(
    cpu: &str,
    method: &str,
    handlers: &[(String, String)],
) -> String {
    use std::fmt::Write;
    let mut name = String::from("__handle");
    for part in [cpu, method].into_iter().chain(
        handlers
            .iter()
            .flat_map(|(effect, handler)| [effect.as_str(), handler.as_str()]),
    ) {
        write!(name, "_{}_{part}", part.len()).expect("writing to string");
    }
    name
}

#[cfg(test)]
mod specialization_tests {
    use super::specialization_name;
    #[test]
    fn underscores_do_not_erase_component_boundaries() {
        let encode = |cpu, method, eff: &str, handler: &str| {
            specialization_name(cpu, method, &[(eff.into(), handler.into())])
        };
        let original = encode("cpu_a", "read", "io_b", "bus");
        assert_ne!(original, encode("cpu", "a_read", "io_b", "bus"));
        assert_ne!(original, encode("cpu_a", "read", "io", "b_bus"));
        assert_ne!(original, encode("cpu_a", "read_io", "b", "bus"));
    }
}
