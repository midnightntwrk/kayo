#![forbid(unsafe_code)]
//! Lowering `compose` `step` and `run` bodies into Stage-0 `RuleDecl`s.

use super::linearity::{max_linearity, type_linearity};
use super::lower_expr::{
    lower_compose_expr, lower_effectful_expr, rewrite_state_match_pat, tape_kind_lowered_ty,
};
use super::rewrite::subst_cur_vars;
use super::{ComposeContext, SealedCompose, TapeKind};
use crate::lang::ast::{
    ComposeStepDecl, ComposeStmt, Expr, FieldDecl, FieldPat, FnDecl, Linearity, Param, Pat,
    RuleDecl, StateExpr, StatePat, StateTrans, StructDecl, TapeDiff, TypeExpr, UnOp, VariantDecl,
    VariantKind, WhereClause,
};
use crate::lang::core_ir::CoreTape;
use crate::lang::span::{LangError, Span};
use std::collections::BTreeMap;

pub(super) fn elaborate_compose_step(
    compose_name: &str,
    step: &ComposeStepDecl,
    core_tapes: &[CoreTape],
    tape_kinds: &BTreeMap<String, TapeKind>,
    ctx: &mut ComposeContext<'_>,
) -> Result<RuleDecl, LangError> {
    let sp = step.span;
    let mut kinds = tape_kinds.clone();
    kinds.extend(
        step.params
            .iter()
            .map(|p| (p.name.clone(), TapeKind::Plain(p.ty.clone()))),
    );
    let (diffs, where_clauses) = lower_body(compose_name, &step.body, core_tapes, &kinds, sp, ctx)?;
    let mut params_iter = step.params.iter();
    let input = params_iter.next().map(|p| (p.name.clone(), p.ty.clone()));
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

#[expect(
    clippy::too_many_lines,
    reason = "lowers finite compose run lifecycle into Stage-0 rules"
)]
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
        let (diffs_step, mut clauses) =
            lower_body(compose_name, body, core_tapes, tape_kinds, *span, ctx)?;
        clauses.insert(0, WhereClause::Requires(cond_low.clone(), *span));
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
            where_clauses: clauses,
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
    let (diffs, where_clauses) = lower_body(compose_name, stmts, core_tapes, tape_kinds, sp, ctx)?;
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
        where_clauses,
        ret_expr: None,
        span: sp,
    });
    Ok(())
}

pub(super) fn declare_frame(
    scope: &str,
    names: &[String],
    kinds: &BTreeMap<String, TapeKind>,
    ctx: &mut ComposeContext<'_>,
) {
    let span = Span::default();
    let fields: Vec<_> = names
        .iter()
        .map(|name| FieldDecl {
            name: name.clone(),
            ty: tape_kind_lowered_ty(kinds.get(name)),
            span,
        })
        .collect();
    let mut linearities = ctx.struct_linearity.clone();
    linearities.extend(super::compute_struct_linearities(ctx.structs));
    let linearity = fields.iter().fold(Linearity::Copyable, |acc, f| {
        max_linearity(acc, type_linearity(&f.ty, &linearities))
    });
    ctx.structs.push(StructDecl {
        name: format!("{scope}__Frame"),
        linearity,
        type_params: vec![],
        fields,
        span,
    });
}

pub(super) fn bind_frame(
    scope: &str,
    names: &[String],
    unchanged: &mut BTreeMap<String, String>,
    span: Span,
    ctx: &mut ComposeContext<'_>,
) -> Pat {
    let fields = names
        .iter()
        .map(|n| {
            let pat = if unchanged.contains_key(n) {
                Pat::Wild(span)
            } else {
                let fresh = ctx.fresh(n);
                unchanged.insert(n.clone(), fresh.clone());
                Pat::Var(fresh, span)
            };
            FieldPat::Named(n.clone(), pat)
        })
        .collect();
    Pat::Struct {
        name: Some(format!("{scope}__Frame")),
        fields,
        span,
    }
}

pub(super) fn frame_loop(
    scope: &str,
    names: &[String],
    name: String,
    body: Expr,
    span: Span,
) -> FnDecl {
    let ty = TypeExpr::Named(format!("{scope}__Frame"), vec![]);
    let input = "__frame".to_owned();
    FnDecl {
        name,
        type_params: vec![],
        is_partial: true,
        decreases: None,
        requires: None,
        params: vec![Param {
            name: input.clone(),
            ty: ty.clone(),
            span,
        }],
        ret_ty: ty,
        body: Expr::Let {
            pat: Pat::Struct {
                name: Some(format!("{scope}__Frame")),
                fields: names.iter().cloned().map(FieldPat::Shorthand).collect(),
                span,
            },
            ty: None,
            value: Box::new(Expr::Var(input, span)),
            body: Box::new(body),
            span,
        },
        span,
    }
}

pub(super) fn frame(
    scope: &str,
    names: &[String],
    cur: &BTreeMap<String, String>,
    span: Span,
) -> Expr {
    Expr::StructLit {
        name: format!("{scope}__Frame"),
        base: None,
        fields: names
            .iter()
            .map(|n| (n.clone(), Expr::Var(cur[n].clone(), span)))
            .collect(),
        span,
    }
}

// The SMT encoder can bind a scalar result alongside a frame, but cannot project records.
fn scalar_update<'a>(tapes: &[CoreTape], diffs: &'a mut [TapeDiff]) -> Option<&'a mut TapeDiff> {
    let mut scalars = tapes.iter().zip(diffs).filter(|(t, d)| {
        d.after.is_some()
            && matches!(
                t.ty,
                TypeExpr::Bool
                    | TypeExpr::Int
                    | TypeExpr::I64
                    | TypeExpr::U8
                    | TypeExpr::U16
                    | TypeExpr::U32
                    | TypeExpr::U64
                    | TypeExpr::U256
            )
    });
    let (_, diff) = scalars.next()?;
    scalars.next().is_none().then_some(diff)
}

pub(super) fn wrap_bindings(bindings: Vec<(Pat, Expr)>, tail: Expr, span: Span) -> Expr {
    bindings
        .into_iter()
        .rev()
        .fold(tail, |body, (pat, value)| Expr::Let {
            pat,
            ty: None,
            value: Box::new(value),
            body: Box::new(body),
            span,
        })
}

fn nested_emit(stmt: &ComposeStmt) -> bool {
    let contains_emit = |stmts: &[ComposeStmt]| {
        stmts
            .iter()
            .any(|s| matches!(s, ComposeStmt::Emit { .. }) || nested_emit(s))
    };
    match stmt {
        ComposeStmt::If {
            then_body,
            else_body,
            ..
        } => contains_emit(then_body) || contains_emit(else_body),
        ComposeStmt::Match { arms, .. } => arms.iter().any(|(_, body)| contains_emit(body)),
        ComposeStmt::For { body, .. } | ComposeStmt::While { body, .. } => contains_emit(body),
        _ => false,
    }
}

fn event_slot(kinds: &BTreeMap<String, TapeKind>) -> Option<(&String, &TypeExpr)> {
    kinds.iter().find_map(|(key, kind)| match kind {
        TapeKind::Event(ty) => Some((key, ty)),
        _ => None,
    })
}

pub(super) fn split_event_rules(
    rules: &mut Vec<RuleDecl>,
    tapes: &[CoreTape],
    sealed: &mut SealedCompose,
    event_ty: &TypeExpr,
    ctx: &mut ComposeContext<'_>,
) {
    for mut rule in std::mem::take(rules) {
        let [
            ..,
            WhereClause::Let(Pat::Tuple(_, event, _), body, span),
            WhereClause::Emit(..),
        ] = rule.where_clauses.as_mut_slice()
        else {
            rules.push(rule);
            continue;
        };
        if !matches!(**event, Pat::Some(..)) {
            rules.push(rule);
            continue;
        }
        let name = ctx.fresh("event_step");
        let params: Vec<_> = tapes
            .iter()
            .map(|t| (&t.name, &t.ty))
            .chain(
                rule.input
                    .iter()
                    .chain(&rule.extra_inputs)
                    .map(|(n, t)| (n, t)),
            )
            .map(|(n, t)| Param {
                name: n.clone(),
                ty: t.clone(),
                span: *span,
            })
            .collect();
        let call = Expr::Call {
            callee: name.clone(),
            args: params
                .iter()
                .map(|p| Expr::Var(p.name.clone(), *span))
                .collect(),
            span: *span,
        };
        ctx.fns.push(FnDecl {
            name: name.clone(),
            type_params: vec![],
            is_partial: false,
            decreases: None,
            requires: None,
            params,
            ret_ty: TypeExpr::pair(
                Box::new(TypeExpr::Named(format!("{}__Frame", sealed.name), vec![])),
                Box::new(TypeExpr::Option(Box::new(event_ty.clone()))),
            ),
            body: super::desugar_expr(body, ctx.fresh_counter),
            span: *span,
        });
        *body = call;
        let silent = ctx.fresh("silent");
        sealed
            .event_dispatch
            .insert(rule.name.clone(), (name, silent.clone()));
        rules.push(rule.clone());
        rule.name = silent;
        rule.where_clauses.pop();
        if let Some(WhereClause::Let(Pat::Tuple(_, event, _), _, span)) =
            rule.where_clauses.last_mut()
        {
            **event = Pat::None(*span);
        }
        rules.push(rule);
    }
}

fn event_clauses(
    key: &str,
    ty: &TypeExpr,
    nested: bool,
    event: String,
    pat: Pat,
    expr: Expr,
    span: Span,
) -> Vec<WhereClause> {
    let payload = Pat::Var(event.clone(), span);
    let (expr, payload) = if nested {
        let init = Expr::Let {
            pat: Pat::Var(key.to_owned(), span),
            ty: Some(Box::new(TypeExpr::Option(Box::new(ty.clone())))),
            value: Box::new(Expr::None(span)),
            body: Box::new(expr),
            span,
        };
        (init, Pat::Some(Box::new(payload), span))
    } else {
        (expr, payload)
    };
    let pair = Pat::Tuple(Box::new(pat), Box::new(payload), span);
    vec![
        WhereClause::Let(pair, expr, span),
        WhereClause::Emit(Expr::Var(event, span), span),
    ]
}

fn lower_body(
    scope: &str,
    stmts: &[ComposeStmt],
    tapes: &[CoreTape],
    kinds: &BTreeMap<String, TapeKind>,
    span: Span,
    ctx: &mut ComposeContext<'_>,
) -> Result<(Vec<TapeDiff>, Vec<WhereClause>), LangError> {
    let mut names: Vec<_> = tapes.iter().map(|t| t.name.clone()).collect();
    let output = ctx.fresh("out");
    let event = ctx.fresh("event");
    let nested = stmts.iter().any(nested_emit);
    let slot = event_slot(kinds)
        .filter(|_| nested || stmts.iter().any(|s| matches!(s, ComposeStmt::Emit { .. })));
    let branch_scope = if let Some((key, _)) = slot
        && nested
    {
        names.push(key.clone());
        let name = ctx.fresh("events");
        declare_frame(&name, &names, kinds, ctx);
        name
    } else {
        scope.to_owned()
    };
    let initial = names.iter().map(|n| (n.clone(), n.clone())).collect();
    let mut diffs = vec![];
    let mut scalar = None;
    let scalar_out = ctx.fresh("scalar");
    let mut finish = |cur: &BTreeMap<String, String>, ctx: &mut ComposeContext<'_>| {
        let mut fields = vec![];
        for t in tapes {
            let n = &t.name;
            let value = Expr::Var(cur[n].clone(), span);
            let update = if let Some(TapeKind::PoolSubMachine(m)) = kinds.get(n)
                && ctx.machines[m].states.iter().any(|s| s.is_terminal)
            {
                Some(Expr::Call {
                    callee: format!("Pool__{m}__prune"),
                    args: vec![value],
                    span,
                })
            } else {
                (cur[n] != *n).then_some(value)
            };
            let update = update.filter(|_| !t.readonly);
            let after = update.as_ref().map(|_| Expr::Field {
                base: Box::new(Expr::Var(output.clone(), span)),
                field: n.clone(),
                span,
            });
            fields.push((
                n.clone(),
                update.unwrap_or_else(|| Expr::Var(n.clone(), span)),
            ));
            diffs.push(TapeDiff {
                tape: n.clone(),
                pat: Pat::Var(n.clone(), span),
                after,
                span,
            });
        }
        if slot.is_none()
            && let Some(d) = scalar_update(tapes, &mut diffs)
        {
            scalar = Some(cur[&d.tape].clone());
            d.after = Some(Expr::Var(scalar_out.clone(), span));
        }
        let result = Expr::StructLit {
            name: format!("{scope}__Frame"),
            base: None,
            fields,
            span,
        };
        if let Some(v) = scalar.as_ref().or_else(|| slot.map(|(key, _)| &cur[key])) {
            Expr::Tuple(Box::new(result), Box::new(Expr::Var(v.clone(), span)), span)
        } else {
            result
        }
    };
    let expr = lower_stmt_slice(
        &branch_scope,
        stmts,
        &names,
        kinds,
        &initial,
        &mut finish,
        ctx,
    )?;
    let pat = Pat::Var(output, span);
    let clauses = if scalar.is_some() {
        let pair = Pat::Tuple(Box::new(pat), Box::new(Pat::Var(scalar_out, span)), span);
        vec![WhereClause::Let(pair, expr, span)]
    } else if let Some((key, ty)) = slot {
        event_clauses(key, ty, nested, event, pat, expr, span)
    } else {
        vec![WhereClause::Let(pat, expr, span)]
    };
    Ok((diffs, clauses))
}

#[expect(
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "lowers compose statement slice with state threading"
)]
pub(super) fn lower_stmt_slice(
    compose_name: &str,
    stmts: &[ComposeStmt],
    tape_names: &[String],
    tape_kinds: &BTreeMap<String, TapeKind>,
    cur: &BTreeMap<String, String>,
    finish: &mut dyn FnMut(&BTreeMap<String, String>, &mut ComposeContext<'_>) -> Expr,
    ctx: &mut ComposeContext<'_>,
) -> Result<Expr, LangError> {
    let Some((first, rest)) = stmts.split_first() else {
        return Ok(finish(cur, ctx));
    };
    match first {
        ComposeStmt::Emit { expr, span } => {
            let (key, ty) = event_slot(tape_kinds).ok_or_else(|| {
                LangError::refusal("emit-without-event-tape", *span, "missing event slot")
            })?;
            let value = subst_cur_vars(&lower_compose_expr(expr, tape_kinds, ctx), cur);
            let (ty, value) = if tape_names.contains(key) {
                (
                    TypeExpr::Option(Box::new(ty.clone())),
                    Expr::Some(Box::new(value), *span),
                )
            } else {
                (ty.clone(), value)
            };
            let fresh = ctx.fresh("emitted");
            let mut next = cur.clone();
            next.insert(key.clone(), fresh.clone());
            let cont = lower_stmt_slice(
                compose_name,
                rest,
                tape_names,
                tape_kinds,
                &next,
                finish,
                ctx,
            )?;
            Ok(Expr::Let {
                pat: Pat::Var(fresh, *span),
                ty: Some(Box::new(ty)),
                value: Box::new(value),
                body: Box::new(cont),
                span: *span,
            })
        }
        ComposeStmt::Discard { expr, span } => {
            let e = subst_cur_vars(&lower_compose_expr(expr, tape_kinds, ctx), cur);
            let cont =
                lower_stmt_slice(compose_name, rest, tape_names, tape_kinds, cur, finish, ctx)?;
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
            let cont = lower_stmt_slice(
                compose_name,
                rest,
                tape_names,
                tape_kinds,
                &next_cur,
                finish,
                ctx,
            )?;
            Ok(Expr::Let {
                pat: Pat::Var(next_var, *span),
                ty: None,
                value: Box::new(v_low),
                body: Box::new(cont),
                span: *span,
            })
        }
        ComposeStmt::Let {
            pat,
            ty,
            value,
            span,
        } => {
            // Check for `let out = sub.rule(args)` or `let out = Map::map_step(coll, ...)` or `let out = Pool::map_step(coll, ...)`
            let (next_cur, bindings, val_expr) =
                lower_effectful_expr(compose_name, value, tape_names, tape_kinds, cur, ctx)?;
            let nested = bind_locals(
                tape_kinds,
                pat,
                ty.as_ref().or(local_type(tape_kinds, value, ctx).as_ref()),
                ctx,
            );
            let cont = lower_stmt_slice(
                compose_name,
                rest,
                tape_names,
                &nested,
                &next_cur,
                finish,
                ctx,
            )?;
            let body = Expr::Let {
                pat: pat.clone(),
                ty: ty.clone().map(Box::new),
                value: Box::new(val_expr),
                body: Box::new(cont),
                span: *span,
            };
            Ok(wrap_bindings(bindings, body, *span))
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
            let cont = lower_stmt_slice(
                compose_name,
                rest,
                tape_names,
                tape_kinds,
                &next_cur,
                finish,
                ctx,
            )?;
            let body = Expr::Let {
                pat: Pat::Wild(*span),
                ty: None,
                value: Box::new(val_expr),
                body: Box::new(cont),
                span: *span,
            };
            Ok(wrap_bindings(bindings, body, *span))
        }
        ComposeStmt::If {
            cond,
            then_body,
            else_body,
            span,
        } => {
            let (after_cond_cur, cond_binds, cond_val) =
                lower_effectful_expr(compose_name, cond, tape_names, tape_kinds, cur, ctx)?;
            let mut merged_cur = after_cond_cur.clone();
            let mut branch_finish =
                |cm: &BTreeMap<String, String>, _ctx: &mut ComposeContext<'_>| {
                    merged_cur.retain(|k, v| cm.get(k) == Some(v));
                    frame(compose_name, tape_names, cm, *span)
                };
            let then_e = lower_stmt_slice(
                compose_name,
                then_body,
                tape_names,
                tape_kinds,
                &after_cond_cur,
                &mut branch_finish,
                ctx,
            )?;
            let else_e = lower_stmt_slice(
                compose_name,
                else_body,
                tape_names,
                tape_kinds,
                &after_cond_cur,
                &mut branch_finish,
                ctx,
            )?;
            let merged_pat = bind_frame(compose_name, tape_names, &mut merged_cur, *span, ctx);
            let cont = lower_stmt_slice(
                compose_name,
                rest,
                tape_names,
                tape_kinds,
                &merged_cur,
                finish,
                ctx,
            )?;
            let body = Expr::Let {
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
            Ok(wrap_bindings(cond_binds, body, *span))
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
                let mut merged_cur = cur.clone();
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
                        let mut arm_finish =
                            |cm: &BTreeMap<String, String>, _ctx: &mut ComposeContext<'_>| {
                                merged_cur.retain(|k, v| k != mvar && cm.get(k) == Some(v));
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
                                Expr::StructLit {
                                    name: format!("{compose_name}__Frame"),
                                    base: Some(Box::new(frame(
                                        compose_name,
                                        tape_names,
                                        cm,
                                        *span,
                                    ))),
                                    fields: vec![(mvar.clone(), write_back)],
                                    span: *span,
                                }
                            };
                        let scope = ctx.fresh("borrow");
                        declare_frame(&scope, &arm_tapes, &arm_tk, ctx);
                        let arm_expr = lower_stmt_slice(
                            &scope,
                            body,
                            &arm_tapes,
                            &arm_tk,
                            &arm_cur,
                            &mut arm_finish,
                            ctx,
                        )?;
                        lowered_arms.push((pat.clone(), arm_expr));
                    } else {
                        let mut arm_finish =
                            |cm: &BTreeMap<String, String>, _ctx: &mut ComposeContext<'_>| {
                                merged_cur.retain(|k, v| cm.get(k) == Some(v));
                                frame(compose_name, tape_names, cm, *span)
                            };
                        let arm_expr = lower_stmt_slice(
                            compose_name,
                            body,
                            tape_names,
                            tape_kinds,
                            cur,
                            &mut arm_finish,
                            ctx,
                        )?;
                        lowered_arms.push((pat.clone(), arm_expr));
                    }
                }
                let merged_pat = bind_frame(compose_name, tape_names, &mut merged_cur, *span, ctx);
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
                let mut merged_cur = cur.clone();
                let mut branch_finish =
                    |cm: &BTreeMap<String, String>, _ctx: &mut ComposeContext<'_>| {
                        merged_cur.retain(|k, v| cm.get(k) == Some(v));
                        frame(compose_name, tape_names, cm, *span)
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
                        &mut branch_finish,
                        ctx,
                    )?;
                    lowered_arms.push((rew_pat, arm_expr));
                }
                let merged_pat = bind_frame(compose_name, tape_names, &mut merged_cur, *span, ctx);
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
            let mut merged_cur = after_scr_cur.clone();
            let mut branch_finish =
                |cm: &BTreeMap<String, String>, _ctx: &mut ComposeContext<'_>| {
                    merged_cur.retain(|k, v| cm.get(k) == Some(v));
                    frame(compose_name, tape_names, cm, *span)
                };
            let mut lowered_arms = Vec::with_capacity(arms.len());
            for (pat, body) in arms {
                let nested = bind_locals(
                    tape_kinds,
                    pat,
                    local_type(tape_kinds, scrutinee, ctx).as_ref(),
                    ctx,
                );
                let arm_expr = lower_stmt_slice(
                    compose_name,
                    body,
                    tape_names,
                    &nested,
                    &after_scr_cur,
                    &mut branch_finish,
                    ctx,
                )?;
                lowered_arms.push((pat.clone(), arm_expr));
            }
            let merged_pat = bind_frame(compose_name, tape_names, &mut merged_cur, *span, ctx);
            let cont = lower_stmt_slice(
                compose_name,
                rest,
                tape_names,
                tape_kinds,
                &merged_cur,
                finish,
                ctx,
            )?;
            let body = Expr::Let {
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
            Ok(wrap_bindings(scr_binds, body, *span))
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
            let mut loop_cur = BTreeMap::new();
            let loop_pat = bind_frame(compose_name, tape_names, &mut loop_cur, *span, ctx);
            let mut after_cur = cur.clone();
            let mut loop_finish = |cm: &BTreeMap<String, String>, _ctx: &mut ComposeContext<'_>| {
                after_cur.retain(|k, _| cm.get(k) == loop_cur.get(k));
                frame(compose_name, tape_names, cm, *span)
            };
            let elem = match local_type(tape_kinds, iter, ctx) {
                Some(TypeExpr::List(t)) => Some(*t),
                Some(TypeExpr::Map(k, v)) => Some(TypeExpr::pair(k, v)),
                _ => None,
            };
            let nested = bind_locals(tape_kinds, pat, elem.as_ref(), ctx);
            let loop_body = lower_stmt_slice(
                compose_name,
                body,
                tape_names,
                &nested,
                &loop_cur,
                &mut loop_finish,
                ctx,
            )?;
            let fold_step = Expr::Let {
                pat: loop_pat,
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
                init: Box::new(frame(compose_name, tape_names, cur, *span)),
                acc_var,
                elem_var,
                body: Box::new(fold_step),
                span: *span,
            };
            let after_pat = bind_frame(compose_name, tape_names, &mut after_cur, *span, ctx);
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
                pat: after_pat,
                ty: None,
                value: Box::new(fold_expr),
                body: Box::new(cont),
                span: *span,
            })
        }
        ComposeStmt::While { cond, body, span } => {
            let helper_name = format!("{compose_name}__while_{}", ctx.fresh("w"));
            let mut after_cur = cur.clone();
            let loop_cur: BTreeMap<String, String> =
                tape_names.iter().map(|t| (t.clone(), t.clone())).collect();
            let mut cond_low = lower_compose_expr(cond, tape_kinds, ctx);
            let mut loop_finish = |cm: &BTreeMap<String, String>, _ctx: &mut ComposeContext<'_>| {
                after_cur.retain(|k, _| cm.get(k) == loop_cur.get(k));
                frame(compose_name, tape_names, cm, *span)
            };
            let mut iteration = lower_stmt_slice(
                compose_name,
                body,
                tape_names,
                tape_kinds,
                &loop_cur,
                &mut loop_finish,
                ctx,
            )?;
            let captures =
                loop_captures(tape_names, tape_kinds, &mut cond_low, &mut iteration, *span);
            let call = |arg| Expr::Call {
                callee: helper_name.clone(),
                args: std::iter::once(arg)
                    .chain(captures.iter().map(|p| Expr::Var(p.name.clone(), *span)))
                    .collect(),
                span: *span,
            };
            let mut helper = frame_loop(
                compose_name,
                tape_names,
                helper_name.clone(),
                Expr::If {
                    cond: Box::new(cond_low),
                    then_br: Box::new(call(iteration)),
                    else_br: Box::new(frame(compose_name, tape_names, &loop_cur, *span)),
                    span: *span,
                },
                *span,
            );
            let call_expr = call(frame(compose_name, tape_names, cur, *span));
            helper.params.extend(captures);
            ctx.fns.push(helper);
            let after_pat = bind_frame(compose_name, tape_names, &mut after_cur, *span, ctx);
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
                pat: after_pat,
                ty: None,
                value: Box::new(call_expr),
                body: Box::new(cont),
                span: *span,
            })
        }
    }
}

fn local_type(
    kinds: &BTreeMap<String, TapeKind>,
    value: &Expr,
    ctx: &ComposeContext<'_>,
) -> Option<TypeExpr> {
    let locals = kinds
        .iter()
        .map(|(n, k)| (n.clone(), tape_kind_lowered_ty(Some(k))))
        .collect();
    ctx.decls.infer(value, &locals)
}

fn bind_locals(
    kinds: &BTreeMap<String, TapeKind>,
    pat: &Pat,
    ty: Option<&TypeExpr>,
    ctx: &ComposeContext<'_>,
) -> BTreeMap<String, TapeKind> {
    let mut nested = kinds.clone();
    super::rewrite::remove_pat_bindings(pat, &mut nested);
    super::collect_pat_binders(pat, ty, ctx.decls, &mut |name, _, ty, _| {
        if let Some(n) = name {
            let t = ty
                .filter(|t| **t != crate::lang::usefulness::unknown_type())
                .cloned()
                .unwrap_or(TypeExpr::Int);
            nested.insert(n.to_owned(), TapeKind::Plain(t));
        }
    });
    nested
}

fn loop_captures(
    tapes: &[String],
    kinds: &BTreeMap<String, TapeKind>,
    cond: &mut Expr,
    iteration: &mut Expr,
    span: Span,
) -> Vec<Param> {
    let mut captures = BTreeMap::new();
    let mut collect = |name: &mut String, kind: &TapeKind| {
        if !tapes.contains(name) {
            captures.insert(name.clone(), tape_kind_lowered_ty(Some(kind)));
        }
    };
    super::rewrite::visit_locals(cond, kinds, &mut collect);
    super::rewrite::visit_locals(iteration, kinds, &mut collect);
    captures
        .into_iter()
        .map(|(name, ty)| Param { name, ty, span })
        .collect()
}

pub(super) fn is_map_expr(expr: &Expr, tape_kinds: &BTreeMap<String, TapeKind>) -> bool {
    match expr {
        Expr::Var(v, _) => matches!(
            tape_kinds.get(v),
            Some(TapeKind::MapSubMachine(_, _) | TapeKind::Plain(TypeExpr::Map(_, _)))
        ),
        Expr::QualCall { ns, op, .. }
            if ns == "Map"
                && (op == "reduce_by_key" || op == "retain" || op == "empty" || op == "insert") =>
        {
            true
        }
        _ => false,
    }
}
