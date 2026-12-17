#![forbid(unsafe_code)]
//! Static `linear`/`affine` type checker for `fn`, `rule`, `test`, and `compose`.

use super::{TapeKind, rule_is_guarded};
use crate::lang::ast::{Expr, FieldPat, Linearity, Param, Pat, StructDecl, TypeExpr};
use crate::lang::core_ir::CoreMachine;
use crate::lang::span::{LangError, Span};
use std::collections::{BTreeMap, BTreeSet};

/// Compute the effective linearity of a [`TypeExpr`] from declared `linear struct` / `affine struct`
/// declarations.
#[must_use]
pub fn type_linearity(ty: &TypeExpr, struct_lin: &BTreeMap<String, Linearity>) -> Linearity {
    match ty {
        TypeExpr::Named(name, args) => {
            let own = struct_lin.get(name).copied().unwrap_or(Linearity::Copyable);
            args.iter()
                .fold(own, |acc, a| max_linearity(acc, type_linearity(a, struct_lin)))
        }
        TypeExpr::Option(t) | TypeExpr::List(t) | TypeExpr::Set(t) | TypeExpr::Pool(t) => {
            type_linearity(t, struct_lin)
        }
        TypeExpr::Map(_, v) => type_linearity(v, struct_lin),
        TypeExpr::Result(a, b) | TypeExpr::Tuple(a, b) => max_linearity(
            type_linearity(a, struct_lin),
            type_linearity(b, struct_lin),
        ),
        _ => Linearity::Copyable,
    }
}

const fn max_linearity(a: Linearity, b: Linearity) -> Linearity {
    match (a, b) {
        (Linearity::Linear, _) | (_, Linearity::Linear) => Linearity::Linear,
        (Linearity::Affine, _) | (_, Linearity::Affine) => Linearity::Affine,
        (Linearity::Copyable, Linearity::Copyable) => Linearity::Copyable,
    }
}

/// Propagate field linearity into a fixed-point `struct_linearity` table (a struct containing a
/// `linear` field is itself `Linear`, etc.).
#[must_use]
pub fn compute_struct_linearities(structs: &[StructDecl]) -> BTreeMap<String, Linearity> {
    let mut map: BTreeMap<String, Linearity> = structs
        .iter()
        .map(|s| (s.name.clone(), s.linearity))
        .collect();
    for _ in 0..structs.len().saturating_add(1) {
        let mut changed = false;
        for s in structs {
            let mut lin = map.get(&s.name).copied().unwrap_or(Linearity::Copyable);
            for f in &s.fields {
                lin = max_linearity(lin, type_linearity(&f.ty, &map));
            }
            if map.get(&s.name).copied() != Some(lin) {
                map.insert(s.name.clone(), lin);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    map
}

// =================================================================================================
// 1. Static Linearity Checker (for `fn`, `rule`, `test`, and `compose`)
// =================================================================================================

#[derive(Debug, Clone)]
pub(super) struct LinEntry {
    pub(super) lin: Linearity,
    pub(super) consumed: bool,
    pub(super) span: Span,
}

#[derive(Debug, Clone, Default)]
pub(super) struct LinEnv {
    pub(super) vars: BTreeMap<String, LinEntry>,
    pub(super) var_types: BTreeMap<String, TypeExpr>,
}

#[derive(Clone, Copy)]
pub(super) struct LinCtx<'a> {
    pub(super) struct_lin: &'a BTreeMap<String, Linearity>,
    pub(super) struct_fields: &'a BTreeMap<String, BTreeMap<String, TypeExpr>>,
    pub(super) fn_ret_types: &'a BTreeMap<String, TypeExpr>,
    pub(super) machines: &'a BTreeMap<String, CoreMachine>,
    pub(super) submachine_vars: &'a BTreeMap<String, TapeKind>,
}

impl LinEnv {
    pub(super) fn bind_pat(&mut self, pat: &Pat, ty: Option<&TypeExpr>, lin: Linearity) {
        match pat {
            Pat::Wild(psp) => {
                if lin != Linearity::Copyable {
                    let key = format!("__wild_{}_{}", psp.line, psp.col);
                    self.vars.insert(
                        key,
                        LinEntry {
                            lin,
                            consumed: false,
                            span: *psp,
                        },
                    );
                }
            }
            Pat::Var(name, psp) => {
                if let Some(t) = ty {
                    self.var_types.insert(name.clone(), t.clone());
                }
                if lin != Linearity::Copyable {
                    self.vars.insert(
                        name.clone(),
                        LinEntry {
                            lin,
                            consumed: false,
                            span: *psp,
                        },
                    );
                }
            }
            Pat::At(name, inner, psp) => {
                if lin != Linearity::Copyable {
                    self.vars.insert(
                        name.clone(),
                        LinEntry {
                            lin,
                            consumed: false,
                            span: *psp,
                        },
                    );
                }
                self.bind_pat(inner, ty, Linearity::Copyable);
            }
            Pat::Some(inner, _) => {
                let inner_ty = match ty {
                    Some(TypeExpr::Option(t)) => Some(t.as_ref()),
                    _ => None,
                };
                self.bind_pat(inner, inner_ty, lin);
            }
            Pat::Ok(inner, _) => {
                let inner_ty = match ty {
                    Some(TypeExpr::Result(t, _)) => Some(t.as_ref()),
                    _ => None,
                };
                self.bind_pat(inner, inner_ty, lin);
            }
            Pat::Err(inner, _) => {
                let inner_ty = match ty {
                    Some(TypeExpr::Result(_, e)) => Some(e.as_ref()),
                    _ => None,
                };
                self.bind_pat(inner, inner_ty, lin);
            }
            Pat::Tuple(a, b, _) => {
                let (ta, tb) = match ty {
                    Some(TypeExpr::Tuple(x, y)) => (Some(x.as_ref()), Some(y.as_ref())),
                    _ => (None, None),
                };
                self.bind_pat(a, ta, if ta.is_some() { Linearity::Copyable } else { lin });
                self.bind_pat(b, tb, if tb.is_some() { Linearity::Copyable } else { lin });
            }
            Pat::ListCons { head, tail, .. } => {
                let elem_ty = match ty {
                    Some(TypeExpr::List(t)) => Some(t.as_ref()),
                    _ => None,
                };
                self.bind_pat(head, elem_ty, lin);
                self.bind_pat(tail, ty, lin);
            }
            Pat::ListSingle(inner, _) => {
                let elem_ty = match ty {
                    Some(TypeExpr::List(t)) => Some(t.as_ref()),
                    _ => None,
                };
                self.bind_pat(inner, elem_ty, lin);
            }
            _ => {}
        }
    }

    pub(super) fn bind_pat_typed(
        &mut self,
        pat: &Pat,
        ty: Option<&TypeExpr>,
        struct_lin: &BTreeMap<String, Linearity>,
        struct_fields: &BTreeMap<String, BTreeMap<String, TypeExpr>>,
    ) {
        match pat {
            Pat::Tuple(a, b, _) => {
                if let Some(TypeExpr::Tuple(ta, tb)) = ty {
                    self.bind_pat_typed(a, Some(ta), struct_lin, struct_fields);
                    self.bind_pat_typed(b, Some(tb), struct_lin, struct_fields);
                } else {
                    let lin = ty.map_or(Linearity::Copyable, |t| type_linearity(t, struct_lin));
                    self.bind_pat(pat, ty, lin);
                }
            }
            Pat::Some(inner, _) => {
                let inner_ty = match ty {
                    Some(TypeExpr::Option(t)) => Some(t.as_ref()),
                    _ => None,
                };
                self.bind_pat_typed(inner, inner_ty, struct_lin, struct_fields);
            }
            Pat::Struct { name, fields, span } => {
                let sname = name.as_deref().or(match ty {
                    Some(TypeExpr::Named(n, _)) => Some(n.as_str()),
                    _ => None,
                });
                if let Some(sn) = sname
                    && let Some(fmap) = struct_fields.get(sn)
                {
                    let mut mentioned = BTreeSet::new();
                    for fp in fields {
                        match fp {
                            FieldPat::Shorthand(f) => {
                                mentioned.insert(f.as_str());
                                let fty = fmap.get(f);
                                self.bind_pat_typed(
                                    &Pat::Var(f.clone(), *span),
                                    fty,
                                    struct_lin,
                                    struct_fields,
                                );
                            }
                            FieldPat::Named(f, subp) => {
                                mentioned.insert(f.as_str());
                                let fty = fmap.get(f);
                                self.bind_pat_typed(subp, fty, struct_lin, struct_fields);
                            }
                            FieldPat::Rest => {}
                        }
                    }
                    // Ensure `..` in a struct pattern cannot silently drop an unmentioned linear/affine field!
                    for (fname, fty) in fmap {
                        if !mentioned.contains(fname.as_str()) {
                            let flin = type_linearity(fty, struct_lin);
                            if flin != Linearity::Copyable {
                                self.vars.insert(
                                    format!("__omitted_{sn}_{fname}"),
                                    LinEntry {
                                        lin: flin,
                                        consumed: false,
                                        span: *span,
                                    },
                                );
                            }
                        }
                    }
                } else {
                    let lin = ty.map_or(Linearity::Copyable, |t| type_linearity(t, struct_lin));
                    self.bind_pat(pat, ty, lin);
                }
            }
            _ => {
                let lin = ty.map_or(Linearity::Copyable, |t| type_linearity(t, struct_lin));
                self.bind_pat(pat, ty, lin);
            }
        }
    }

    pub(super) fn consume_var(&mut self, name: &str, sp: Span) -> Result<Linearity, LangError> {
        if let Some(entry) = self.vars.get_mut(name) {
            if entry.consumed {
                return Err(LangError::refusal(
                    "linear-already-consumed",
                    sp,
                    format!("resource `{name}` was already consumed"),
                ));
            }
            entry.consumed = true;
            return Ok(entry.lin);
        }
        Ok(Linearity::Copyable)
    }

    pub(super) fn ensure_all_consumed_since(
        &self,
        outer_keys: &BTreeSet<String>,
        sp: Span,
    ) -> Result<(), LangError> {
        for (name, entry) in &self.vars {
            if !outer_keys.contains(name) && !entry.consumed {
                let code = match entry.lin {
                    Linearity::Linear => "linear-unconsumed",
                    Linearity::Affine => "affine-unconsumed",
                    Linearity::Copyable => continue,
                };
                return Err(LangError::refusal(
                    code,
                    entry.span.merge(sp),
                    format!(
                        "{} value `{name}` was not consumed before leaving scope",
                        if entry.lin == Linearity::Linear {
                            "linear"
                        } else {
                            "affine"
                        }
                    ),
                ));
            }
        }
        Ok(())
    }
}

/// Static linearity check for a standalone expression (`fn` body, `test` body, etc.).
///
/// # Errors
///
/// Returns [`LangError::Refusal`] on linear/affine consumption or `discard(...)` violations.
pub fn check_fn_linearity(
    params: &[Param],
    body: &Expr,
    struct_lin: &BTreeMap<String, Linearity>,
    struct_fields: &BTreeMap<String, BTreeMap<String, TypeExpr>>,
    fn_ret_types: &BTreeMap<String, TypeExpr>,
    machines: &BTreeMap<String, CoreMachine>,
) -> Result<(), LangError> {
    if struct_lin.values().all(|&l| l == Linearity::Copyable) && !expr_has_discard(body) {
        return Ok(());
    }
    let mut env = LinEnv::default();
    for p in params {
        let lin = type_linearity(&p.ty, struct_lin);
        env.var_types.insert(p.name.clone(), p.ty.clone());
        if lin != Linearity::Copyable {
            env.vars.insert(
                p.name.clone(),
                LinEntry {
                    lin,
                    consumed: false,
                    span: p.span,
                },
            );
        }
    }
    let empty_sub = BTreeMap::new();
    let lctx = LinCtx {
        struct_lin,
        struct_fields,
        fn_ret_types,
        machines,
        submachine_vars: &empty_sub,
    };
    let _ = check_expr_lin(body, &mut env, lctx)?;
    env.ensure_all_consumed_since(&BTreeSet::new(), body.span())
}

pub(super) fn expr_has_discard(e: &Expr) -> bool {
    match e {
        Expr::Discard(_, _) => true,
        Expr::Let { value, body, .. } => expr_has_discard(value) || expr_has_discard(body),
        Expr::If { cond, then_br, else_br, .. } => {
            expr_has_discard(cond) || expr_has_discard(then_br) || expr_has_discard(else_br)
        }
        Expr::Match { scrutinee, arms, .. } => {
            expr_has_discard(scrutinee) || arms.iter().any(|(_, b)| expr_has_discard(b))
        }
        Expr::Tuple(a, b, _) | Expr::Binary { lhs: a, rhs: b, .. } => {
            expr_has_discard(a) || expr_has_discard(b)
        }
        Expr::Call { args, .. } | Expr::List(args, _) | Expr::QualCall { args: Some(args), .. } => {
            args.iter().any(expr_has_discard)
        }
        Expr::MethodCall { base, args, .. } => {
            expr_has_discard(base) || args.iter().any(expr_has_discard)
        }
        Expr::Assert { cond, rest, .. } => {
            expr_has_discard(cond) || rest.as_deref().is_some_and(expr_has_discard)
        }
        _ => false,
    }
}

#[expect(clippy::too_many_lines, reason = "linearity and type inference across all Expr variants")]
pub(super) fn infer_expr_lin_and_ty(
    expr: &Expr,
    env: &LinEnv,
    struct_lin: &BTreeMap<String, Linearity>,
    fn_ret_types: &BTreeMap<String, TypeExpr>,
    machines: &BTreeMap<String, CoreMachine>,
    submachine_vars: &BTreeMap<String, TapeKind>,
) -> (Linearity, Option<TypeExpr>) {
    match expr {
        Expr::Var(name, _) => {
            let ty = env.var_types.get(name).cloned();
            let lin = env
                .vars
                .get(name)
                .map(|e| e.lin)
                .or_else(|| ty.as_ref().map(|t| type_linearity(t, struct_lin)))
                .unwrap_or(Linearity::Copyable);
            (lin, ty)
        }
        Expr::StructLit { name, .. } => {
            let ty = TypeExpr::Named(name.clone(), Vec::new());
            let lin = struct_lin.get(name).copied().unwrap_or(Linearity::Copyable);
            (lin, Some(ty))
        }
        Expr::Some(inner, _) => {
            let (l, t) = infer_expr_lin_and_ty(inner, env, struct_lin, fn_ret_types, machines, submachine_vars);
            (l, t.map(|x| TypeExpr::Option(Box::new(x))))
        }
        Expr::Tuple(a, b, _) => {
            let (la, ta) = infer_expr_lin_and_ty(a, env, struct_lin, fn_ret_types, machines, submachine_vars);
            let (lb, tb) = infer_expr_lin_and_ty(b, env, struct_lin, fn_ret_types, machines, submachine_vars);
            let ty = match (ta, tb) {
                (Some(x), Some(y)) => Some(TypeExpr::Tuple(Box::new(x), Box::new(y))),
                _ => None,
            };
            (max_linearity(la, lb), ty)
        }
        Expr::Call { callee, .. } => {
            if let Some(rt) = fn_ret_types.get(callee) {
                (type_linearity(rt, struct_lin), Some(rt.clone()))
            } else {
                (Linearity::Copyable, None)
            }
        }
        Expr::MethodCall { base, method, .. } => {
            if let Expr::Var(vname, _) = base.as_ref() {
                let mname = match submachine_vars.get(vname) {
                    Some(TapeKind::SubMachine(m)) => Some(m.as_str()),
                    _ => None,
                };
                if let Some(mname) = mname
                    && let Some(m) = machines.get(mname)
                    && let Some(rule) = m.rules.iter().find(|r| r.name == *method)
                {
                    let base_ret = rule.ret_ty.clone().unwrap_or(TypeExpr::Unit);
                    let full_ret = if rule_is_guarded(rule) {
                        TypeExpr::Option(Box::new(base_ret))
                    } else {
                        base_ret
                    };
                    return (type_linearity(&full_ret, struct_lin), Some(full_ret));
                }
            }
            (Linearity::Copyable, None)
        }
        Expr::QualCall { ns, op, args: Some(args), .. } => {
            if (ns == "Map" || ns == "Pool")
                && op == "map_step"
                && args.len() == 2
                && let Expr::Var(coll, _) = &args[0]
                && let Expr::Lambda { params, body, .. } = &args[1]
                && params.len() == 2
            {
                let (k_ty, m_name) = match submachine_vars.get(coll) {
                    Some(TapeKind::MapSubMachine(kt, mn)) => (kt.clone(), mn.clone()),
                    Some(TapeKind::PoolSubMachine(mn)) => (TypeExpr::U64, mn.clone()),
                    _ => return (Linearity::Copyable, None),
                };
                let mut sub_vars = submachine_vars.clone();
                if let Pat::Var(elem_name, _) = &params[1] {
                    sub_vars.insert(elem_name.clone(), TapeKind::SubMachine(m_name));
                }
                let (bl, bt) = infer_expr_lin_and_ty(
                    body,
                    env,
                    struct_lin,
                    fn_ret_types,
                    machines,
                    &sub_vars,
                );
                let out_ty = bt.map(|t| {
                    TypeExpr::List(Box::new(TypeExpr::Tuple(Box::new(k_ty), Box::new(t))))
                });
                return (bl, out_ty);
            }
            if ns == "List" && op == "filter_map" && args.len() == 2 {
                let (_, list_ty) = infer_expr_lin_and_ty(
                    &args[0],
                    env,
                    struct_lin,
                    fn_ret_types,
                    machines,
                    submachine_vars,
                );
                if let Expr::Lambda { params, body, .. } = &args[1] {
                    let mut inner_env = env.clone();
                    if let Some(TypeExpr::List(el_ty)) = list_ty.as_ref()
                        && let Some(p) = params.first()
                    {
                        inner_env.bind_pat_typed(p, Some(el_ty), struct_lin, &BTreeMap::new());
                    }
                    let (bl, bt) = infer_expr_lin_and_ty(
                        body,
                        &inner_env,
                        struct_lin,
                        fn_ret_types,
                        machines,
                        submachine_vars,
                    );
                    let unwrapped = match bt {
                        Some(TypeExpr::Option(inner)) => Some(TypeExpr::List(inner)),
                        _ => None,
                    };
                    return (bl, unwrapped);
                }
            }
            if ns == "Map" && op == "reduce_by_key" && args.len() == 4 {
                let (il, it) = infer_expr_lin_and_ty(
                    &args[2],
                    env,
                    struct_lin,
                    fn_ret_types,
                    machines,
                    submachine_vars,
                );
                let out_ty = it.map(|v| TypeExpr::Map(Box::new(TypeExpr::U64), Box::new(v)));
                return (il, out_ty);
            }
            if ns == "Map" && op == "get" && args.len() == 2 {
                let (_, mt) = infer_expr_lin_and_ty(
                    &args[0],
                    env,
                    struct_lin,
                    fn_ret_types,
                    machines,
                    submachine_vars,
                );
                if let Some(TypeExpr::Map(_, v)) = mt {
                    let opt = TypeExpr::Option(v);
                    return (type_linearity(&opt, struct_lin), Some(opt));
                }
            }
            (Linearity::Copyable, None)
        }
        Expr::If { then_br, .. } => {
            infer_expr_lin_and_ty(then_br, env, struct_lin, fn_ret_types, machines, submachine_vars)
        }
        Expr::Match { arms, .. } => arms
            .first()
            .map_or((Linearity::Copyable, None), |(_, b)| {
                infer_expr_lin_and_ty(b, env, struct_lin, fn_ret_types, machines, submachine_vars)
            }),
        _ => (Linearity::Copyable, None),
    }
}

#[expect(clippy::too_many_lines, clippy::large_stack_frames, reason = "linearity checker over full Expr AST")]
pub(super) fn check_expr_lin(
    expr: &Expr,
    env: &mut LinEnv,
    lctx: LinCtx<'_>,
) -> Result<(Linearity, Option<TypeExpr>), LangError> {
    let struct_lin = lctx.struct_lin;
    let struct_fields = lctx.struct_fields;
    let fn_ret_types = lctx.fn_ret_types;
    let machines = lctx.machines;
    let submachine_vars = lctx.submachine_vars;
    match expr {
        Expr::Var(name, sp) => {
            let ty = env.var_types.get(name).cloned();
            let lin = env.consume_var(name, *sp)?;
            Ok((lin, ty))
        }
        Expr::Field { base, field, span } => {
            // Reading a copyable field on a linear/affine struct borrows it without consuming the struct,
            // while rejecting reads after consumption (`linear-already-consumed`) AND rejecting borrowing
            // a linear/affine field (`linear-field-borrow`; must destructure the enclosing struct instead).
            if let Expr::Var(name, sp) = base.as_ref()
                && let Some(entry) = env.vars.get(name)
                && entry.consumed
            {
                return Err(LangError::refusal(
                    "linear-already-consumed",
                    *sp,
                    format!("resource `{name}` was already consumed"),
                ));
            }
            let base_ty = if let Expr::Var(name, _) = base.as_ref() {
                env.var_types.get(name).cloned()
            } else {
                infer_expr_lin_and_ty(base, env, struct_lin, fn_ret_types, machines, submachine_vars).1
            };
            if let Some(TypeExpr::Named(sname, _)) = base_ty
                && let Some(fmap) = struct_fields.get(&sname)
                && let Some(fty) = fmap.get(field)
            {
                let flin = type_linearity(fty, struct_lin);
                if flin != Linearity::Copyable {
                    return Err(LangError::refusal(
                        "linear-field-borrow",
                        *span,
                        format!(
                            "cannot borrow linear/affine field `{field}` of `{sname}` via `.{field}`; destructure the enclosing struct instead"
                        ),
                    ));
                }
                return Ok((Linearity::Copyable, Some(fty.clone())));
            }
            Ok((Linearity::Copyable, None))
        }
        Expr::Discard(inner, sp) => {
            let (lin, _) = check_expr_lin(inner, env, lctx)?;
            if lin == Linearity::Linear {
                return Err(LangError::refusal(
                    "linear-cannot-discard",
                    *sp,
                    "cannot `discard(...)` a `linear` value; it must be consumed exactly once",
                ));
            }
            Ok((Linearity::Copyable, Some(TypeExpr::Unit)))
        }
        Expr::Let {
            pat,
            ty,
            value,
            body,
            span,
        } => {
            let outer_keys: BTreeSet<String> = env.vars.keys().cloned().collect();
            let (vlin, vty) = check_expr_lin(value, env, lctx)?;
            let eff_ty = ty.as_deref().or(vty.as_ref());
            if eff_ty.is_some() {
                env.bind_pat_typed(pat, eff_ty, struct_lin, struct_fields);
            } else {
                env.bind_pat(pat, None, vlin);
            }
            let res = check_expr_lin(body, env, lctx)?;
            env.ensure_all_consumed_since(&outer_keys, *span)?;
            // Clean out inner bindings from env
            env.vars.retain(|k, _| outer_keys.contains(k));
            Ok(res)
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            span,
        } => {
            check_expr_lin(cond, env, lctx)?;
            let mut env_then = env.clone();
            let mut env_else = env.clone();
            let res = check_expr_lin(then_br, &mut env_then, lctx)?;
            let _ = check_expr_lin(else_br, &mut env_else, lctx)?;
            reconcile_branch_envs(env, &[env_then, env_else], *span)?;
            Ok(res)
        }
        Expr::Match {
            scrutinee,
            arms,
            span,
        } => {
            let (slin, sty) = check_expr_lin(scrutinee, env, lctx)?;
            let outer_keys: BTreeSet<String> = env.vars.keys().cloned().collect();
            let mut arm_envs = Vec::with_capacity(arms.len());
            let mut ret = (Linearity::Copyable, None);
            for (i, (pat, body)) in arms.iter().enumerate() {
                let mut aenv = env.clone();
                if sty.is_some() {
                    aenv.bind_pat_typed(pat, sty.as_ref(), struct_lin, struct_fields);
                } else {
                    aenv.bind_pat(pat, None, slin);
                }
                let r = check_expr_lin(body, &mut aenv, lctx)?;
                aenv.ensure_all_consumed_since(&outer_keys, *span)?;
                aenv.vars.retain(|k, _| outer_keys.contains(k));
                if i == 0 {
                    ret = r;
                }
                arm_envs.push(aenv);
            }
            reconcile_branch_envs(env, &arm_envs, *span)?;
            Ok(ret)
        }
        Expr::Tuple(a, b, _) => {
            let (la, ta) = check_expr_lin(a, env, lctx)?;
            let (lb, tb) = check_expr_lin(b, env, lctx)?;
            let ty = match (ta, tb) {
                (Some(x), Some(y)) => Some(TypeExpr::Tuple(Box::new(x), Box::new(y))),
                _ => None,
            };
            Ok((max_linearity(la, lb), ty))
        }
        Expr::Some(inner, _) => {
            let (l, t) = check_expr_lin(inner, env, lctx)?;
            Ok((l, t.map(|x| TypeExpr::Option(Box::new(x)))))
        }
        Expr::Ok(inner, _) | Expr::Err(inner, _) => check_expr_lin(inner, env, lctx),
        Expr::StructLit {
            name, base, fields, ..
        } => {
            if let Some(b) = base {
                check_expr_lin(b, env, lctx)?;
            }
            for (_, v) in fields {
                check_expr_lin(v, env, lctx)?;
            }
            let lin = struct_lin.get(name).copied().unwrap_or(Linearity::Copyable);
            Ok((lin, Some(TypeExpr::Named(name.clone(), Vec::new()))))
        }
        Expr::CtorStruct { fields, .. } => {
            for (_, v) in fields {
                check_expr_lin(v, env, lctx)?;
            }
            Ok((Linearity::Copyable, None))
        }
        Expr::List(elems, _) => {
            let mut lin = Linearity::Copyable;
            let mut elem_ty = None;
            for el in elems {
                let (l, t) = check_expr_lin(el, env, lctx)?;
                lin = max_linearity(lin, l);
                if elem_ty.is_none() {
                    elem_ty = t;
                }
            }
            Ok((lin, elem_ty.map(|t| TypeExpr::List(Box::new(t)))))
        }
        Expr::ListCons { head, tail, .. } => {
            let (l1, _) = check_expr_lin(head, env, lctx)?;
            let (l2, t2) = check_expr_lin(tail, env, lctx)?;
            Ok((max_linearity(l1, l2), t2))
        }
        Expr::Call { callee, args, .. } => {
            for a in args {
                check_expr_lin(a, env, lctx)?;
            }
            if let Some(rt) = fn_ret_types.get(callee) {
                Ok((type_linearity(rt, struct_lin), Some(rt.clone())))
            } else {
                Ok((Linearity::Copyable, None))
            }
        }
        Expr::QualCall { args: Some(args), .. } => {
            for a in args {
                if !matches!(a, Expr::Lambda { .. }) {
                    check_expr_lin(a, env, lctx)?;
                }
            }
            Ok(infer_expr_lin_and_ty(
                expr,
                env,
                struct_lin,
                fn_ret_types,
                machines,
                submachine_vars,
            ))
        }
        Expr::MethodCall { base, args, .. } => {
            if !matches!(base.as_ref(), Expr::Var(v, _) if submachine_vars.contains_key(v)) {
                check_expr_lin(base, env, lctx)?;
            }
            for a in args {
                check_expr_lin(a, env, lctx)?;
            }
            Ok(infer_expr_lin_and_ty(
                expr,
                env,
                struct_lin,
                fn_ret_types,
                machines,
                submachine_vars,
            ))
        }
        Expr::Unary { expr: x, .. } | Expr::Try(x, _) | Expr::IsPat { expr: x, .. } => {
            check_expr_lin(x, env, lctx)
        }
        Expr::Binary { lhs, rhs, .. } => {
            check_expr_lin(lhs, env, lctx)?;
            check_expr_lin(rhs, env, lctx)?;
            Ok((Linearity::Copyable, None))
        }
        Expr::Assert { cond, rest, .. } => {
            check_expr_lin(cond, env, lctx)?;
            if let Some(r) = rest {
                check_expr_lin(r, env, lctx)
            } else {
                Ok((Linearity::Copyable, Some(TypeExpr::Unit)))
            }
        }
        _ => Ok((Linearity::Copyable, None)),
    }
}

pub(super) fn reconcile_branch_envs(
    target: &mut LinEnv,
    branches: &[LinEnv],
    sp: Span,
) -> Result<(), LangError> {
    if branches.is_empty() {
        return Ok(());
    }
    for (name, entry) in &mut target.vars {
        if entry.consumed {
            continue;
        }
        let any_consumed = branches
            .iter()
            .any(|b| b.vars.get(name).is_some_and(|e| e.consumed));
        let all_consumed = branches
            .iter()
            .all(|b| b.vars.get(name).is_some_and(|e| e.consumed));
        if any_consumed && !all_consumed {
            let code = if entry.lin == Linearity::Linear {
                "linear-unconsumed"
            } else {
                "affine-unconsumed"
            };
            return Err(LangError::refusal(
                code,
                sp,
                format!("resource `{name}` consumed in some branches but not others"),
            ));
        }
        if all_consumed {
            entry.consumed = true;
        }
    }
    Ok(())
}
