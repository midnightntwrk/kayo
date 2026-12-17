#![forbid(unsafe_code)]
//! Rewriting `compose` sub-machine initializers in `test` blocks and variable substitution helpers.

use super::SealedCompose;
use crate::lang::ast::{Expr, FieldPat, Pat, TypeExpr};
use crate::lang::core_ir::CoreMachine;
use std::collections::BTreeMap;

/// Rewrite sub-machine `M::init({ ... })` and `Pool::empty()` inside `test` expressions when used
/// as tape initializers for a `compose` machine (e.g. `Battle::run({ joypad: Joypad::init({ ... }), projectiles: Pool::empty() })`).
#[must_use]
#[expect(clippy::too_many_lines, reason = "rewrites compose test initializers across Expr variants")]
pub fn rewrite_test_compose_inits(
    expr: &Expr,
    machines: &BTreeMap<String, CoreMachine>,
    composes: &BTreeMap<String, SealedCompose>,
) -> Expr {
    match expr {
        Expr::MachineInit {
            machine,
            fields,
            hook_binds,
            span,
        } => {
            let new_fields = rewrite_compose_init_fields(machine, fields, machines, composes);
            Expr::MachineInit {
                machine: machine.clone(),
                fields: new_fields,
                hook_binds: hook_binds.clone(),
                span: *span,
            }
        }
        Expr::MachineRun {
            machine,
            fields,
            handle_arms,
            hook_binds,
            span,
        } => {
            let new_fields = rewrite_compose_init_fields(machine, fields, machines, composes);
            Expr::MachineRun {
                machine: machine.clone(),
                fields: new_fields,
                handle_arms: handle_arms.clone(),
                hook_binds: hook_binds.clone(),
                span: *span,
            }
        }
        Expr::Let {
            pat,
            ty,
            value,
            body,
            span,
        } => {
            let new_body = rewrite_test_compose_inits(body, machines, composes);
            let new_val = if let Pat::Var(vname, _) = pat {
                if let Some(exp_ty) = infer_var_expected_compose_ty(vname, body, composes) {
                    rewrite_submachine_value(value, Some(&exp_ty), machines, composes)
                } else {
                    rewrite_test_compose_inits(value, machines, composes)
                }
            } else {
                rewrite_test_compose_inits(value, machines, composes)
            };
            Expr::Let {
                pat: pat.clone(),
                ty: ty.clone(),
                value: Box::new(new_val),
                body: Box::new(new_body),
                span: *span,
            }
        }
        Expr::MethodCall {
            base,
            method,
            args,
            span,
        } => Expr::MethodCall {
            base: Box::new(rewrite_test_compose_inits(base, machines, composes)),
            method: method.clone(),
            args: args
                .iter()
                .map(|a| rewrite_test_compose_inits(a, machines, composes))
                .collect(),
            span: *span,
        },
        Expr::Field { base, field, span } => Expr::Field {
            base: Box::new(rewrite_test_compose_inits(base, machines, composes)),
            field: field.clone(),
            span: *span,
        },
        Expr::Tuple(a, b, sp) => Expr::Tuple(
            Box::new(rewrite_test_compose_inits(a, machines, composes)),
            Box::new(rewrite_test_compose_inits(b, machines, composes)),
            *sp,
        ),
        Expr::Assert { cond, rest, span } => Expr::Assert {
            cond: Box::new(rewrite_test_compose_inits(cond, machines, composes)),
            rest: rest
                .as_ref()
                .map(|r| Box::new(rewrite_test_compose_inits(r, machines, composes))),
            span: *span,
        },
        Expr::Call { callee, args, span } => Expr::Call {
            callee: callee.clone(),
            args: args
                .iter()
                .map(|a| rewrite_test_compose_inits(a, machines, composes))
                .collect(),
            span: *span,
        },
        Expr::QualCall {
            ns,
            op,
            args: Some(args),
            span,
        } => Expr::QualCall {
            ns: ns.clone(),
            op: op.clone(),
            args: Some(
                args.iter()
                    .map(|a| rewrite_test_compose_inits(a, machines, composes))
                    .collect(),
            ),
            span: *span,
        },
        Expr::If {
            cond,
            then_br,
            else_br,
            span,
        } => Expr::If {
            cond: Box::new(rewrite_test_compose_inits(cond, machines, composes)),
            then_br: Box::new(rewrite_test_compose_inits(then_br, machines, composes)),
            else_br: Box::new(rewrite_test_compose_inits(else_br, machines, composes)),
            span: *span,
        },
        Expr::Match {
            scrutinee,
            arms,
            span,
        } => Expr::Match {
            scrutinee: Box::new(rewrite_test_compose_inits(scrutinee, machines, composes)),
            arms: arms
                .iter()
                .map(|(p, b)| (p.clone(), rewrite_test_compose_inits(b, machines, composes)))
                .collect(),
            span: *span,
        },
        Expr::Binary { op, lhs, rhs, span } => Expr::Binary {
            op: *op,
            lhs: Box::new(rewrite_test_compose_inits(lhs, machines, composes)),
            rhs: Box::new(rewrite_test_compose_inits(rhs, machines, composes)),
            span: *span,
        },
        _ => expr.clone(),
    }
}

pub(super) fn infer_var_expected_compose_ty(
    vname: &str,
    expr: &Expr,
    composes: &BTreeMap<String, SealedCompose>,
) -> Option<TypeExpr> {
    match expr {
        Expr::MachineInit {
            machine, fields, ..
        }
        | Expr::MachineRun {
            machine, fields, ..
        } => {
            if let Some(comp) = composes.get(machine) {
                for (fname, fexpr) in fields {
                    let fty = comp.raw_tapes.iter().find(|t| t.name == *fname).map(|t| &t.ty);
                    if let Some(found) = find_var_ty_in_expected(vname, fexpr, fty, composes) {
                        return Some(found);
                    }
                }
            }
            for (_, fexpr) in fields {
                if let Some(found) = infer_var_expected_compose_ty(vname, fexpr, composes) {
                    return Some(found);
                }
            }
            None
        }
        Expr::Let { pat, value, body, .. } => {
            if let Pat::Var(bound_v, _) = pat
                && let Some(bound_ty) = infer_var_expected_compose_ty(bound_v, body, composes)
                && let Some(found) = find_var_ty_in_expected(vname, value, Some(&bound_ty), composes)
            {
                return Some(found);
            }
            infer_var_expected_compose_ty(vname, value, composes)
                .or_else(|| infer_var_expected_compose_ty(vname, body, composes))
        }
        Expr::MethodCall { base, args, .. } => {
            infer_var_expected_compose_ty(vname, base, composes)
                .or_else(|| args.iter().find_map(|a| infer_var_expected_compose_ty(vname, a, composes)))
        }
        Expr::Field { base, .. }
        | Expr::Some(base, _)
        | Expr::Ok(base, _)
        | Expr::Err(base, _) => infer_var_expected_compose_ty(vname, base, composes),
        Expr::Tuple(a, b, _) | Expr::Binary { lhs: a, rhs: b, .. } => {
            infer_var_expected_compose_ty(vname, a, composes)
                .or_else(|| infer_var_expected_compose_ty(vname, b, composes))
        }
        Expr::Call { args, .. } | Expr::List(args, _) => args
            .iter()
            .find_map(|a| infer_var_expected_compose_ty(vname, a, composes)),
        Expr::QualCall { args: Some(args), .. } => args
            .iter()
            .find_map(|a| infer_var_expected_compose_ty(vname, a, composes)),
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => infer_var_expected_compose_ty(vname, cond, composes)
            .or_else(|| infer_var_expected_compose_ty(vname, then_br, composes))
            .or_else(|| infer_var_expected_compose_ty(vname, else_br, composes)),
        Expr::Match { scrutinee, arms, .. } => {
            infer_var_expected_compose_ty(vname, scrutinee, composes)
                .or_else(|| arms.iter().find_map(|(_, b)| infer_var_expected_compose_ty(vname, b, composes)))
        }
        Expr::Assert { cond, rest, .. } => infer_var_expected_compose_ty(vname, cond, composes)
            .or_else(|| {
                rest.as_deref()
                    .and_then(|r| infer_var_expected_compose_ty(vname, r, composes))
            }),
        _ => None,
    }
}

pub(super) fn find_var_ty_in_expected(
    vname: &str,
    expr: &Expr,
    expected_ty: Option<&TypeExpr>,
    composes: &BTreeMap<String, SealedCompose>,
) -> Option<TypeExpr> {
    match expr {
        Expr::Var(v, _) if v == vname => expected_ty.cloned(),
        Expr::QualCall {
            ns,
            op,
            args: Some(args),
            ..
        } if ns == "Map" && op == "insert" && args.len() == 3 => {
            let val_ty = match expected_ty {
                Some(TypeExpr::Map(_, vt)) => Some(vt.as_ref()),
                _ => None,
            };
            find_var_ty_in_expected(vname, &args[0], expected_ty, composes)
                .or_else(|| find_var_ty_in_expected(vname, &args[2], val_ty, composes))
        }
        Expr::MachineInit {
            machine, fields, ..
        } => {
            if let Some(comp) = composes.get(machine) {
                for (fname, fexpr) in fields {
                    let fty = comp.raw_tapes.iter().find(|t| t.name == *fname).map(|t| &t.ty);
                    if let Some(found) = find_var_ty_in_expected(vname, fexpr, fty, composes) {
                        return Some(found);
                    }
                }
            }
            None
        }
        _ => None,
    }
}

pub(super) fn rewrite_compose_init_fields(
    machine: &str,
    fields: &[(String, Expr)],
    machines: &BTreeMap<String, CoreMachine>,
    composes: &BTreeMap<String, SealedCompose>,
) -> Vec<(String, Expr)> {
    let Some(comp) = composes.get(machine) else {
        return fields
            .iter()
            .map(|(k, v)| (k.clone(), rewrite_test_compose_inits(v, machines, composes)))
            .collect();
    };
    fields
        .iter()
        .map(|(k, v)| {
            let expected_ty = comp.raw_tapes.iter().find(|t| t.name == *k).map(|t| &t.ty);
            (
                k.clone(),
                rewrite_submachine_value(v, expected_ty, machines, composes),
            )
        })
        .collect()
}

pub(super) fn rewrite_submachine_value(
    expr: &Expr,
    expected_ty: Option<&TypeExpr>,
    machines: &BTreeMap<String, CoreMachine>,
    composes: &BTreeMap<String, SealedCompose>,
) -> Expr {
    let sp = expr.span();
    match expr {
        Expr::MachineInit {
            machine, fields, ..
        } => {
            if let Some(m) = machines.get(machine) {
                let mut f_inits = rewrite_compose_init_fields(machine, fields, machines, composes);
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
        Expr::QualCall {
            ns,
            op,
            args: Some(args),
            ..
        } if ns == "Pool" && op == "empty" && args.is_empty() => {
            if let Some(TypeExpr::Pool(inner)) = expected_ty
                && let TypeExpr::Named(mname, _) = inner.as_ref()
            {
                return Expr::StructLit {
                    name: format!("Pool__{mname}"),
                    base: None,
                    fields: vec![
                        ("next_id".to_owned(), Expr::Int(0, sp)),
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
                };
            }
            expr.clone()
        }
        Expr::QualCall {
            ns,
            op,
            args: Some(args),
            ..
        } if ns == "Map" && op == "insert" && args.len() == 3 => {
            let val_ty = match expected_ty {
                Some(TypeExpr::Map(_, v)) => Some(v.as_ref()),
                _ => None,
            };
            Expr::QualCall {
                ns: ns.clone(),
                op: op.clone(),
                args: Some(vec![
                    rewrite_submachine_value(&args[0], expected_ty, machines, composes),
                    rewrite_submachine_value(&args[1], None, machines, composes),
                    rewrite_submachine_value(&args[2], val_ty, machines, composes),
                ]),
                span: sp,
            }
        }
        _ => rewrite_test_compose_inits(expr, machines, composes),
    }
}

#[expect(clippy::too_many_lines, reason = "substitutes current tape variable versions across Expr variants")]
pub(super) fn subst_cur_vars(expr: &Expr, cur: &BTreeMap<String, String>) -> Expr {
    match expr {
        Expr::Var(v, sp) => Expr::Var(cur.get(v).cloned().unwrap_or_else(|| v.clone()), *sp),
        Expr::Tuple(a, b, sp) => Expr::Tuple(
            Box::new(subst_cur_vars(a, cur)),
            Box::new(subst_cur_vars(b, cur)),
            *sp,
        ),
        Expr::Some(x, sp) => Expr::Some(Box::new(subst_cur_vars(x, cur)), *sp),
        Expr::Ok(x, sp) => Expr::Ok(Box::new(subst_cur_vars(x, cur)), *sp),
        Expr::Err(x, sp) => Expr::Err(Box::new(subst_cur_vars(x, cur)), *sp),
        Expr::Unary { op, expr: x, span } => Expr::Unary {
            op: *op,
            expr: Box::new(subst_cur_vars(x, cur)),
            span: *span,
        },
        Expr::Binary { op, lhs, rhs, span } => Expr::Binary {
            op: *op,
            lhs: Box::new(subst_cur_vars(lhs, cur)),
            rhs: Box::new(subst_cur_vars(rhs, cur)),
            span: *span,
        },
        Expr::Field { base, field, span } => Expr::Field {
            base: Box::new(subst_cur_vars(base, cur)),
            field: field.clone(),
            span: *span,
        },
        Expr::IsPat { expr: x, pat, span } => Expr::IsPat {
            expr: Box::new(subst_cur_vars(x, cur)),
            pat: pat.clone(),
            span: *span,
        },
        Expr::If {
            cond,
            then_br,
            else_br,
            span,
        } => Expr::If {
            cond: Box::new(subst_cur_vars(cond, cur)),
            then_br: Box::new(subst_cur_vars(then_br, cur)),
            else_br: Box::new(subst_cur_vars(else_br, cur)),
            span: *span,
        },
        Expr::Match {
            scrutinee,
            arms,
            span,
        } => Expr::Match {
            scrutinee: Box::new(subst_cur_vars(scrutinee, cur)),
            arms: arms
                .iter()
                .map(|(p, b)| {
                    let mut sub = cur.clone();
                    remove_pat_bindings(p, &mut sub);
                    (p.clone(), subst_cur_vars(b, &sub))
                })
                .collect(),
            span: *span,
        },
        Expr::Let {
            pat,
            ty,
            value,
            body,
            span,
        } => {
            let v = subst_cur_vars(value, cur);
            let mut sub = cur.clone();
            remove_pat_bindings(pat, &mut sub);
            Expr::Let {
                pat: pat.clone(),
                ty: ty.clone(),
                value: Box::new(v),
                body: Box::new(subst_cur_vars(body, &sub)),
                span: *span,
            }
        }
        Expr::Call { callee, args, span } => Expr::Call {
            callee: callee.clone(),
            args: args.iter().map(|a| subst_cur_vars(a, cur)).collect(),
            span: *span,
        },
        Expr::QualCall {
            ns,
            op,
            args: Some(args),
            span,
        } => Expr::QualCall {
            ns: ns.clone(),
            op: op.clone(),
            args: Some(args.iter().map(|a| subst_cur_vars(a, cur)).collect()),
            span: *span,
        },
        Expr::Lambda { params, body, span } => {
            let mut sub = cur.clone();
            for p in params {
                remove_pat_bindings(p, &mut sub);
            }
            Expr::Lambda {
                params: params.clone(),
                body: Box::new(subst_cur_vars(body, &sub)),
                span: *span,
            }
        }
        Expr::List(es, sp) => Expr::List(es.iter().map(|e| subst_cur_vars(e, cur)).collect(), *sp),
        Expr::StructLit {
            name,
            base,
            fields,
            span,
        } => Expr::StructLit {
            name: name.clone(),
            base: base.as_ref().map(|b| Box::new(subst_cur_vars(b, cur))),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), subst_cur_vars(v, cur)))
                .collect(),
            span: *span,
        },
        Expr::CtorStruct {
            enum_name,
            variant,
            fields,
            span,
        } => Expr::CtorStruct {
            enum_name: enum_name.clone(),
            variant: variant.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), subst_cur_vars(v, cur)))
                .collect(),
            span: *span,
        },
        Expr::Discard(inner, sp) => Expr::Discard(Box::new(subst_cur_vars(inner, cur)), *sp),
        _ => expr.clone(),
    }
}

pub(super) fn remove_pat_bindings(pat: &Pat, map: &mut BTreeMap<String, String>) {
    match pat {
        Pat::Var(v, _) => {
            map.remove(v);
        }
        Pat::At(v, inner, _) => {
            map.remove(v);
            remove_pat_bindings(inner, map);
        }
        Pat::Some(p, _) | Pat::Ok(p, _) | Pat::Err(p, _) | Pat::ListSingle(p, _) => {
            remove_pat_bindings(p, map);
        }
        Pat::Tuple(a, b, _) | Pat::Or(a, b, _) => {
            remove_pat_bindings(a, map);
            remove_pat_bindings(b, map);
        }
        Pat::ListCons { head, tail, .. } => {
            remove_pat_bindings(head, map);
            remove_pat_bindings(tail, map);
        }
        Pat::Ctor { args, .. } => {
            for a in args {
                remove_pat_bindings(a, map);
            }
        }
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
            for f in fields {
                match f {
                    FieldPat::Named(_, p) => remove_pat_bindings(p, map),
                    FieldPat::Shorthand(s) => {
                        map.remove(s);
                    }
                    FieldPat::Rest => {}
                }
            }
        }
        _ => {}
    }
}
