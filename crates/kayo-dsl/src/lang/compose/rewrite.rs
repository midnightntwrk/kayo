#![forbid(unsafe_code)]
//! World-2 (`test`, `query`, `law`) sub-machine & `Pool<M>` expression rewriting.

use crate::lang::ast::{Expr, TypeExpr, VariantKind};
use crate::lang::core_ir::CoreMachine;
use crate::lang::span::Span;
use std::collections::BTreeMap;

/// Rewrite sub-machine `M::init({ ... })`, `Pool::empty()`, `Pool::len(...)`, and
/// `Pool::entries(...)` inside World-2 `test`, `query`, and `law` expressions.
#[must_use]
pub fn rewrite_submachine_inits(
    expr: &Expr,
    machines: &BTreeMap<String, CoreMachine>,
) -> Expr {
    rewrite_expr(expr, None, machines)
}

pub(crate) fn rewrite_with_decls(
    expr: &Expr,
    machines: &BTreeMap<String, CoreMachine>,
) -> Expr {
    rewrite_expr(expr, None, machines)
}

#[expect(clippy::too_many_lines, reason = "exhaustive Expr AST traversal for sub-machine lowering")]
fn rewrite_expr(
    expr: &Expr,
    expected_ty: Option<&TypeExpr>,
    machines: &BTreeMap<String, CoreMachine>,
) -> Expr {
    match expr {
        Expr::MachineInit {
            machine,
            fields,
            hook_binds,
            span,
        } => {
            if let Some(TypeExpr::Named(inst_name, _)) = expected_ty
                && inst_name == &format!("{machine}__Inst")
            {
                return build_submachine_inst_lit(machine, fields, *span, machines);
            }
            let new_fields = rewrite_machine_init_fields(machine, fields, machines);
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
            let new_fields = rewrite_machine_init_fields(machine, fields, machines);
            Expr::MachineRun {
                machine: machine.clone(),
                fields: new_fields,
                handle_arms: handle_arms.clone(),
                hook_binds: hook_binds.clone(),
                span: *span,
            }
        }
        Expr::QualCall {
            ns,
            op,
            args: Some(args),
            span,
        } => match (ns.as_str(), op.as_str()) {
            ("Pool", "empty") if args.is_empty() => {
                if let Some(TypeExpr::Named(pname, _)) = expected_ty
                    && pname.starts_with("Pool__")
                {
                    return Expr::Call {
                        callee: format!("{pname}__empty"),
                        args: Vec::new(),
                        span: *span,
                    };
                }
                expr.clone()
            }
            ("Pool", "len") if args.len() == 1 => Expr::QualCall {
                ns: "List".to_owned(),
                op: "len".to_owned(),
                args: Some(vec![Expr::QualCall {
                    ns: "Map".to_owned(),
                    op: "entries".to_owned(),
                    args: Some(vec![Expr::Field {
                        base: Box::new(rewrite_expr(&args[0], None, machines)),
                        field: "items".to_owned(),
                        span: *span,
                    }]),
                    span: *span,
                }]),
                span: *span,
            },
            ("Pool", "entries") if args.len() == 1 => Expr::QualCall {
                ns: "Map".to_owned(),
                op: "entries".to_owned(),
                args: Some(vec![Expr::Field {
                    base: Box::new(rewrite_expr(&args[0], None, machines)),
                    field: "items".to_owned(),
                    span: *span,
                }]),
                span: *span,
            },
            ("Map", "insert") if args.len() == 3 => {
                let val_ty = match expected_ty {
                    Some(TypeExpr::Map(_, v)) => Some(v.as_ref()),
                    _ => None,
                };
                Expr::QualCall {
                    ns: "Map".to_owned(),
                    op: "insert".to_owned(),
                    args: Some(vec![
                        rewrite_expr(&args[0], expected_ty, machines),
                        rewrite_expr(&args[1], None, machines),
                        rewrite_expr(&args[2], val_ty, machines),
                    ]),
                    span: *span,
                }
            }
            ("Pool", "spawn") if args.len() == 2 => {
                if let Some(TypeExpr::Named(pname, _)) = expected_ty
                    && let Some(mname) = pname.strip_prefix("Pool__")
                {
                    let inst_ty = TypeExpr::Named(format!("{mname}__Inst"), Vec::new());
                    return Expr::Call {
                        callee: format!("{pname}__spawn"),
                        args: vec![
                            rewrite_expr(&args[0], expected_ty, machines),
                            rewrite_expr(&args[1], Some(&inst_ty), machines),
                        ],
                        span: *span,
                    };
                }
                Expr::QualCall {
                    ns: ns.clone(),
                    op: op.clone(),
                    args: Some(args.iter().map(|a| rewrite_expr(a, None, machines)).collect()),
                    span: *span,
                }
            }
            _ => Expr::QualCall {
                ns: ns.clone(),
                op: op.clone(),
                args: Some(args.iter().map(|a| rewrite_expr(a, None, machines)).collect()),
                span: *span,
            },
        },
        Expr::Let {
            pat,
            ty,
            value,
            body,
            span,
        } => {
            let new_body = rewrite_expr(body, expected_ty, machines);
            let inferred_ty = if let crate::lang::ast::Pat::Var(vname, _) = pat {
                infer_var_expected_tape_ty(vname, &new_body, expected_ty, machines)
            } else {
                None
            };
            let new_val = rewrite_expr(value, inferred_ty.as_ref().or(ty.as_deref()), machines);
            Expr::Let {
                pat: pat.clone(),
                ty: ty.clone().or_else(|| inferred_ty.map(Box::new)),
                value: Box::new(new_val),
                body: Box::new(new_body),
                span: *span,
            }
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            span,
        } => Expr::If {
            cond: Box::new(rewrite_expr(cond, None, machines)),
            then_br: Box::new(rewrite_expr(then_br, expected_ty, machines)),
            else_br: Box::new(rewrite_expr(else_br, expected_ty, machines)),
            span: *span,
        },
        Expr::Match {
            scrutinee,
            arms,
            span,
        } => Expr::Match {
            scrutinee: Box::new(rewrite_expr(scrutinee, None, machines)),
            arms: arms
                .iter()
                .map(|(p, b)| (p.clone(), rewrite_expr(b, expected_ty, machines)))
                .collect(),
            span: *span,
        },
        Expr::TemporalMatch {
            trace,
            s1,
            mid,
            s2,
            clauses,
            then_br,
            else_br,
            span,
        } => Expr::TemporalMatch {
            trace: Box::new(rewrite_expr(trace, None, machines)),
            s1: s1.clone(),
            mid: mid.clone(),
            s2: s2.clone(),
            clauses: clauses.clone(),
            then_br: Box::new(rewrite_expr(then_br, expected_ty, machines)),
            else_br: Box::new(rewrite_expr(else_br, expected_ty, machines)),
            span: *span,
        },
        Expr::Tuple(a, b, span) => Expr::Tuple(
            Box::new(rewrite_expr(a, None, machines)),
            Box::new(rewrite_expr(b, None, machines)),
            *span,
        ),
        Expr::Binary { op, lhs, rhs, span } => Expr::Binary {
            op: *op,
            lhs: Box::new(rewrite_expr(lhs, None, machines)),
            rhs: Box::new(rewrite_expr(rhs, None, machines)),
            span: *span,
        },
        Expr::Unary { op, expr: x, span } => Expr::Unary {
            op: *op,
            expr: Box::new(rewrite_expr(x, None, machines)),
            span: *span,
        },
        Expr::Some(x, sp) => Expr::Some(Box::new(rewrite_expr(x, None, machines)), *sp),
        Expr::Ok(x, sp) => Expr::Ok(Box::new(rewrite_expr(x, None, machines)), *sp),
        Expr::Err(x, sp) => Expr::Err(Box::new(rewrite_expr(x, None, machines)), *sp),
        Expr::Try(x, sp) => Expr::Try(Box::new(rewrite_expr(x, None, machines)), *sp),
        Expr::Discard(x, sp) => Expr::Discard(Box::new(rewrite_expr(x, None, machines)), *sp),
        Expr::Field { base, field, span } => Expr::Field {
            base: Box::new(rewrite_expr(base, None, machines)),
            field: field.clone(),
            span: *span,
        },
        Expr::IsPat { expr: x, pat, span } => Expr::IsPat {
            expr: Box::new(rewrite_expr(x, None, machines)),
            pat: pat.clone(),
            span: *span,
        },
        Expr::List(es, sp) => Expr::List(
            es.iter().map(|e| rewrite_expr(e, None, machines)).collect(),
            *sp,
        ),
        Expr::ListCons { head, tail, span } => Expr::ListCons {
            head: Box::new(rewrite_expr(head, None, machines)),
            tail: Box::new(rewrite_expr(tail, None, machines)),
            span: *span,
        },
        Expr::Call { callee, args, span } => Expr::Call {
            callee: callee.clone(),
            args: args.iter().map(|a| rewrite_expr(a, None, machines)).collect(),
            span: *span,
        },
        Expr::MethodCall {
            base,
            method,
            args,
            span,
        } => Expr::MethodCall {
            base: Box::new(rewrite_expr(base, None, machines)),
            method: method.clone(),
            args: args.iter().map(|a| rewrite_expr(a, None, machines)).collect(),
            span: *span,
        },
        Expr::Assert { cond, rest, span } => Expr::Assert {
            cond: Box::new(rewrite_expr(cond, None, machines)),
            rest: rest
                .as_ref()
                .map(|r| Box::new(rewrite_expr(r, expected_ty, machines))),
            span: *span,
        },
        Expr::ListFold {
            list,
            init,
            acc_var,
            elem_var,
            body,
            span,
        } => Expr::ListFold {
            list: Box::new(rewrite_expr(list, None, machines)),
            init: Box::new(rewrite_expr(init, None, machines)),
            acc_var: acc_var.clone(),
            elem_var: elem_var.clone(),
            body: Box::new(rewrite_expr(body, None, machines)),
            span: *span,
        },
        Expr::StructLit {
            name,
            base,
            fields,
            span,
        } => Expr::StructLit {
            name: name.clone(),
            base: base
                .as_ref()
                .map(|b| Box::new(rewrite_expr(b, None, machines))),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), rewrite_expr(v, None, machines)))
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
                .map(|(k, v)| (k.clone(), rewrite_expr(v, None, machines)))
                .collect(),
            span: *span,
        },
        Expr::Forall {
            var,
            list_id,
            pred,
            span,
        } => Expr::Forall {
            var: var.clone(),
            list_id: list_id.clone(),
            pred: Box::new(rewrite_expr(pred, None, machines)),
            span: *span,
        },
        Expr::Exists {
            var,
            list_id,
            pred,
            span,
        } => Expr::Exists {
            var: var.clone(),
            list_id: list_id.clone(),
            pred: Box::new(rewrite_expr(pred, None, machines)),
            span: *span,
        },
        _ => expr.clone(),
    }
}

fn rewrite_machine_init_fields(
    machine: &str,
    fields: &[(String, Expr)],
    machines: &BTreeMap<String, CoreMachine>,
) -> Vec<(String, Expr)> {
    let m = machines.get(machine);
    fields
        .iter()
        .map(|(fname, fexpr)| {
            let exp_ty = m.and_then(|cm| cm.tapes.iter().find(|t| t.name == *fname).map(|t| &t.ty));
            (fname.clone(), rewrite_expr(fexpr, exp_ty, machines))
        })
        .collect()
}

fn build_submachine_inst_lit(
    machine: &str,
    fields: &[(String, Expr)],
    span: Span,
    machines: &BTreeMap<String, CoreMachine>,
) -> Expr {
    let mut out = Vec::new();
    if let Some(m) = machines.get(machine)
        && let Some(first_st) = m.states.first()
    {
        let st_expr = match &first_st.kind {
            VariantKind::Unit => Expr::QualCall {
                ns: format!("{machine}__State"),
                op: first_st.name.clone(),
                args: None,
                span,
            },
            VariantKind::Tuple(_) | VariantKind::Struct(_) => Expr::QualCall {
                ns: format!("{machine}__State"),
                op: first_st.name.clone(),
                args: Some(Vec::new()),
                span,
            },
        };
        out.push(("__state".to_owned(), st_expr));
    }
    let rewritten = rewrite_machine_init_fields(machine, fields, machines);
    out.extend(rewritten);
    Expr::StructLit {
        name: format!("{machine}__Inst"),
        base: None,
        fields: out,
        span,
    }
}

fn infer_var_expected_tape_ty(
    vname: &str,
    expr: &Expr,
    expr_expected: Option<&TypeExpr>,
    machines: &BTreeMap<String, CoreMachine>,
) -> Option<TypeExpr> {
    match expr {
        Expr::Var(v, _) if v == vname => expr_expected.cloned(),
        Expr::MachineInit {
            machine, fields, ..
        }
        | Expr::MachineRun {
            machine, fields, ..
        } => {
            let m = machines.get(machine)?;
            for (fname, fexpr) in fields {
                let fty = m.tapes.iter().find(|t| t.name == *fname).map(|t| &t.ty);
                if let Some(found) = infer_var_expected_tape_ty(vname, fexpr, fty, machines) {
                    return Some(found);
                }
            }
            None
        }
        Expr::QualCall {
            ns,
            op,
            args: Some(args),
            ..
        } => {
            if ns == "Map" && op == "insert" && args.len() == 3 {
                let val_ty = match expr_expected {
                    Some(TypeExpr::Map(_, v)) => Some(v.as_ref()),
                    _ => None,
                };
                return infer_var_expected_tape_ty(vname, &args[0], expr_expected, machines)
                    .or_else(|| infer_var_expected_tape_ty(vname, &args[1], None, machines))
                    .or_else(|| infer_var_expected_tape_ty(vname, &args[2], val_ty, machines));
            }
            if ns == "Pool" && op == "spawn" && args.len() == 2 {
                let elem_ty = match expr_expected {
                    Some(TypeExpr::Named(pname, _)) => pname
                        .strip_prefix("Pool__")
                        .map(|m| TypeExpr::Named(format!("{m}__Inst"), Vec::new())),
                    _ => None,
                };
                return infer_var_expected_tape_ty(vname, &args[0], expr_expected, machines)
                    .or_else(|| {
                        infer_var_expected_tape_ty(vname, &args[1], elem_ty.as_ref(), machines)
                    });
            }
            args.iter()
                .find_map(|a| infer_var_expected_tape_ty(vname, a, None, machines))
        }
        Expr::Let {
            pat,
            ty,
            value,
            body,
            ..
        } => {
            // Propagate transitive let-bindings: `let m0 = ...; let m1 = Map::insert(m0, ...); ...`
            let bound_ty = if let crate::lang::ast::Pat::Var(bname, _) = pat {
                infer_var_expected_tape_ty(bname, body, expr_expected, machines)
                    .or_else(|| ty.as_deref().cloned())
            } else {
                ty.as_deref().cloned()
            };
            infer_var_expected_tape_ty(vname, value, bound_ty.as_ref(), machines)
                .or_else(|| infer_var_expected_tape_ty(vname, body, expr_expected, machines))
        }
        Expr::Tuple(a, b, _) | Expr::Binary { lhs: a, rhs: b, .. } => {
            infer_var_expected_tape_ty(vname, a, None, machines)
                .or_else(|| infer_var_expected_tape_ty(vname, b, None, machines))
        }
        Expr::MethodCall { base, args, .. } => {
            infer_var_expected_tape_ty(vname, base, None, machines).or_else(|| {
                args.iter()
                    .find_map(|a| infer_var_expected_tape_ty(vname, a, None, machines))
            })
        }
        Expr::Assert { cond, rest, .. } => infer_var_expected_tape_ty(vname, cond, None, machines)
            .or_else(|| {
                rest.as_deref()
                    .and_then(|r| infer_var_expected_tape_ty(vname, r, expr_expected, machines))
            }),
        Expr::Field { base, .. } | Expr::Some(base, _) => {
            infer_var_expected_tape_ty(vname, base, None, machines)
        }
        Expr::Call { args, .. } | Expr::List(args, _) => args
            .iter()
            .find_map(|a| infer_var_expected_tape_ty(vname, a, None, machines)),
        _ => None,
    }
}

/// Remove all variable names bound by `pat` from `map`.
pub(super) fn remove_pat_bindings<V>(pat: &crate::lang::ast::Pat, map: &mut BTreeMap<String, V>) {
    use crate::lang::ast::{FieldPat, Pat};
    match pat {
        Pat::Var(v, _) => {
            map.remove(v);
        }
        Pat::At(v, inner, _) => {
            map.remove(v);
            remove_pat_bindings(inner, map);
        }
        Pat::Tuple(a, b, _) | Pat::Or(a, b, _) => {
            remove_pat_bindings(a, map);
            remove_pat_bindings(b, map);
        }
        Pat::Some(x, _) | Pat::Ok(x, _) | Pat::Err(x, _) => remove_pat_bindings(x, map),
        Pat::Ctor { args, .. } => {
            for a in args {
                remove_pat_bindings(a, map);
            }
        }
        Pat::ListCons { head, tail, .. } => {
            remove_pat_bindings(head, map);
            remove_pat_bindings(tail, map);
        }
        Pat::Struct { fields, .. } | Pat::CtorStruct { fields, .. } => {
            for f in fields {
                match f {
                    FieldPat::Named(_, p) => remove_pat_bindings(p, map),
                    FieldPat::Shorthand(n) => {
                        map.remove(n);
                    }
                    FieldPat::Rest => {}
                }
            }
        }
        _ => {}
    }
}
