#![forbid(unsafe_code)]
//! Futhark-style stdlib SOAC desugaring (`List::map`, `List::filter`, `List::filter_map`,
//! `Map::retain`, `Map::reduce_by_key`) and `discard(x)` erasure into Stage-0 Core-IR.

use crate::lang::ast::{Expr, Pat};
use crate::lang::span::Span;

/// Desugar Futhark-style stdlib SOACs (`List::map`, `List::filter`, `List::filter_map`,
/// `Map::retain`, `Map::reduce_by_key`) into `Expr::ListFold` + `Map::entries`, and erase
/// `Expr::Discard(e)` into `let _ = e; ()`.
#[expect(clippy::too_many_lines, reason = "recursive Expr desugaring over all AST variants")]
pub fn desugar_expr(expr: &Expr, counter: &mut usize) -> Expr {
    match expr {
        Expr::Discard(inner, sp) => {
            let d = desugar_expr(inner, counter);
            Expr::Let {
                pat: Pat::Wild(*sp),
                ty: None,
                value: Box::new(d),
                body: Box::new(Expr::Unit(*sp)),
                span: *sp,
            }
        }
        Expr::QualCall {
            ns,
            op,
            args: Some(args),
            span,
        } => {
            if let Some(desugared) = try_desugar_soac(ns, op, args, *span, counter) {
                return desugared;
            }
            Expr::QualCall {
                ns: ns.clone(),
                op: op.clone(),
                args: Some(args.iter().map(|a| desugar_expr(a, counter)).collect()),
                span: *span,
            }
        }
        Expr::Tuple(a, b, sp) => Expr::Tuple(
            Box::new(desugar_expr(a, counter)),
            Box::new(desugar_expr(b, counter)),
            *sp,
        ),
        Expr::Forall {
            var,
            list_id,
            pred,
            span,
        } => Expr::Forall {
            var: var.clone(),
            list_id: list_id.clone(),
            pred: Box::new(desugar_expr(pred, counter)),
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
            pred: Box::new(desugar_expr(pred, counter)),
            span: *span,
        },
        Expr::Some(x, sp) => Expr::Some(Box::new(desugar_expr(x, counter)), *sp),
        Expr::Ok(x, sp) => Expr::Ok(Box::new(desugar_expr(x, counter)), *sp),
        Expr::Err(x, sp) => Expr::Err(Box::new(desugar_expr(x, counter)), *sp),
        Expr::MachineInit {
            machine,
            fields,
            hook_binds,
            span,
        } => Expr::MachineInit {
            machine: machine.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), desugar_expr(v, counter)))
                .collect(),
            hook_binds: hook_binds.clone(),
            span: *span,
        },
        Expr::MachineRun {
            machine,
            fields,
            handle_arms,
            hook_binds,
            span,
        } => Expr::MachineRun {
            machine: machine.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), desugar_expr(v, counter)))
                .collect(),
            handle_arms: handle_arms.clone(),
            hook_binds: hook_binds.clone(),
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
            list: Box::new(desugar_expr(list, counter)),
            init: Box::new(desugar_expr(init, counter)),
            acc_var: acc_var.clone(),
            elem_var: elem_var.clone(),
            body: Box::new(desugar_expr(body, counter)),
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
                .map(|(k, v)| (k.clone(), desugar_expr(v, counter)))
                .collect(),
            span: *span,
        },
        Expr::StructLit {
            name,
            base,
            fields,
            span,
        } => Expr::StructLit {
            name: name.clone(),
            base: base.as_ref().map(|b| Box::new(desugar_expr(b, counter))),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), desugar_expr(v, counter)))
                .collect(),
            span: *span,
        },
        Expr::List(es, sp) => Expr::List(es.iter().map(|e| desugar_expr(e, counter)).collect(), *sp),
        Expr::ListCons { head, tail, span } => Expr::ListCons {
            head: Box::new(desugar_expr(head, counter)),
            tail: Box::new(desugar_expr(tail, counter)),
            span: *span,
        },
        Expr::Call { callee, args, span } => Expr::Call {
            callee: callee.clone(),
            args: args.iter().map(|a| desugar_expr(a, counter)).collect(),
            span: *span,
        },
        Expr::MethodCall {
            base,
            method,
            args,
            span,
        } => Expr::MethodCall {
            base: Box::new(desugar_expr(base, counter)),
            method: method.clone(),
            args: args.iter().map(|a| desugar_expr(a, counter)).collect(),
            span: *span,
        },
        Expr::HandleEffect {
            expr,
            handlers,
            span,
        } => Expr::HandleEffect {
            expr: Box::new(desugar_expr(expr, counter)),
            handlers: handlers
                .iter()
                .map(|(eff, h)| (eff.clone(), desugar_expr(h, counter)))
                .collect(),
            span: *span,
        },
        Expr::Field { base, field, span } => Expr::Field {
            base: Box::new(desugar_expr(base, counter)),
            field: field.clone(),
            span: *span,
        },
        Expr::Try(x, sp) => Expr::Try(Box::new(desugar_expr(x, counter)), *sp),
        Expr::Assert { cond, rest, span } => Expr::Assert {
            cond: Box::new(desugar_expr(cond, counter)),
            rest: rest.as_ref().map(|r| Box::new(desugar_expr(r, counter))),
            span: *span,
        },
        Expr::Let {
            pat,
            ty,
            value,
            body,
            span,
        } => Expr::Let {
            pat: pat.clone(),
            ty: ty.clone(),
            value: Box::new(desugar_expr(value, counter)),
            body: Box::new(desugar_expr(body, counter)),
            span: *span,
        },
        Expr::If {
            cond,
            then_br,
            else_br,
            span,
        } => Expr::If {
            cond: Box::new(desugar_expr(cond, counter)),
            then_br: Box::new(desugar_expr(then_br, counter)),
            else_br: Box::new(desugar_expr(else_br, counter)),
            span: *span,
        },
        Expr::Match {
            scrutinee,
            arms,
            span,
        } => Expr::Match {
            scrutinee: Box::new(desugar_expr(scrutinee, counter)),
            arms: arms
                .iter()
                .map(|(p, b)| (p.clone(), desugar_expr(b, counter)))
                .collect(),
            span: *span,
        },
        Expr::Unary { op, expr: x, span } => Expr::Unary {
            op: *op,
            expr: Box::new(desugar_expr(x, counter)),
            span: *span,
        },
        Expr::Binary { op, lhs, rhs, span } => Expr::Binary {
            op: *op,
            lhs: Box::new(desugar_expr(lhs, counter)),
            rhs: Box::new(desugar_expr(rhs, counter)),
            span: *span,
        },
        Expr::IsPat { expr: x, pat, span } => Expr::IsPat {
            expr: Box::new(desugar_expr(x, counter)),
            pat: pat.clone(),
            span: *span,
        },
        other => other.clone(),
    }
}

pub(super) fn next_id(counter: &mut usize, prefix: &str) -> String {
    let n = *counter;
    *counter += 1;
    format!("__{prefix}_{n}")
}

pub(super) fn bind_lambda_params(params: &[Pat], elem_var: &str, body: Expr, sp: Span) -> Expr {
    if params.len() == 1 {
        let p = &params[0];
        if matches!(p, Pat::Var(v, _) if v == elem_var) {
            return body;
        }
        return Expr::Let {
            pat: p.clone(),
            ty: None,
            value: Box::new(Expr::Var(elem_var.to_owned(), sp)),
            body: Box::new(body),
            span: sp,
        };
    }
    if params.len() == 2 {
        return Expr::Let {
            pat: Pat::Tuple(Box::new(params[0].clone()), Box::new(params[1].clone()), sp),
            ty: None,
            value: Box::new(Expr::Var(elem_var.to_owned(), sp)),
            body: Box::new(body),
            span: sp,
        };
    }
    body
}

#[expect(clippy::too_many_lines, clippy::large_stack_frames, reason = "SOAC desugaring table into ListFold")]
pub(super) fn try_desugar_soac(
    ns: &str,
    op: &str,
    args: &[Expr],
    sp: Span,
    counter: &mut usize,
) -> Option<Expr> {
    match (ns, op, args) {
        // Keep the optional accessors consistent with List::get on empty lists.
        ("List", "first" | "head" | "last", [xs]) => {
            let mut list = desugar_expr(xs, counter);
            if op == "last" {
                list = Expr::QualCall {
                    ns: ns.to_owned(),
                    op: "reverse".to_owned(),
                    args: Some(vec![list]),
                    span: sp,
                };
            }
            Some(Expr::QualCall {
                ns: ns.to_owned(),
                op: "get".to_owned(),
                args: Some(vec![list, Expr::Int(0, sp)]),
                span: sp,
            })
        }
        ("List", "map", [xs, Expr::Lambda { params, body, .. }]) => {
            let acc = next_id(counter, "map_acc");
            let el = next_id(counter, "map_el");
            let b = desugar_expr(body, counter);
            let push = Expr::QualCall {
                ns: "List".to_owned(),
                op: "push".to_owned(),
                args: Some(vec![Expr::Var(acc.clone(), sp), b]),
                span: sp,
            };
            let step = bind_lambda_params(params, &el, push, sp);
            Some(Expr::ListFold {
                list: Box::new(desugar_expr(xs, counter)),
                init: Box::new(Expr::List(Vec::new(), sp)),
                acc_var: acc,
                elem_var: el,
                body: Box::new(step),
                span: sp,
            })
        }
        ("List", "filter", [xs, Expr::Lambda { params, body, .. }]) => {
            let acc = next_id(counter, "flt_acc");
            let el = next_id(counter, "flt_el");
            let pred = desugar_expr(body, counter);
            let branch = Expr::If {
                cond: Box::new(pred),
                then_br: Box::new(Expr::QualCall {
                    ns: "List".to_owned(),
                    op: "push".to_owned(),
                    args: Some(vec![
                        Expr::Var(acc.clone(), sp),
                        Expr::Var(el.clone(), sp),
                    ]),
                    span: sp,
                }),
                else_br: Box::new(Expr::Var(acc.clone(), sp)),
                span: sp,
            };
            let step = bind_lambda_params(params, &el, branch, sp);
            Some(Expr::ListFold {
                list: Box::new(desugar_expr(xs, counter)),
                init: Box::new(Expr::List(Vec::new(), sp)),
                acc_var: acc,
                elem_var: el,
                body: Box::new(step),
                span: sp,
            })
        }
        ("List", "filter_map", [xs, Expr::Lambda { params, body, .. }]) => {
            let acc = next_id(counter, "fm_acc");
            let el = next_id(counter, "fm_el");
            let v = next_id(counter, "fm_val");
            let b = desugar_expr(body, counter);
            let m = Expr::Match {
                scrutinee: Box::new(b),
                arms: vec![
                    (
                        Pat::Some(Box::new(Pat::Var(v.clone(), sp)), sp),
                        Expr::QualCall {
                            ns: "List".to_owned(),
                            op: "push".to_owned(),
                            args: Some(vec![Expr::Var(acc.clone(), sp), Expr::Var(v, sp)]),
                            span: sp,
                        },
                    ),
                    (Pat::None(sp), Expr::Var(acc.clone(), sp)),
                ],
                span: sp,
            };
            let step = bind_lambda_params(params, &el, m, sp);
            Some(Expr::ListFold {
                list: Box::new(desugar_expr(xs, counter)),
                init: Box::new(Expr::List(Vec::new(), sp)),
                acc_var: acc,
                elem_var: el,
                body: Box::new(step),
                span: sp,
            })
        }
        ("Map", "retain", [m_expr, Expr::Lambda { params, body, .. }]) if params.len() == 2 => {
            let acc = next_id(counter, "ret_acc");
            let kv = next_id(counter, "ret_kv");
            let k_var = next_id(counter, "ret_k");
            let v_var = next_id(counter, "ret_v");
            let pred = desugar_expr(body, counter);
            let insert_call = Expr::QualCall {
                ns: "Map".to_owned(),
                op: "insert".to_owned(),
                args: Some(vec![
                    Expr::Var(acc.clone(), sp),
                    Expr::Var(k_var.clone(), sp),
                    Expr::Var(v_var.clone(), sp),
                ]),
                span: sp,
            };
            let branch = Expr::If {
                cond: Box::new(pred),
                then_br: Box::new(insert_call),
                else_br: Box::new(Expr::Var(acc.clone(), sp)),
                span: sp,
            };
            let bind_user = Expr::Let {
                pat: params[0].clone(),
                ty: None,
                value: Box::new(Expr::Var(k_var.clone(), sp)),
                body: Box::new(Expr::Let {
                    pat: params[1].clone(),
                    ty: None,
                    value: Box::new(Expr::Var(v_var.clone(), sp)),
                    body: Box::new(branch),
                    span: sp,
                }),
                span: sp,
            };
            let unpack = Expr::Let {
                pat: Pat::Tuple(
                    Box::new(Pat::Var(k_var, sp)),
                    Box::new(Pat::Var(v_var, sp)),
                    sp,
                ),
                ty: None,
                value: Box::new(Expr::Var(kv.clone(), sp)),
                body: Box::new(bind_user),
                span: sp,
            };
            let entries = Expr::QualCall {
                ns: "Map".to_owned(),
                op: "entries".to_owned(),
                args: Some(vec![desugar_expr(m_expr, counter)]),
                span: sp,
            };
            let empty_map = Expr::QualCall {
                ns: "Map".to_owned(),
                op: "empty".to_owned(),
                args: Some(Vec::new()),
                span: sp,
            };
            Some(Expr::ListFold {
                list: Box::new(entries),
                init: Box::new(empty_map),
                acc_var: acc,
                elem_var: kv,
                body: Box::new(unpack),
                span: sp,
            })
        }
        (
            "Map",
            "reduce_by_key",
            [
                xs,
                init_e,
                Expr::Lambda {
                    params: op_p,
                    body: op_b,
                    ..
                },
            ],
        ) if op_p.len() == 2 => {
            let acc_map = next_id(counter, "rbk_map");
            let el = next_id(counter, "rbk_el");
            let key_var = next_id(counter, "rbk_k");
            let val_var = next_id(counter, "rbk_v");
            let init_d = desugar_expr(init_e, counter);
            let op_d = desugar_expr(op_b, counter);
            let get_cur = Expr::QualCall {
                ns: "Map".to_owned(),
                op: "get_or".to_owned(),
                args: Some(vec![
                    Expr::Var(acc_map.clone(), sp),
                    Expr::Var(key_var.clone(), sp),
                    init_d,
                ]),
                span: sp,
            };
            let updated = Expr::QualCall {
                ns: "Map".to_owned(),
                op: "insert".to_owned(),
                args: Some(vec![
                    Expr::Var(acc_map.clone(), sp),
                    Expr::Var(key_var.clone(), sp),
                    op_d,
                ]),
                span: sp,
            };
            let bind_op = Expr::Let {
                pat: op_p[0].clone(),
                ty: None,
                value: Box::new(get_cur),
                body: Box::new(Expr::Let {
                    pat: op_p[1].clone(),
                    ty: None,
                    value: Box::new(Expr::Var(val_var.clone(), sp)),
                    body: Box::new(updated),
                    span: sp,
                }),
                span: sp,
            };
            let unpack = Expr::Let {
                pat: Pat::Tuple(
                    Box::new(Pat::Var(key_var, sp)),
                    Box::new(Pat::Var(val_var, sp)),
                    sp,
                ),
                ty: None,
                value: Box::new(Expr::Var(el.clone(), sp)),
                body: Box::new(bind_op),
                span: sp,
            };
            let empty_map = Expr::QualCall {
                ns: "Map".to_owned(),
                op: "empty".to_owned(),
                args: Some(Vec::new()),
                span: sp,
            };
            Some(Expr::ListFold {
                list: Box::new(desugar_expr(xs, counter)),
                init: Box::new(empty_map),
                acc_var: acc_map,
                elem_var: el,
                body: Box::new(unpack),
                span: sp,
            })
        }
        (
            "Map",
            "reduce_by_key",
            [
                xs,
                Expr::Lambda {
                    params: kp,
                    body: kb,
                    ..
                },
                init_e,
                Expr::Lambda {
                    params: op_p,
                    body: op_b,
                    ..
                },
            ],
        ) if op_p.len() == 2 => {
            let acc_map = next_id(counter, "rbk_map");
            let el = next_id(counter, "rbk_el");
            let key_var = next_id(counter, "rbk_k");
            let kb_d = desugar_expr(kb, counter);
            let init_d = desugar_expr(init_e, counter);
            let op_d = desugar_expr(op_b, counter);
            let get_cur = Expr::QualCall {
                ns: "Map".to_owned(),
                op: "get_or".to_owned(),
                args: Some(vec![
                    Expr::Var(acc_map.clone(), sp),
                    Expr::Var(key_var.clone(), sp),
                    init_d,
                ]),
                span: sp,
            };
            let updated = Expr::QualCall {
                ns: "Map".to_owned(),
                op: "insert".to_owned(),
                args: Some(vec![
                    Expr::Var(acc_map.clone(), sp),
                    Expr::Var(key_var.clone(), sp),
                    op_d,
                ]),
                span: sp,
            };
            let bind_op = Expr::Let {
                pat: op_p[0].clone(),
                ty: None,
                value: Box::new(get_cur),
                body: Box::new(Expr::Let {
                    pat: op_p[1].clone(),
                    ty: None,
                    value: Box::new(Expr::Var(el.clone(), sp)),
                    body: Box::new(updated),
                    span: sp,
                }),
                span: sp,
            };
            let bind_key = Expr::Let {
                pat: Pat::Var(key_var, sp),
                ty: None,
                value: Box::new(bind_lambda_params(kp, &el, kb_d, sp)),
                body: Box::new(bind_op),
                span: sp,
            };
            let empty_map = Expr::QualCall {
                ns: "Map".to_owned(),
                op: "empty".to_owned(),
                args: Some(Vec::new()),
                span: sp,
            };
            Some(Expr::ListFold {
                list: Box::new(desugar_expr(xs, counter)),
                init: Box::new(empty_map),
                acc_var: acc_map,
                elem_var: el,
                body: Box::new(bind_key),
                span: sp,
            })
        }
        ("Pool", "entries", [pool_e]) => {
            let p = desugar_expr(pool_e, counter);
            Some(Expr::QualCall {
                ns: "Map".to_owned(),
                op: "entries".to_owned(),
                args: Some(vec![Expr::Field {
                    base: Box::new(p),
                    field: "items".to_owned(),
                    span: sp,
                }]),
                span: sp,
            })
        }
        ("Pool", "len", [pool_e]) => {
            let p = desugar_expr(pool_e, counter);
            Some(Expr::QualCall {
                ns: "List".to_owned(),
                op: "len".to_owned(),
                args: Some(vec![Expr::QualCall {
                    ns: "Map".to_owned(),
                    op: "entries".to_owned(),
                    args: Some(vec![Expr::Field {
                        base: Box::new(p),
                        field: "items".to_owned(),
                        span: sp,
                    }]),
                    span: sp,
                }]),
                span: sp,
            })
        }
        _ => None,
    }
}
