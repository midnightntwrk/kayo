#![forbid(unsafe_code)]
//! World-2 (`test`, `query`, `law`) sub-machine & `Pool<M>` expression rewriting.

use super::instances::initialized;
use crate::lang::ast::{Expr, TypeExpr, VariantKind};
use crate::lang::stage::StageMachine as CoreMachine;
use crate::lang::span::Span;
use crate::lang::typed_ir::TypeTable;
use std::collections::BTreeMap;

struct Rewrite<'a> {
    machines: &'a BTreeMap<String, CoreMachine>,
    types: &'a TypeTable,
}

/// Rewrite sub-machine `M::init({ ... })`, `Pool::empty()`, `Pool::len(...)`, and
/// `Pool::entries(...)` inside World-2 `test`, `query`, and `law` expressions.
/// The expression must belong to the source program checked to produce `types`.
#[must_use]
pub(crate) fn rewrite_submachine_inits(
    expr: &Expr,
    machines: &BTreeMap<String, CoreMachine>,
    types: &TypeTable,
) -> Expr {
    rewrite_expr(expr, None, &Rewrite { machines, types })
}

#[expect(
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "exhaustive AST expression rewriter for submachine initializers"
)]
fn rewrite_expr(expr: &Expr, expected_ty: Option<&TypeExpr>, machines: &Rewrite<'_>) -> Expr {
    match expr {
        Expr::Pipe { lhs, rhs, span } => Expr::Pipe {
            lhs: Box::new(rewrite_expr(lhs, None, machines)),
            rhs: Box::new(rewrite_expr(rhs, None, machines)),
            span: *span,
        },
        Expr::TupleList(es, span) => Expr::TupleList(
            es.iter().map(|e| rewrite_expr(e, None, machines)).collect(),
            *span,
        ),
        Expr::MachineInit {
            explicit_type_args,
            machine,
            fields,
            hook_binds,
            span,
        } => {
            let instance = initialized(expr, machine, machines.types, machines.machines);
            if let Some(TypeExpr::Named(inst_name, _)) = expected_ty
                && inst_name == &format!("{instance}__Inst")
            {
                return build_submachine_inst_lit(&instance, fields, *span, machines);
            }
            let new_fields = rewrite_machine_init_fields(machine, fields, machines);
            Expr::MachineInit {
                explicit_type_args: explicit_type_args.clone(),
                machine: machine.clone(),
                fields: new_fields,
                hook_binds: hook_binds.clone(),
                span: *span,
            }
        }
        Expr::MachineRun {
            explicit_type_args,
            machine,
            fields,
            handle_arms,
            hook_binds,
            span,
        } => {
            let new_fields = rewrite_machine_init_fields(machine, fields, machines);
            Expr::MachineRun {
                explicit_type_args: explicit_type_args.clone(),
                machine: machine.clone(),
                fields: new_fields,
                handle_arms: handle_arms.clone(),
                hook_binds: hook_binds.clone(),
                span: *span,
            }
        }
        Expr::QualCall {
            explicit_type_args,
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
                        explicit_type_args: Vec::new(),
                        callee: format!("{pname}__empty"),
                        args: Vec::new(),
                        span: *span,
                    };
                }
                expr.clone()
            }
            ("Pool", "len") if args.len() == 1 => Expr::QualCall {
                explicit_type_args: Vec::new(),
                ns: "List".to_owned(),
                op: "len".to_owned(),
                args: Some(vec![Expr::QualCall {
                    explicit_type_args: Vec::new(),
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
                explicit_type_args: Vec::new(),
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
                    explicit_type_args: explicit_type_args.clone(),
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
                        explicit_type_args: Vec::new(),
                        callee: format!("{pname}__spawn"),
                        args: vec![
                            rewrite_expr(&args[0], expected_ty, machines),
                            rewrite_expr(&args[1], Some(&inst_ty), machines),
                        ],
                        span: *span,
                    };
                }
                Expr::QualCall {
                    explicit_type_args: explicit_type_args.clone(),
                    ns: ns.clone(),
                    op: op.clone(),
                    args: Some(
                        args.iter()
                            .map(|a| rewrite_expr(a, None, machines))
                            .collect(),
                    ),
                    span: *span,
                }
            }
            _ => Expr::QualCall {
                explicit_type_args: explicit_type_args.clone(),
                ns: ns.clone(),
                op: op.clone(),
                args: Some(
                    args.iter()
                        .map(|a| rewrite_expr(a, None, machines))
                        .collect(),
                ),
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
            let inferred_ty = machines.types.expr(value).and_then(|t| {
                if matches!(value.as_ref(), Expr::None(_))
                    && matches!(pat, crate::lang::ast::Pat::Some(..))
                {
                    let mut t = t.clone();
                    t.children(&mut |inner| {
                        if matches!(inner, crate::lang::typed_ir::Ty::Var(_)) {
                            *inner = crate::lang::typed_ir::Ty::Unit;
                        }
                    });
                    Some(t.surface())
                } else {
                    t.lowered()
                }
            });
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
        Expr::Tuple(a, b, flat, span) => Expr::Tuple(
            Box::new(rewrite_expr(a, None, machines)),
            Box::new(rewrite_expr(b, None, machines)), *flat,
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
        Expr::Call {
            callee,
            explicit_type_args,
            args,
            span,
        } => Expr::Call {
            explicit_type_args: explicit_type_args.clone(),
            callee: callee.clone(),
            args: args
                .iter()
                .map(|a| rewrite_expr(a, None, machines))
                .collect(),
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
            args: args
                .iter()
                .map(|a| rewrite_expr(a, None, machines))
                .collect(),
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
            explicit_type_args,
            span,
        } => Expr::ListFold {
            explicit_type_args: explicit_type_args.clone(),
            list: Box::new(rewrite_expr(list, None, machines)),
            init: Box::new(rewrite_expr(init, None, machines)),
            acc_var: acc_var.clone(),
            elem_var: elem_var.clone(),
            body: Box::new(rewrite_expr(body, None, machines)),
            span: *span,
        },
        Expr::StructLit {
            explicit_type_args,
            name,
            base,
            fields,
            span,
        } => Expr::StructLit {
            explicit_type_args: explicit_type_args.clone(),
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
            explicit_type_args,
            fields,
            span,
        } => Expr::CtorStruct {
            enum_name: enum_name.clone(),
            variant: variant.clone(),
            explicit_type_args: explicit_type_args.clone(),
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
        Expr::Lambda { params, body, span } => Expr::Lambda {
            params: params.clone(),
            body: Box::new(rewrite_expr(body, None, machines)),
            span: *span,
        },
        Expr::HandleEffect {
            expr: call,
            handlers,
            span,
        } => Expr::HandleEffect {
            expr: Box::new(rewrite_expr(call, None, machines)),
            handlers: handlers
                .iter()
                .map(|(effect, handler)| (effect.clone(), rewrite_expr(handler, None, machines)))
                .collect(),
            span: *span,
        },
        Expr::Unconstrained(..)
        | Expr::Unit(_)
        | Expr::Int(..)
        | Expr::BigInt(..)
        | Expr::Float(..)
        | Expr::Bool(..)
        | Expr::Str(..)
        | Expr::Var(..)
        | Expr::None(_)
        | Expr::QualCall { args: None, .. } => expr.clone(),
    }
}

fn rewrite_machine_init_fields(
    machine: &str,
    fields: &[(String, Expr)],
    machines: &Rewrite<'_>,
) -> Vec<(String, Expr)> {
    let m = machines.machines.get(machine);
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
    machines: &Rewrite<'_>,
) -> Expr {
    let mut out = Vec::new();
    if let Some(m) = machines.machines.get(machine)
        && let Some(first_st) = m.states.first()
    {
        let st_enum = super::state_enum_name(machine, machines.machines);
        let st_expr = match &first_st.kind {
            VariantKind::Unit => Expr::QualCall {
                explicit_type_args: Vec::new(),
                ns: st_enum,
                op: first_st.name.clone(),
                args: None,
                span,
            },
            VariantKind::Tuple(_) | VariantKind::Struct(_) => Expr::QualCall {
                explicit_type_args: Vec::new(),
                ns: st_enum,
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
        explicit_type_args: Vec::new(),
        name: format!("{machine}__Inst"),
        base: None,
        fields: out,
        span,
    }
}
