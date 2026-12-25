#![forbid(unsafe_code)]
//! Sub-machine & `Pool<M>` expression rewriting outside rules.

use super::instances::{InstanceArgs, initialized, lower_pat};
use super::synth::quiesce_fn_name;
use crate::lang::ast::{Expr, Pat, VariantKind, expr_any};
use crate::lang::span::Span;
use crate::lang::stage::StageMachine as CoreMachine;
use crate::lang::typed_ir::{Ty, TypeTable, machine_repr_name, pool_repr_name};
use std::collections::BTreeMap;

struct Rewrite<'a> {
    machines: &'a BTreeMap<String, CoreMachine>,
    types: &'a TypeTable,
}

impl Rewrite<'_> {
    /// Name of the machine that `e` evaluates to a value of, if it does.
    fn machine(&self, e: &Expr) -> Option<String> {
        InstanceArgs::default().machine(e, self.types, self.machines)
    }

    /// Name of the representation of the pool that `e` evaluates to, if it does.
    fn pool(&self, e: &Expr) -> Option<String> {
        let Ty::Pool(member) = self.types.expr(e)? else {
            return None;
        };
        let m = InstanceArgs::default().machine_of(member, self.machines)?;
        Some(pool_repr_name(&m))
    }

    fn pat(&self, pat: &Pat) -> Pat {
        let mut out = pat.clone();
        lower_pat(
            &mut out,
            self.types,
            &InstanceArgs::default(),
            self.machines,
        );
        out
    }
}

/// `true` when `e` initializes, calls, matches or pools machine values.
pub(crate) fn operates_on_machines(
    e: &Expr,
    machines: &BTreeMap<String, CoreMachine>,
    types: &TypeTable,
) -> bool {
    let rewrite = Rewrite { machines, types };
    let matches_state = |p: &Pat| rewrite.pat(p) != *p;
    let is_machine = |e: &Expr| matches!(types.expr(e), Some(Ty::Machine(..)));
    expr_any(e, &|e| match e {
        Expr::MachineInit { .. } => is_machine(e),
        Expr::MethodCall { base, .. } => is_machine(base),
        Expr::QualCall { ns, .. } => ns == "Pool",
        Expr::Match { arms, .. } => arms.iter().any(|(p, _)| matches_state(p)),
        Expr::Let { pat, .. } | Expr::IsPat { pat, .. } => matches_state(pat),
        _ => false,
    })
}

/// Rewrite the operations on sub-machine and `Pool` values in an expression outside a rule into
/// operations on their representation: initializers, rule calls, state patterns and `Pool::*`.
/// The expression must belong to the source program checked to produce `types`.
#[must_use]
pub(crate) fn rewrite_submachine_inits(
    expr: &Expr,
    machines: &BTreeMap<String, CoreMachine>,
    types: &TypeTable,
) -> Expr {
    rewrite_expr(expr, &Rewrite { machines, types })
}

#[expect(
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "exhaustive AST expression rewriter for submachine initializers"
)]
fn rewrite_expr(expr: &Expr, machines: &Rewrite<'_>) -> Expr {
    match expr {
        Expr::Pipe { lhs, rhs, span } => Expr::Pipe {
            lhs: Box::new(rewrite_expr(lhs, machines)),
            rhs: Box::new(rewrite_expr(rhs, machines)),
            span: *span,
        },
        Expr::TupleList(es, span) => Expr::TupleList(
            es.iter().map(|e| rewrite_expr(e, machines)).collect(),
            *span,
        ),
        Expr::MachineInit {
            explicit_type_args,
            machine,
            fields,
            hook_binds,
            span,
        } => {
            if matches!(machines.types.expr(expr), Some(Ty::Machine(..))) {
                let instance = initialized(
                    expr,
                    machine,
                    machines.types,
                    &InstanceArgs::default(),
                    machines.machines,
                );
                return build_submachine_inst_lit(&instance, fields, *span, machines);
            }
            let new_fields = rewrite_machine_init_fields(fields, machines);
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
            let new_fields = rewrite_machine_init_fields(fields, machines);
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
                if let Some(pname) = machines.pool(expr) {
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
                        base: Box::new(rewrite_expr(&args[0], machines)),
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
                    base: Box::new(rewrite_expr(&args[0], machines)),
                    field: "items".to_owned(),
                    span: *span,
                }]),
                span: *span,
            },
            ("Map", "insert") if args.len() == 3 => Expr::QualCall {
                explicit_type_args: explicit_type_args.clone(),
                ns: "Map".to_owned(),
                op: "insert".to_owned(),
                args: Some(vec![
                    rewrite_expr(&args[0], machines),
                    rewrite_expr(&args[1], machines),
                    rewrite_expr(&args[2], machines),
                ]),
                span: *span,
            },
            ("Pool", "spawn") if args.len() == 2 => {
                if let Some(pname) = machines.pool(expr) {
                    return Expr::Call {
                        explicit_type_args: Vec::new(),
                        callee: format!("{pname}__spawn"),
                        args: vec![
                            rewrite_expr(&args[0], machines),
                            rewrite_expr(&args[1], machines),
                        ],
                        span: *span,
                    };
                }
                Expr::QualCall {
                    explicit_type_args: explicit_type_args.clone(),
                    ns: ns.clone(),
                    op: op.clone(),
                    args: Some(args.iter().map(|a| rewrite_expr(a, machines)).collect()),
                    span: *span,
                }
            }
            _ => Expr::QualCall {
                explicit_type_args: explicit_type_args.clone(),
                ns: ns.clone(),
                op: op.clone(),
                args: Some(args.iter().map(|a| rewrite_expr(a, machines)).collect()),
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
            let new_body = rewrite_expr(body, machines);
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
            let new_val = rewrite_expr(value, machines);
            Expr::Let {
                pat: machines.pat(pat),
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
            cond: Box::new(rewrite_expr(cond, machines)),
            then_br: Box::new(rewrite_expr(then_br, machines)),
            else_br: Box::new(rewrite_expr(else_br, machines)),
            span: *span,
        },
        Expr::Match {
            scrutinee,
            arms,
            span,
        } => Expr::Match {
            scrutinee: Box::new(rewrite_expr(scrutinee, machines)),
            arms: arms
                .iter()
                .map(|(p, b)| (machines.pat(p), rewrite_expr(b, machines)))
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
            trace: Box::new(rewrite_expr(trace, machines)),
            s1: s1.clone(),
            mid: mid.clone(),
            s2: s2.clone(),
            clauses: clauses.clone(),
            then_br: Box::new(rewrite_expr(then_br, machines)),
            else_br: Box::new(rewrite_expr(else_br, machines)),
            span: *span,
        },
        Expr::Tuple(a, b, flat, span) => Expr::Tuple(
            Box::new(rewrite_expr(a, machines)),
            Box::new(rewrite_expr(b, machines)),
            *flat,
            *span,
        ),
        Expr::Binary { op, lhs, rhs, span } => Expr::Binary {
            op: *op,
            lhs: Box::new(rewrite_expr(lhs, machines)),
            rhs: Box::new(rewrite_expr(rhs, machines)),
            span: *span,
        },
        Expr::Unary { op, expr: x, span } => Expr::Unary {
            op: *op,
            expr: Box::new(rewrite_expr(x, machines)),
            span: *span,
        },
        Expr::Some(x, sp) => Expr::Some(Box::new(rewrite_expr(x, machines)), *sp),
        Expr::Ok(x, sp) => Expr::Ok(Box::new(rewrite_expr(x, machines)), *sp),
        Expr::Err(x, sp) => Expr::Err(Box::new(rewrite_expr(x, machines)), *sp),
        Expr::Try(x, sp) => Expr::Try(Box::new(rewrite_expr(x, machines)), *sp),
        Expr::Discard(x, sp) => Expr::Discard(Box::new(rewrite_expr(x, machines)), *sp),
        Expr::Field { base, field, span } => Expr::Field {
            base: Box::new(rewrite_expr(base, machines)),
            field: field.clone(),
            span: *span,
        },
        Expr::IsPat { expr: x, pat, span } => Expr::IsPat {
            expr: Box::new(rewrite_expr(x, machines)),
            pat: machines.pat(pat),
            span: *span,
        },
        Expr::List(es, sp) => {
            Expr::List(es.iter().map(|e| rewrite_expr(e, machines)).collect(), *sp)
        }
        Expr::ListCons { head, tail, span } => Expr::ListCons {
            head: Box::new(rewrite_expr(head, machines)),
            tail: Box::new(rewrite_expr(tail, machines)),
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
            args: args.iter().map(|a| rewrite_expr(a, machines)).collect(),
            span: *span,
        },
        Expr::MethodCall {
            base,
            method,
            args,
            span,
        } => {
            let base_expr = rewrite_expr(base, machines);
            let args = args.iter().map(|a| rewrite_expr(a, machines));
            let Some(m) = machines
                .machine(base)
                .and_then(|m| machines.machines.get(&m))
            else {
                return Expr::MethodCall {
                    base: Box::new(base_expr),
                    method: method.clone(),
                    args: args.collect(),
                    span: *span,
                };
            };
            let is_rule = m.rules.iter().any(|r| r.name == *method);
            Expr::Call {
                explicit_type_args: Vec::new(),
                callee: if is_rule {
                    format!("{}__call_{method}", m.name)
                } else {
                    quiesce_fn_name(&m.name)
                },
                args: std::iter::once(base_expr).chain(args).collect(),
                span: *span,
            }
        }
        Expr::Assert { cond, rest, span } => Expr::Assert {
            cond: Box::new(rewrite_expr(cond, machines)),
            rest: rest.as_ref().map(|r| Box::new(rewrite_expr(r, machines))),
            span: *span,
        },
        Expr::ListFold {
            list,
            init,
            acc_var,
            acc_span,
            elem_var,
            elem_span,
            body,
            explicit_type_args,
            span,
        } => Expr::ListFold {
            explicit_type_args: explicit_type_args.clone(),
            list: Box::new(rewrite_expr(list, machines)),
            init: Box::new(rewrite_expr(init, machines)),
            acc_var: acc_var.clone(),
            acc_span: *acc_span,
            elem_var: elem_var.clone(),
            elem_span: *elem_span,
            body: Box::new(rewrite_expr(body, machines)),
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
            base: base.as_ref().map(|b| Box::new(rewrite_expr(b, machines))),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), rewrite_expr(v, machines)))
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
                .map(|(k, v)| (k.clone(), rewrite_expr(v, machines)))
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
            pred: Box::new(rewrite_expr(pred, machines)),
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
            pred: Box::new(rewrite_expr(pred, machines)),
            span: *span,
        },
        Expr::Lambda { params, body, span } => Expr::Lambda {
            params: params.clone(),
            body: Box::new(rewrite_expr(body, machines)),
            span: *span,
        },
        Expr::HandleEffect {
            expr: call,
            handlers,
            span,
        } => Expr::HandleEffect {
            expr: Box::new(rewrite_expr(call, machines)),
            handlers: handlers
                .iter()
                .map(|(effect, handler)| (effect.clone(), rewrite_expr(handler, machines)))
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
    fields: &[(String, Expr)],
    machines: &Rewrite<'_>,
) -> Vec<(String, Expr)> {
    fields
        .iter()
        .map(|(fname, fexpr)| (fname.clone(), rewrite_expr(fexpr, machines)))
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
    let rewritten = rewrite_machine_init_fields(fields, machines);
    out.extend(rewritten);
    Expr::StructLit {
        explicit_type_args: Vec::new(),
        name: machine_repr_name(machine),
        base: None,
        fields: out,
        span,
    }
}
