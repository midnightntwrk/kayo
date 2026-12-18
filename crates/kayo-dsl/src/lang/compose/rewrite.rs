#![forbid(unsafe_code)]
//! Rewriting `compose` sub-machine initializers in `test` blocks and variable substitution helpers.

use super::SealedCompose;
use crate::lang::ast::{Expr, FieldPat, Pat, TypeExpr, VariantKind};
use crate::lang::core_ir::CoreMachine;
use crate::lang::span::Span;
use crate::lang::usefulness::PatternDecls;
use std::collections::BTreeMap;

/// Rewrite sub-machine `M::init({ ... })` and `Pool::empty()` inside `test` expressions when used
/// as tape initializers for a `compose` machine (e.g. `Battle::run({ joypad: Joypad::init({ ... }), projectiles: Pool::empty() })`).
#[must_use]
pub fn rewrite_test_compose_inits(
    expr: &Expr,
    machines: &BTreeMap<String, CoreMachine>,
    composes: &BTreeMap<String, SealedCompose>,
) -> Expr {
    rewrite_with_decls(expr, machines, composes, &PatternDecls::default(), &[])
}

pub(crate) fn rewrite_with_decls(
    expr: &Expr,
    machines: &BTreeMap<String, CoreMachine>,
    composes: &BTreeMap<String, SealedCompose>,
    decls: &PatternDecls<'_>,
    params: &[crate::lang::ast::Param],
) -> Expr {
    let locals = params
        .iter()
        .map(|p| (p.name.clone(), p.ty.clone()))
        .collect();
    rewrite_traces(
        expr,
        machines,
        composes,
        &TraceEnv {
            decls,
            locals,
            shapes: BTreeMap::new(),
        },
    )
}

#[derive(Clone, Default, PartialEq, Eq)]
enum TraceShape {
    Machine(String),
    Tuple(Vec<Self>),
    Record(BTreeMap<String, Self>),
    List(Box<Self>),
    Option(Box<Self>),
    Result(Box<Self>, Box<Self>),
    Enum(String, BTreeMap<String, Vec<Self>>),
    Absent,
    #[default]
    Unknown,
}

#[derive(Clone)]
struct TraceEnv<'a> {
    decls: &'a PatternDecls<'a>,
    locals: BTreeMap<String, TypeExpr>,
    shapes: BTreeMap<String, TraceShape>,
}

fn shape_from_type(ty: &TypeExpr, decls: &PatternDecls<'_>, path: &mut Vec<String>) -> TraceShape {
    let nested = |t: &TypeExpr, path: &mut Vec<String>| shape_from_type(t, decls, path);
    match ty {
        TypeExpr::Trace(t) => match t.as_ref() {
            TypeExpr::Named(n, _) => TraceShape::Machine(n.clone()),
            _ => TraceShape::Unknown,
        },
        TypeExpr::List(t) => TraceShape::List(Box::new(nested(t, path))),
        TypeExpr::Option(t) => TraceShape::Option(Box::new(nested(t, path))),
        TypeExpr::Result(a, b) => {
            TraceShape::Result(Box::new(nested(a, path)), Box::new(nested(b, path)))
        }
        TypeExpr::Tuple(a, b, _) => TraceShape::Tuple(vec![nested(a, path), nested(b, path)]),
        TypeExpr::Named(n, _) if n.is_empty() => TraceShape::Absent,
        TypeExpr::Named(n, _) if !path.contains(n) => {
            path.push(n.clone());
            let member = |t: &TypeExpr, path: &mut Vec<String>| {
                nested(&decls.member_type(Some(ty), t), path)
            };
            let record = |fs: &[crate::lang::ast::FieldDecl], path: &mut Vec<String>| {
                TraceShape::Record(
                    fs.iter()
                        .map(|f| (f.name.clone(), member(&f.ty, path)))
                        .collect(),
                )
            };
            let shape = if let Some(fs) = decls.records.get(n.as_str()) {
                record(fs, path)
            } else if let Some(vs) = decls.variants.get(n.as_str()) {
                TraceShape::Enum(
                    n.clone(),
                    vs.iter()
                        .map(|v| {
                            let payload = match &v.kind {
                                VariantKind::Tuple(ts) => {
                                    ts.iter().map(|t| member(t, path)).collect()
                                }
                                VariantKind::Struct(fs) => vec![record(fs, path)],
                                VariantKind::Unit => vec![],
                            };
                            (v.name.clone(), payload)
                        })
                        .collect(),
                )
            } else {
                TraceShape::Unknown
            };
            path.pop();
            shape
        }
        _ => TraceShape::Unknown,
    }
}

impl TraceShape {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Machine(a), Self::Machine(b)) if a == b => Self::Machine(a),
            (Self::Tuple(xs), Self::Tuple(ys)) if xs.len() == ys.len() => {
                Self::Tuple(xs.into_iter().zip(ys).map(|(a, b)| a.join(b)).collect())
            }
            (Self::Record(xs), Self::Record(mut ys)) => Self::Record(
                xs.into_iter()
                    .filter_map(|(n, v)| ys.remove(&n).map(|w| (n, v.join(w))))
                    .collect(),
            ),
            (Self::Absent, x) | (x, Self::Absent) => x,
            (Self::List(x), Self::List(y)) => Self::List(Box::new(x.join(*y))),
            (Self::Option(x), Self::Option(y)) => Self::Option(Box::new(x.join(*y))),
            (Self::Result(a, b), Self::Result(c, d)) => {
                Self::Result(Box::new(a.join(*c)), Box::new(b.join(*d)))
            }
            (Self::Enum(n, mut xs), Self::Enum(m, ys)) if n == m => {
                for (tag, payload) in ys {
                    let next = if let Some(prev) = xs.remove(&tag) {
                        prev.into_iter()
                            .zip(payload)
                            .map(|(a, b)| a.join(b))
                            .collect()
                    } else {
                        payload
                    };
                    xs.insert(tag, next);
                }
                Self::Enum(n, xs)
            }
            _ => Self::Unknown,
        }
    }

    fn field(&self, name: &str) -> &Self {
        match self {
            Self::List(t) if matches!(name, "first" | "last") => Some(t.as_ref()),
            Self::Record(fields) => fields.get(name),
            Self::Tuple(xs) => name.parse::<usize>().ok().and_then(|i| xs.get(i)),
            _ => None,
        }
        .unwrap_or(&Self::Unknown)
    }
}

fn fold_scope<'a>(expr: &Expr, traces: &TraceEnv<'a>) -> TraceEnv<'a> {
    let Expr::ListFold {
        list,
        init,
        acc_var,
        elem_var,
        body,
        ..
    } = expr
    else {
        unreachable!()
    };
    let mut inner = traces.clone();
    let elem = expr_trace_shape(list, traces).field("first").clone();
    inner.shapes.insert(elem_var.clone(), elem);
    inner.locals.insert(
        elem_var.clone(),
        traces.decls.element_type(list, &traces.locals),
    );
    if let Some(ty) = traces.decls.infer(expr, &traces.locals) {
        inner.locals.insert(acc_var.clone(), ty);
    }
    let mut acc = expr_trace_shape(init, traces);
    for _ in 0..2 {
        inner.shapes.insert(acc_var.clone(), acc.clone());
        acc = acc.join(expr_trace_shape(body, &inner));
    }
    inner.shapes.insert(acc_var.clone(), acc);
    inner
}

fn callback_scope<'a>(
    op: &str,
    args: &[Expr],
    index: usize,
    traces: &TraceEnv<'a>,
) -> TraceEnv<'a> {
    let Expr::Lambda { params, .. } = &args[index] else {
        unreachable!()
    };
    let mut inner = traces.clone();
    let types = traces.decls.callback_types(op, args, index, &traces.locals);
    let elem = match expr_trace_shape(&args[0], traces) {
        TraceShape::List(t) | TraceShape::Option(t) | TraceShape::Result(t, _) => *t,
        _ => TraceShape::Unknown,
    };
    for (i, p) in params.iter().enumerate() {
        inner.decls.bind(p, types.get(i), &mut inner.locals);
        remove_pat_bindings(p, &mut inner.shapes);
        if params.len() == 1 || op == "sort_by" {
            bind_traces(p, &elem, &mut inner.shapes);
        }
    }
    inner
}

#[expect(
    clippy::too_many_lines,
    reason = "structural trace provenance across surface expressions"
)]
fn expr_trace_shape(expr: &Expr, traces: &TraceEnv<'_>) -> TraceShape {
    let shape = |e| expr_trace_shape(e, traces);
    let inferred = || {
        traces
            .decls
            .infer(expr, &traces.locals)
            .map(|t| shape_from_type(&t, traces.decls, &mut vec![]))
            .unwrap_or_default()
    };
    match expr {
        Expr::MachineInit { machine, .. } | Expr::MachineRun { machine, .. } => {
            TraceShape::Machine(machine.clone())
        }
        Expr::MethodCall { base, .. } => shape(base),
        Expr::Var(name, _) => traces
            .shapes
            .get(name)
            .filter(|s| **s != TraceShape::Unknown)
            .cloned()
            .unwrap_or_else(inferred),
        Expr::Some(x, _) => TraceShape::Option(Box::new(shape(x))),
        Expr::None(_) => TraceShape::Option(Box::new(TraceShape::Absent)),
        Expr::Ok(x, _) => TraceShape::Result(Box::new(shape(x)), Box::new(TraceShape::Absent)),
        Expr::Err(x, _) => TraceShape::Result(Box::new(TraceShape::Absent), Box::new(shape(x))),
        Expr::List(xs, _) => TraceShape::List(Box::new(
            xs.iter()
                .map(shape)
                .reduce(TraceShape::join)
                .unwrap_or(TraceShape::Absent),
        )),
        Expr::ListCons { head, tail, .. } => {
            TraceShape::List(Box::new(shape(head))).join(shape(tail))
        }
        Expr::ListFold { acc_var, .. } => fold_scope(expr, traces)
            .shapes
            .remove(acc_var)
            .unwrap_or_default(),
        Expr::QualCall {
            ns,
            op,
            args: Some(args),
            ..
        } if !args.is_empty() && matches!(ns.as_str(), "List" | "Option" | "Result") => {
            let base = shape(&args[0]);
            let callback = || match args.get(1) {
                Some(Expr::Lambda { body, .. }) => {
                    expr_trace_shape(body, &callback_scope(op, args, 1, traces))
                }
                _ => TraceShape::Unknown,
            };
            match (ns.as_str(), op.as_str(), base) {
                ("List", "concat", xs) if args.len() == 2 => xs.join(shape(&args[1])),
                ("List", "push", xs) if args.len() == 2 => {
                    xs.join(TraceShape::List(Box::new(shape(&args[1]))))
                }
                ("List", "filter" | "reverse" | "sort_by", xs) => xs,
                ("List", "first" | "last" | "find" | "get", TraceShape::List(t)) => {
                    TraceShape::Option(t)
                }
                ("List", "map", _) => TraceShape::List(Box::new(callback())),
                ("List", "filter_map", _) => match callback() {
                    TraceShape::Option(t) => TraceShape::List(t),
                    _ => inferred(),
                },
                ("List", "flat_map", _) | ("Option", "and_then", _) => callback(),
                ("Option", "map", _) => TraceShape::Option(Box::new(callback())),
                ("Result", "map", TraceShape::Result(_, err)) => {
                    TraceShape::Result(Box::new(callback()), err)
                }
                ("Result", "and_then", TraceShape::Result(_, err)) => {
                    TraceShape::Result(Box::new(TraceShape::Absent), err).join(callback())
                }
                _ => inferred(),
            }
        }
        Expr::QualCall { ns, op, args, .. } if traces.decls.variants.contains_key(ns.as_str()) => {
            TraceShape::Enum(
                ns.clone(),
                BTreeMap::from([(op.clone(), args.iter().flatten().map(shape).collect())]),
            )
        }
        Expr::Try(x, _) => match shape(x) {
            TraceShape::Option(t) | TraceShape::Result(t, _) => *t,
            _ => inferred(),
        },
        Expr::Tuple(x, y, _) => TraceShape::Tuple(vec![shape(x), shape(y)]),
        Expr::StructLit { fields, .. } | Expr::CtorStruct { fields, .. } => {
            let mut record = match expr {
                Expr::StructLit {
                    base: Some(base), ..
                } => {
                    if let TraceShape::Record(r) = shape(base) {
                        r
                    } else {
                        BTreeMap::new()
                    }
                }
                _ => BTreeMap::new(),
            };
            record.extend(fields.iter().map(|(k, v)| (k.clone(), shape(v))));
            let record = TraceShape::Record(record);
            if let Expr::CtorStruct {
                enum_name, variant, ..
            } = expr
            {
                TraceShape::Enum(
                    enum_name.clone(),
                    BTreeMap::from([(variant.clone(), vec![record])]),
                )
            } else {
                record
            }
        }
        Expr::Field { base, field, .. } => match shape(base).field(field) {
            TraceShape::Unknown => inferred(),
            t => t.clone(),
        },
        Expr::Let {
            pat,
            value,
            ty,
            body,
            ..
        } => expr_trace_shape(body, &trace_scope(pat, value, ty.as_deref(), traces)),
        Expr::If {
            then_br, else_br, ..
        } => shape(then_br).join(shape(else_br)),
        Expr::Match {
            scrutinee, arms, ..
        } => arms
            .iter()
            .map(|(p, b)| expr_trace_shape(b, &trace_scope(p, scrutinee, None, traces)))
            .reduce(TraceShape::join)
            .unwrap_or_default(),
        Expr::Assert { rest: Some(e), .. } => shape(e),
        _ => inferred(),
    }
}

fn trace_scope<'a>(
    pat: &Pat,
    value: &Expr,
    annotation: Option<&TypeExpr>,
    traces: &TraceEnv<'a>,
) -> TraceEnv<'a> {
    let mut inner = traces.clone();
    remove_pat_bindings(pat, &mut inner.shapes);
    let ty = annotation
        .cloned()
        .or_else(|| traces.decls.infer(value, &traces.locals));
    traces.decls.bind(pat, ty.as_ref(), &mut inner.locals);
    let shape = expr_trace_shape(value, traces);
    bind_traces(pat, &shape, &mut inner.shapes);
    inner
}

fn bind_traces(pat: &Pat, shape: &TraceShape, inner: &mut BTreeMap<String, TraceShape>) {
    match pat {
        Pat::Var(n, _) => {
            inner.insert(n.clone(), shape.clone());
        }
        Pat::At(n, p, _) => {
            inner.insert(n.clone(), shape.clone());
            bind_traces(p, shape, inner);
        }
        Pat::Tuple(x, y, _) => {
            bind_traces(x, shape.field("0"), inner);
            bind_traces(y, shape.field("1"), inner);
        }
        Pat::Struct { fields, .. } | Pat::CtorStruct { fields, .. } => {
            let shape = match (pat, shape) {
                (
                    Pat::CtorStruct {
                        enum_name, variant, ..
                    },
                    TraceShape::Enum(n, vs),
                ) if enum_name == n => vs
                    .get(variant)
                    .and_then(|ts| ts.first())
                    .unwrap_or(&TraceShape::Unknown),
                _ => shape,
            };
            for f in fields {
                match f {
                    FieldPat::Named(n, p) => bind_traces(p, shape.field(n), inner),
                    FieldPat::Shorthand(n) => {
                        inner.insert(n.clone(), shape.field(n).clone());
                    }
                    FieldPat::Rest => {}
                }
            }
        }
        Pat::Or(a, b, _) => {
            let mut left = BTreeMap::new();
            let mut right = BTreeMap::new();
            bind_traces(a, shape, &mut left);
            bind_traces(b, shape, &mut right);
            for (n, v) in left {
                if let Some(w) = right.remove(&n) {
                    inner.insert(n, v.join(w));
                }
            }
        }
        Pat::Some(p, _) | Pat::Ok(p, _) | Pat::Err(p, _) | Pat::ListSingle(p, _) => {
            let t = match (pat, shape) {
                (Pat::Some(..), TraceShape::Option(t))
                | (Pat::Ok(..), TraceShape::Result(t, _))
                | (Pat::Err(..), TraceShape::Result(_, t))
                | (Pat::ListSingle(..), TraceShape::List(t)) => t.as_ref(),
                _ => &TraceShape::Unknown,
            };
            bind_traces(p, t, inner);
        }
        Pat::ListCons { head, tail, .. } => {
            bind_traces(head, shape.field("first"), inner);
            bind_traces(tail, shape, inner);
        }
        Pat::Ctor {
            enum_name,
            variant,
            args,
            ..
        } => {
            if let TraceShape::Enum(n, vs) = shape
                && n == enum_name
                && let Some(ts) = vs.get(variant)
            {
                for (p, t) in args.iter().zip(ts) {
                    bind_traces(p, t, inner);
                }
            }
        }
        Pat::Wild(_)
        | Pat::None(_)
        | Pat::Bool(..)
        | Pat::Int(..)
        | Pat::BigInt(..)
        | Pat::Str(..)
        | Pat::Bits(..)
        | Pat::ListEmpty(_) => {}
    }
}

fn dispatch_event(
    comp: &SealedCompose,
    step: &crate::lang::ast::ComposeStepDecl,
    helper: &str,
    silent: &str,
    base: Expr,
    args: Vec<Expr>,
    span: Span,
) -> Expr {
    let receiver = format!("{helper}_trace_{}", span.start);
    let arg = |i| format!("{receiver}_arg_{i}");
    let inputs = || (0..args.len()).map(|i| Expr::Var(arg(i), span));
    let field = |base, name: &str| Expr::Field {
        base: Box::new(base),
        field: name.to_owned(),
        span,
    };
    let tapes = field(field(Expr::Var(receiver.clone(), span), "last"), "tapes");
    let probe = Expr::Call {
        callee: helper.to_owned(),
        args: comp
            .raw_tapes
            .iter()
            .map(|t| field(tapes.clone(), &t.name))
            .chain(inputs())
            .collect(),
        span,
    };
    let invoke = |name: &str| Expr::MethodCall {
        base: Box::new(Expr::Var(receiver.clone(), span)),
        method: name.to_owned(),
        args: inputs().collect(),
        span,
    };
    let mut body = Expr::If {
        cond: Box::new(Expr::IsPat {
            expr: Box::new(probe),
            pat: Pat::Tuple(
                Box::new(Pat::Wild(span)),
                Box::new(Pat::Some(Box::new(Pat::Wild(span)), span)),
                span,
            ),
            span,
        }),
        then_br: Box::new(invoke(&step.name)),
        else_br: Box::new(invoke(silent)),
        span,
    };
    for (i, value) in args.into_iter().enumerate().rev() {
        body = Expr::Let {
            pat: Pat::Var(arg(i), span),
            ty: step.params.get(i).map(|p| Box::new(p.ty.clone())),
            value: Box::new(value),
            body: Box::new(body),
            span,
        };
    }
    Expr::Let {
        pat: Pat::Var(receiver, span),
        ty: None,
        value: Box::new(base),
        body: Box::new(body),
        span,
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "rewrites compose test initializers across Expr variants"
)]
fn rewrite_traces(
    expr: &Expr,
    machines: &BTreeMap<String, CoreMachine>,
    composes: &BTreeMap<String, SealedCompose>,
    traces: &TraceEnv<'_>,
) -> Expr {
    match expr {
        Expr::MachineInit {
            machine,
            fields,
            hook_binds,
            span,
        } => {
            let new_fields =
                rewrite_compose_init_fields(machine, fields, machines, composes, traces);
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
            let new_fields =
                rewrite_compose_init_fields(machine, fields, machines, composes, traces);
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
            let inner = trace_scope(pat, value, ty.as_deref(), traces);
            let new_body = rewrite_traces(body, machines, composes, &inner);
            let new_val = if let Pat::Var(vname, _) = pat {
                if let Some(exp_ty) = infer_var_expected_compose_ty(vname, body, composes) {
                    rewrite_submachine_value(value, Some(&exp_ty), machines, composes, traces)
                } else {
                    rewrite_traces(value, machines, composes, traces)
                }
            } else {
                rewrite_traces(value, machines, composes, traces)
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
        } => {
            let receiver = match expr_trace_shape(base, traces) {
                TraceShape::Machine(name) => composes.get(&name),
                _ => None,
            };
            let base = Box::new(rewrite_traces(base, machines, composes, traces));
            let args = args
                .iter()
                .map(|a| rewrite_traces(a, machines, composes, traces))
                .collect();
            if let Some(comp) = receiver
                && let Some((helper, silent)) = comp.event_dispatch.get(method)
                && let Some(step) = comp.steps.iter().find(|s| &s.name == method)
            {
                return dispatch_event(comp, step, helper, silent, *base, args, *span);
            }
            Expr::MethodCall {
                base,
                method: method.clone(),
                args,
                span: *span,
            }
        }
        Expr::StructLit { .. }
        | Expr::CtorStruct { .. }
        | Expr::Try(..)
        | Expr::IsPat { .. }
        | Expr::Unary { .. }
        | Expr::Discard(..) => {
            let mut result = expr.clone();
            let rewrite = |e: &mut Expr| *e = rewrite_traces(e, machines, composes, traces);
            if let Expr::StructLit {
                base: Some(base), ..
            } = &mut result
            {
                rewrite(base);
            }
            match &mut result {
                Expr::StructLit { fields, .. } | Expr::CtorStruct { fields, .. } => {
                    for (_, v) in fields {
                        rewrite(v);
                    }
                }
                Expr::Try(e, _)
                | Expr::IsPat { expr: e, .. }
                | Expr::Unary { expr: e, .. }
                | Expr::Discard(e, _) => rewrite(e),
                _ => unreachable!(),
            }
            result
        }
        Expr::Some(e, sp) => {
            Expr::Some(Box::new(rewrite_traces(e, machines, composes, traces)), *sp)
        }
        Expr::Ok(e, sp) => Expr::Ok(Box::new(rewrite_traces(e, machines, composes, traces)), *sp),
        Expr::Err(e, sp) => Expr::Err(Box::new(rewrite_traces(e, machines, composes, traces)), *sp),
        Expr::ListCons { head, tail, span } => Expr::ListCons {
            head: Box::new(rewrite_traces(head, machines, composes, traces)),
            tail: Box::new(rewrite_traces(tail, machines, composes, traces)),
            span: *span,
        },
        Expr::List(es, sp) => Expr::List(
            es.iter()
                .map(|e| rewrite_traces(e, machines, composes, traces))
                .collect(),
            *sp,
        ),
        Expr::Field { base, field, span } => Expr::Field {
            base: Box::new(rewrite_traces(base, machines, composes, traces)),
            field: field.clone(),
            span: *span,
        },
        Expr::Tuple(a, b, sp) => Expr::Tuple(
            Box::new(rewrite_traces(a, machines, composes, traces)),
            Box::new(rewrite_traces(b, machines, composes, traces)),
            *sp,
        ),
        Expr::Assert { cond, rest, span } => Expr::Assert {
            cond: Box::new(rewrite_traces(cond, machines, composes, traces)),
            rest: rest
                .as_ref()
                .map(|r| Box::new(rewrite_traces(r, machines, composes, traces))),
            span: *span,
        },
        Expr::Call { callee, args, span } => Expr::Call {
            callee: callee.clone(),
            args: args
                .iter()
                .map(|a| rewrite_traces(a, machines, composes, traces))
                .collect(),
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
            list: Box::new(rewrite_traces(list, machines, composes, traces)),
            init: Box::new(rewrite_traces(init, machines, composes, traces)),
            acc_var: acc_var.clone(),
            elem_var: elem_var.clone(),
            body: Box::new(rewrite_traces(
                body,
                machines,
                composes,
                &fold_scope(expr, traces),
            )),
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
                    .enumerate()
                    .map(|(i, a)| {
                        if let Expr::Lambda { params, body, span } = a {
                            let inner = callback_scope(op, args, i, traces);
                            Expr::Lambda {
                                params: params.clone(),
                                body: Box::new(rewrite_traces(body, machines, composes, &inner)),
                                span: *span,
                            }
                        } else {
                            rewrite_traces(a, machines, composes, traces)
                        }
                    })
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
            cond: Box::new(rewrite_traces(cond, machines, composes, traces)),
            then_br: Box::new(rewrite_traces(then_br, machines, composes, traces)),
            else_br: Box::new(rewrite_traces(else_br, machines, composes, traces)),
            span: *span,
        },
        Expr::Match {
            scrutinee,
            arms,
            span,
        } => Expr::Match {
            scrutinee: Box::new(rewrite_traces(scrutinee, machines, composes, traces)),
            arms: arms
                .iter()
                .map(|(p, b)| {
                    let inner = trace_scope(p, scrutinee, None, traces);
                    (p.clone(), rewrite_traces(b, machines, composes, &inner))
                })
                .collect(),
            span: *span,
        },
        Expr::Binary { op, lhs, rhs, span } => Expr::Binary {
            op: *op,
            lhs: Box::new(rewrite_traces(lhs, machines, composes, traces)),
            rhs: Box::new(rewrite_traces(rhs, machines, composes, traces)),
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

fn rewrite_compose_init_fields(
    machine: &str,
    fields: &[(String, Expr)],
    machines: &BTreeMap<String, CoreMachine>,
    composes: &BTreeMap<String, SealedCompose>,
    traces: &TraceEnv<'_>,
) -> Vec<(String, Expr)> {
    let Some(comp) = composes.get(machine) else {
        return fields
            .iter()
            .map(|(k, v)| (k.clone(), rewrite_traces(v, machines, composes, traces)))
            .collect();
    };
    fields
        .iter()
        .map(|(k, v)| {
            let expected_ty = comp.raw_tapes.iter().find(|t| t.name == *k).map(|t| &t.ty);
            (
                k.clone(),
                rewrite_submachine_value(v, expected_ty, machines, composes, traces),
            )
        })
        .collect()
}

fn rewrite_submachine_value(
    expr: &Expr,
    expected_ty: Option<&TypeExpr>,
    machines: &BTreeMap<String, CoreMachine>,
    composes: &BTreeMap<String, SealedCompose>,
    traces: &TraceEnv<'_>,
) -> Expr {
    let sp = expr.span();
    match expr {
        Expr::MachineInit {
            machine, fields, ..
        } => {
            if let Some(m) = machines.get(machine) {
                let mut f_inits =
                    rewrite_compose_init_fields(machine, fields, machines, composes, traces);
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
                    rewrite_submachine_value(&args[0], expected_ty, machines, composes, traces),
                    rewrite_submachine_value(&args[1], None, machines, composes, traces),
                    rewrite_submachine_value(&args[2], val_ty, machines, composes, traces),
                ]),
                span: sp,
            }
        }
        _ => rewrite_traces(expr, machines, composes, traces),
    }
}

pub(super) fn subst_cur_vars(expr: &Expr, cur: &BTreeMap<String, String>) -> Expr {
    let mut result = expr.clone();
    visit_locals(&mut result, cur, &mut |name, replacement| {
        name.clone_from(replacement);
    });
    result
}

#[expect(clippy::too_many_lines, reason = "walk expressions with lexical scope")]
pub(super) fn visit_locals<T: Clone>(
    expr: &mut Expr,
    locals: &BTreeMap<String, T>,
    visit: &mut impl FnMut(&mut String, &T),
) {
    match expr {
        Expr::Var(name, _) => {
            if let Some(binding) = locals.get(name) {
                visit(name, binding);
            }
        }
        Expr::Tuple(a, b, _)
        | Expr::Binary { lhs: a, rhs: b, .. }
        | Expr::ListCons {
            head: a, tail: b, ..
        } => {
            visit_locals(a, locals, visit);
            visit_locals(b, locals, visit);
        }
        Expr::Some(x, _)
        | Expr::Ok(x, _)
        | Expr::Err(x, _)
        | Expr::Try(x, _)
        | Expr::Unary { expr: x, .. }
        | Expr::IsPat { expr: x, .. }
        | Expr::Field { base: x, .. }
        | Expr::Discard(x, _) => visit_locals(x, locals, visit),
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => {
            visit_locals(cond, locals, visit);
            visit_locals(then_br, locals, visit);
            visit_locals(else_br, locals, visit);
        }
        Expr::Assert { cond, rest, .. } => {
            visit_locals(cond, locals, visit);
            if let Some(rest) = rest {
                visit_locals(rest, locals, visit);
            }
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            visit_locals(scrutinee, locals, visit);
            for (pat, body) in arms {
                let mut inner = locals.clone();
                remove_pat_bindings(pat, &mut inner);
                visit_locals(body, &inner, visit);
            }
        }
        Expr::Let {
            pat, value, body, ..
        } => {
            visit_locals(value, locals, visit);
            let mut inner = locals.clone();
            remove_pat_bindings(pat, &mut inner);
            visit_locals(body, &inner, visit);
        }
        Expr::Lambda { params, body, .. } => {
            let mut inner = locals.clone();
            for pat in params {
                remove_pat_bindings(pat, &mut inner);
            }
            visit_locals(body, &inner, visit);
        }
        Expr::ListFold {
            list,
            init,
            body,
            acc_var,
            elem_var,
            ..
        } => {
            visit_locals(list, locals, visit);
            visit_locals(init, locals, visit);
            let mut inner = locals.clone();
            inner.remove(acc_var);
            inner.remove(elem_var);
            visit_locals(body, &inner, visit);
        }
        Expr::MethodCall { base, args, .. } => {
            visit_locals(base, locals, visit);
            for arg in args {
                visit_locals(arg, locals, visit);
            }
        }
        Expr::Call { args, .. }
        | Expr::QualCall {
            args: Some(args), ..
        }
        | Expr::List(args, _) => {
            for arg in args {
                visit_locals(arg, locals, visit);
            }
        }
        Expr::StructLit { fields, .. } | Expr::CtorStruct { fields, .. } => {
            for (_, value) in fields {
                visit_locals(value, locals, visit);
            }
            if let Expr::StructLit {
                base: Some(base), ..
            } = expr
            {
                visit_locals(base, locals, visit);
            }
        }
        _ => {}
    }
}

pub(super) fn remove_pat_bindings<T>(pat: &Pat, map: &mut BTreeMap<String, T>) {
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
