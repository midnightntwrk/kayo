#![forbid(unsafe_code)]
//! Static `linear`/`affine` type checker for `fn`, `rule`, `test`, and `compose`.

use super::TapeKind;
use crate::lang::ast::{
    BitField, Expr, FieldDecl, FieldPat, Linearity, Param, Pat, StructDecl, TypeExpr, VariantKind,
};
use crate::lang::span::{LangError, Span};
use crate::lang::usefulness::{PatternDecls, unknown_type};
use std::collections::{BTreeMap, BTreeSet};

/// Compute the effective linearity of a [`TypeExpr`] from declared `linear struct` / `affine struct`
/// declarations.
#[must_use]
pub fn type_linearity(ty: &TypeExpr, struct_lin: &BTreeMap<String, Linearity>) -> Linearity {
    match ty {
        TypeExpr::Named(name, args) => {
            let own = struct_lin.get(name).copied().unwrap_or(Linearity::Copyable);
            args.iter().fold(own, |acc, a| {
                max_linearity(acc, type_linearity(a, struct_lin))
            })
        }
        TypeExpr::Option(t) | TypeExpr::List(t) | TypeExpr::Set(t) | TypeExpr::Pool(t) => {
            type_linearity(t, struct_lin)
        }
        TypeExpr::Map(a, b) | TypeExpr::Result(a, b) | TypeExpr::Tuple(a, b, ..) => {
            max_linearity(type_linearity(a, struct_lin), type_linearity(b, struct_lin))
        }
        _ => Linearity::Copyable,
    }
}

pub(super) const fn max_linearity(a: Linearity, b: Linearity) -> Linearity {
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
    data_linearities(structs, &PatternDecls::default())
}

pub(crate) fn data_linearities(
    structs: &[StructDecl],
    decls: &PatternDecls<'_>,
) -> BTreeMap<String, Linearity> {
    let mut map: BTreeMap<String, Linearity> = structs
        .iter()
        .map(|s| (s.name.clone(), s.linearity))
        .collect();
    loop {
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
        for (&name, variants) in &decls.variants {
            let mut lin = map.get(name).copied().unwrap_or(Linearity::Copyable);
            let mut add = |t: &TypeExpr| lin = max_linearity(lin, type_linearity(t, &map));
            for v in *variants {
                match &v.kind {
                    VariantKind::Unit => {}
                    VariantKind::Tuple(ts) => ts.iter().for_each(&mut add),
                    VariantKind::Struct(fs) => fs.iter().for_each(|f| add(&f.ty)),
                }
            }
            if map.get(name).copied() != Some(lin) {
                map.insert(name.to_owned(), lin);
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
    pub(super) readonly: BTreeSet<String>,
}

#[derive(Clone, Copy)]
pub(super) struct LinCtx<'a> {
    pub(super) struct_lin: &'a BTreeMap<String, Linearity>,
    pub(super) decls: &'a PatternDecls<'a>,
    pub(super) submachine_vars: &'a BTreeMap<String, TapeKind>,
}

type BinderVisitor<'a> = dyn FnMut(Option<&str>, bool, Option<&TypeExpr>, Span) + 'a;

pub(crate) fn collect_pat_binders(
    pat: &Pat,
    ty: Option<&TypeExpr>,
    decls: &PatternDecls<'_>,
    visit: &mut BinderVisitor<'_>,
) {
    match pat {
        Pat::Wild(sp) => visit(None, false, ty, *sp),
        Pat::Var(n, sp) => visit(Some(n), false, ty, *sp),
        Pat::At(n, p, sp) => {
            visit(Some(n), true, ty, *sp);
            collect_pat_binders(p, ty, decls, visit);
        }
        Pat::Or(a, b, _) => {
            collect_pat_binders(a, ty, decls, visit);
            collect_pat_binders(b, ty, decls, visit);
        }
        Pat::Some(p, _) | Pat::Ok(p, _) | Pat::Err(p, _) | Pat::ListSingle(p, _) => {
            let inner = match (pat, ty) {
                (Pat::Some(..), Some(TypeExpr::Option(t)))
                | (Pat::Ok(..), Some(TypeExpr::Result(t, _)))
                | (Pat::Err(..), Some(TypeExpr::Result(_, t)))
                | (Pat::ListSingle(..), Some(TypeExpr::List(t))) => Some(t.as_ref()),
                _ => None,
            };
            collect_pat_binders(p, inner, decls, visit);
        }
        Pat::Tuple(a, b, _) => {
            let (x, y) = if let Some(TypeExpr::Tuple(x, y, ..)) = ty {
                (Some(x.as_ref()), Some(y.as_ref()))
            } else {
                (None, None)
            };
            collect_pat_binders(a, x, decls, visit);
            collect_pat_binders(b, y, decls, visit);
        }
        Pat::ListCons { head, tail, .. } => {
            let elem = if let Some(TypeExpr::List(t)) = ty {
                Some(t.as_ref())
            } else {
                None
            };
            collect_pat_binders(head, elem, decls, visit);
            collect_pat_binders(tail, ty, decls, visit);
        }
        Pat::Ctor {
            enum_name,
            variant,
            args,
            ..
        } => {
            let ts = if let Some(VariantKind::Tuple(ts)) = decls.variant(enum_name, variant) {
                ts.as_slice()
            } else {
                &[]
            };
            for (i, p) in args.iter().enumerate() {
                let payload = ts.get(i).map(|t| decls.member_type(ty, t));
                collect_pat_binders(p, payload.as_ref(), decls, visit);
            }
        }
        Pat::CtorStruct {
            enum_name,
            variant,
            fields,
            span,
        } => {
            let ds = if let Some(VariantKind::Struct(ds)) = decls.variant(enum_name, variant) {
                ds.as_slice()
            } else {
                &[]
            };
            collect_fields(fields, ds, ty, *span, decls, visit);
        }
        Pat::Struct { name, fields, span } => {
            let n = name.as_deref().or(if let Some(TypeExpr::Named(n, _)) = ty {
                Some(n.as_str())
            } else {
                None
            });
            let ds = n
                .and_then(|n| decls.records.get(n))
                .copied()
                .unwrap_or_default();
            collect_fields(fields, ds, ty, *span, decls, visit);
        }
        Pat::Bits(bs, sp) => {
            for b in bs {
                if let BitField::Var { name, .. } = b {
                    visit(Some(name), false, Some(&TypeExpr::U8), *sp);
                }
            }
        }
        Pat::Int(..)
        | Pat::BigInt(..)
        | Pat::Bool(..)
        | Pat::Str(..)
        | Pat::None(_)
        | Pat::ListEmpty(_) => {}
    }
}

fn collect_fields(
    fields: &[FieldPat],
    ds: &[FieldDecl],
    owner: Option<&TypeExpr>,
    span: Span,
    decls: &PatternDecls<'_>,
    visit: &mut BinderVisitor<'_>,
) {
    let mut seen = BTreeSet::new();
    for field in fields {
        let (FieldPat::Named(n, _) | FieldPat::Shorthand(n)) = field else {
            continue;
        };
        seen.insert(n);
        let field_ty = ds
            .iter()
            .find(|d| d.name == *n)
            .map(|f| decls.member_type(owner, &f.ty));
        let t = field_ty.as_ref();
        if let FieldPat::Named(_, p) = field {
            collect_pat_binders(p, t, decls, visit);
        } else {
            visit(Some(n), false, t, span);
        }
    }
    for d in ds {
        if !seen.contains(&d.name) {
            visit(None, false, Some(&decls.member_type(owner, &d.ty)), span);
        }
    }
}

impl LinEnv {
    pub(super) fn check_loop(&self, after: &Self, span: Span) -> Result<(), LangError> {
        for (name, entry) in &self.vars {
            if after
                .vars
                .get(name)
                .is_none_or(|end| end.consumed != entry.consumed)
            {
                return Err(LangError::refusal(
                    if entry.lin == Linearity::Linear {
                        "linear-unconsumed"
                    } else {
                        "affine-unconsumed"
                    },
                    span,
                    format!(
                        "resource `{name}` must have the same availability before and after each iteration"
                    ),
                ));
            }
        }
        Ok(())
    }

    pub(super) fn restore_tape(&mut self, name: &str, span: Span) -> Result<(), LangError> {
        if self.readonly.contains(name) {
            return Err(LangError::refusal(
                "readonly-tape-mutation",
                span,
                format!("cannot mutate readonly tape `{name}`"),
            ));
        }
        if let Some(entry) = self.vars.get_mut(name) {
            if !entry.consumed {
                return Err(LangError::refusal(
                    if entry.lin == Linearity::Linear {
                        "linear-unconsumed"
                    } else {
                        "affine-unconsumed"
                    },
                    span,
                    format!("assignment would drop the live resource on tape `{name}`"),
                ));
            }
            entry.consumed = false;
            entry.span = span;
        }
        Ok(())
    }

    pub(super) fn check_binding(&self, pat: &Pat, span: Span) -> Result<(), LangError> {
        if self.vars.is_empty() {
            return Ok(());
        }
        let mut retained = self.vars.keys().map(|k| (k.clone(), ())).collect();
        super::rewrite::remove_pat_bindings(pat, &mut retained);
        if let Some(name) = self.vars.keys().find(|k| !retained.contains_key(*k)) {
            return Err(LangError::refusal(
                "linear-shadowing",
                span,
                format!("cannot shadow resource `{name}`"),
            ));
        }
        Ok(())
    }

    pub(super) fn bind_pat_typed(
        &mut self,
        pat: &Pat,
        ty: Option<&TypeExpr>,
        fallback: Linearity,
        struct_lin: &BTreeMap<String, Linearity>,
        decls: &PatternDecls<'_>,
    ) -> Result<(), LangError> {
        let mut error = None;
        let declared = ty.map_or(Linearity::Copyable, |t| type_linearity(t, struct_lin));
        let floor = if declared == fallback {
            Linearity::Copyable
        } else {
            fallback
        };
        collect_pat_binders(pat, ty, decls, &mut |name, alias, ty, span| {
            let lin = ty.filter(|t| **t != unknown_type()).map_or_else(
                || fallback,
                |t| max_linearity(floor, type_linearity(t, struct_lin)),
            );
            let lin = name
                .and_then(|n| self.vars.get(n))
                .map_or(lin, |prev| max_linearity(prev.lin, lin));
            if alias && lin != Linearity::Copyable {
                error = Some(LangError::refusal(
                    "linear-at-alias",
                    span,
                    format!("cannot alias a {lin:?} value as `{}`", name.unwrap_or("_")),
                ));
                return;
            }
            if let (Some(n), Some(t)) = (name, ty) {
                self.var_types.insert(n.to_owned(), t.clone());
            }
            if lin != Linearity::Copyable {
                let key = name.map_or_else(
                    || format!("__omitted_{}_{}", span.start, self.vars.len()),
                    str::to_owned,
                );
                self.vars.insert(
                    key,
                    LinEntry {
                        lin,
                        consumed: false,
                        span,
                    },
                );
            }
        });
        error.map_or(Ok(()), Err)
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
pub(crate) fn check_fn_linearity(
    params: &[Param],
    body: &Expr,
    struct_lin: &BTreeMap<String, Linearity>,
    decls: &PatternDecls<'_>,
) -> Result<(), LangError> {
    check_body_linearity(params, std::iter::empty(), body, struct_lin, decls)
}

pub(crate) fn check_body_linearity<'a>(
    params: &[Param],
    guards: impl Iterator<Item = &'a Expr>,
    body: &Expr,
    struct_lin: &BTreeMap<String, Linearity>,
    decls: &PatternDecls<'_>,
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
        decls,
        submachine_vars: &empty_sub,
    };
    for guard in guards {
        check_expr_lin(guard, &mut env, lctx)?;
    }
    check_expr_lin(body, &mut env, lctx)?;
    env.ensure_all_consumed_since(&BTreeSet::new(), body.span())
}

pub(crate) fn check_machine_linearity(
    machine: &crate::lang::core_ir::CoreMachine,
    struct_lin: &BTreeMap<String, Linearity>,
    decls: &PatternDecls<'_>,
) -> Result<(), LangError> {
    use crate::lang::ast::WhereClause;
    if struct_lin.values().all(|&l| l == Linearity::Copyable) {
        return Ok(());
    }
    let ctx = LinCtx {
        struct_lin,
        decls,
        submachine_vars: &BTreeMap::new(),
    };
    for rule in &machine.rules {
        let mut env = LinEnv::default();
        for (name, ty) in rule.input.iter().chain(&rule.extra_inputs) {
            env.bind_pat_typed(
                &Pat::Var(name.clone(), rule.span),
                Some(ty),
                Linearity::Copyable,
                struct_lin,
                decls,
            )?;
        }
        let inputs: BTreeSet<_> = env.vars.keys().cloned().collect();
        if let Some(st) = &rule.state_trans {
            let p = super::synth::state_pat_to_pat(&machine.name, &st.from, st.span);
            env.check_binding(&p, st.span)?;
            env.bind_pat_typed(&p, None, Linearity::Copyable, struct_lin, decls)?;
        }
        for tape in &machine.tapes {
            let diff = rule.diffs.iter().find(|d| d.tape == tape.name);
            let name = Pat::Var(tape.name.clone(), rule.span);
            let pat = diff.map_or(&name, |d| {
                if matches!(d.pat, Pat::Wild(_)) {
                    &name
                } else {
                    &d.pat
                }
            });
            env.check_binding(pat, rule.span)?;
            env.bind_pat_typed(pat, Some(&tape.ty), Linearity::Copyable, struct_lin, decls)?;
            if diff.is_none_or(|d| d.after.is_none()) {
                collect_pat_binders(pat, Some(&tape.ty), decls, &mut |id, _, _, _| {
                    if let Some(entry) = id.and_then(|n| env.vars.get_mut(n)) {
                        entry.consumed = true;
                    }
                });
            }
        }
        for clause in &rule.where_clauses {
            match clause {
                WhereClause::Let(p, v, span) => {
                    let (lin, ty) = check_expr_lin(v, &mut env, ctx)?;
                    env.check_binding(p, *span)?;
                    env.bind_pat_typed(p, ty.as_ref(), lin, struct_lin, decls)?;
                }
                WhereClause::Emit(e, _) | WhereClause::Requires(e, _) => {
                    check_expr_lin(e, &mut env, ctx)?;
                }
            }
        }
        if let Some(st) = &rule.state_trans {
            check_expr_lin(
                &super::synth::state_expr_to_expr(&machine.name, &st.to, st.span),
                &mut env,
                ctx,
            )?;
        }
        for expr in rule
            .diffs
            .iter()
            .filter_map(|d| d.after.as_ref())
            .chain(&rule.ret_expr)
        {
            check_expr_lin(expr, &mut env, ctx)?;
        }
        env.ensure_all_consumed_since(&inputs, rule.span)?;
    }
    Ok(())
}

pub(super) fn expr_has_discard(e: &Expr) -> bool {
    match e {
        Expr::Discard(_, _) => true,
        Expr::Let { value, body, .. } => expr_has_discard(value) || expr_has_discard(body),
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => expr_has_discard(cond) || expr_has_discard(then_br) || expr_has_discard(else_br),
        Expr::Match {
            scrutinee, arms, ..
        } => expr_has_discard(scrutinee) || arms.iter().any(|(_, b)| expr_has_discard(b)),
        Expr::Tuple(a, b, _) | Expr::Binary { lhs: a, rhs: b, .. } => {
            expr_has_discard(a) || expr_has_discard(b)
        }
        Expr::Call { args, .. }
        | Expr::List(args, _)
        | Expr::QualCall {
            args: Some(args), ..
        } => args.iter().any(expr_has_discard),
        Expr::MethodCall { base, args, .. } => {
            expr_has_discard(base) || args.iter().any(expr_has_discard)
        }
        Expr::Assert { cond, rest, .. } => {
            expr_has_discard(cond) || rest.as_deref().is_some_and(expr_has_discard)
        }
        _ => false,
    }
}

fn inferred(
    expr: &Expr,
    env: &LinEnv,
    ctx: LinCtx<'_>,
    input: Linearity,
) -> (Linearity, Option<TypeExpr>) {
    let ty = ctx.decls.infer(expr, &env.var_types);
    let declared = ty
        .as_ref()
        .filter(|t| **t != unknown_type())
        .map_or(Linearity::Copyable, |t| type_linearity(t, ctx.struct_lin));
    (max_linearity(input, declared), ty)
}

fn check_callback(
    params: &[Pat],
    types: &[TypeExpr],
    fallback: &[Linearity],
    body: &Expr,
    env: &LinEnv,
    ctx: LinCtx<'_>,
) -> Result<Linearity, LangError> {
    let mut inner = env.clone();
    for entry in inner.vars.values_mut() {
        entry.consumed = true;
    }
    for (i, p) in params.iter().enumerate() {
        inner.check_binding(p, body.span())?;
        let ty = types.get(i);
        let moved = if ty
            .is_none_or(|t| matches!(t,TypeExpr::Named(n,_) if n.is_empty() || n=="#conflict"))
        {
            fallback.get(i).copied().unwrap_or(Linearity::Copyable)
        } else {
            Linearity::Copyable
        };
        inner.bind_pat_typed(p, ty, moved, ctx.struct_lin, ctx.decls)?;
    }
    let (kind, _) = check_expr_lin(body, &mut inner, ctx)?;
    inner.ensure_all_consumed_since(&env.vars.keys().cloned().collect(), body.span())?;
    Ok(kind)
}

fn check_args(
    op: &str,
    args: &[Expr],
    env: &mut LinEnv,
    ctx: LinCtx<'_>,
) -> Result<Linearity, LangError> {
    let mut input = Linearity::Copyable;
    for (i, arg) in args.iter().enumerate() {
        let kind = if let Expr::Lambda { params, body, .. } = arg {
            let types = ctx.decls.callback_types(op, args, i, &env.var_types);
            check_callback(params, &types, &vec![input; params.len()], body, env, ctx)?
        } else {
            check_expr_lin(arg, env, ctx)?.0
        };
        input = max_linearity(input, kind);
    }
    Ok(input)
}

#[expect(
    clippy::too_many_lines,
    reason = "linearity checker over full Expr AST"
)]
pub(super) fn check_expr_lin(
    expr: &Expr,
    env: &mut LinEnv,
    lctx: LinCtx<'_>,
) -> Result<(Linearity, Option<TypeExpr>), LangError> {
    let struct_lin = lctx.struct_lin;
    let decls = lctx.decls;
    let submachine_vars = lctx.submachine_vars;
    match expr {
        Expr::Var(name, sp) => {
            let lin = env.consume_var(name, *sp)?;
            Ok(inferred(expr, env, lctx, lin))
        }
        Expr::Field { base, field, span } => {
            // Reading a copyable field on a linear/affine struct borrows it without consuming the struct,
            // while rejecting reads after consumption (`linear-already-consumed`) AND rejecting borrowing
            // a linear/affine field (`linear-field-borrow`; must destructure the enclosing struct instead).
            let mut root = base.as_ref();
            while let Expr::Field { base, .. } = root {
                root = base;
            }
            if let Expr::Var(name, sp) = root
                && let Some(entry) = env.vars.get(name)
                && entry.consumed
            {
                return Err(LangError::refusal(
                    "linear-already-consumed",
                    *sp,
                    format!("resource `{name}` was already consumed"),
                ));
            }
            if !matches!(root, Expr::Var(..)) {
                check_expr_lin(root, env, lctx)?;
            }
            let ty = decls.infer(expr, &env.var_types);
            if ty
                .as_ref()
                .is_some_and(|t| type_linearity(t, struct_lin) != Linearity::Copyable)
            {
                return Err(LangError::refusal(
                    "linear-field-borrow",
                    *span,
                    format!(
                        "cannot borrow linear/affine field `{field}`; destructure the enclosing value instead"
                    ),
                ));
            }
            Ok(inferred(expr, env, lctx, Linearity::Copyable))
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
        Expr::Let { .. } | Expr::If { .. } | Expr::Match { .. } => {
            check_scoped_expr(expr, env, lctx)
        }
        Expr::Tuple(a, b, _)
        | Expr::ListCons {
            head: a, tail: b, ..
        }
        | Expr::Binary { lhs: a, rhs: b, .. } => {
            let (x, _) = check_expr_lin(a, env, lctx)?;
            let (y, _) = check_expr_lin(b, env, lctx)?;
            Ok(inferred(expr, env, lctx, max_linearity(x, y)))
        }
        Expr::Some(x, _)
        | Expr::Ok(x, _)
        | Expr::Err(x, _)
        | Expr::Unary { expr: x, .. }
        | Expr::Try(x, _)
        | Expr::IsPat { expr: x, .. } => {
            let (input, _) = check_expr_lin(x, env, lctx)?;
            Ok(inferred(expr, env, lctx, input))
        }
        Expr::MachineInit {
            fields, hook_binds, ..
        }
        | Expr::MachineRun {
            fields, hook_binds, ..
        } => {
            for hook in hook_binds {
                check_args("", &hook.args, env, lctx)?;
                check_expr_lin(&hook.result, env, lctx)?;
            }
            if let Expr::MachineRun { handle_arms, .. } = expr {
                for arm in handle_arms {
                    check_callback(&[], &[], &[], &arm.arg, env, lctx)?;
                }
            }
            for (_, v) in fields {
                check_expr_lin(v, env, lctx)?;
            }
            Ok(inferred(expr, env, lctx, Linearity::Copyable))
        }
        Expr::StructLit { fields, .. } | Expr::CtorStruct { fields, .. } => {
            let mut input = Linearity::Copyable;
            if let Expr::StructLit { base: Some(b), .. } = expr {
                input = check_expr_lin(b, env, lctx)?.0;
            }
            for (_, v) in fields {
                input = max_linearity(input, check_expr_lin(v, env, lctx)?.0);
            }
            Ok(inferred(expr, env, lctx, input))
        }
        Expr::QualCall {
            op,
            args: Some(args),
            ..
        } => {
            let input = check_args(op, args, env, lctx)?;
            Ok(inferred(expr, env, lctx, input))
        }
        Expr::List(args, _) | Expr::Call { args, .. } => {
            let input = check_args("", args, env, lctx)?;
            Ok(inferred(expr, env, lctx, input))
        }
        Expr::MethodCall { base, args, .. } | Expr::MethodHandle { base, args, .. } => {
            let mut input = Linearity::Copyable;
            if !matches!(base.as_ref(), Expr::Var(v, _) if submachine_vars.contains_key(v)) {
                input = check_expr_lin(base, env, lctx)?.0;
            }
            let args_lin = check_args("", args, env, lctx)?;
            Ok(inferred(expr, env, lctx, max_linearity(input, args_lin)))
        }
        Expr::ListFold { .. }
        | Expr::Lambda { .. }
        | Expr::Forall { .. }
        | Expr::Exists { .. }
        | Expr::TemporalMatch { .. } => check_scoped_expr(expr, env, lctx),
        Expr::Assert { cond, rest, .. } => {
            check_expr_lin(cond, env, lctx)?;
            if let Some(r) = rest {
                check_expr_lin(r, env, lctx)
            } else {
                Ok((Linearity::Copyable, Some(TypeExpr::Unit)))
            }
        }
        Expr::Unit(_)
        | Expr::Int(..)
        | Expr::BigInt(..)
        | Expr::Bool(..)
        | Expr::Str(..)
        | Expr::None(_)
        | Expr::QualCall { args: None, .. } => Ok(inferred(expr, env, lctx, Linearity::Copyable)),
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "scoped resource flow for branches and bindings"
)]
fn check_scoped_expr(
    expr: &Expr,
    env: &mut LinEnv,
    lctx: LinCtx<'_>,
) -> Result<(Linearity, Option<TypeExpr>), LangError> {
    let struct_lin = lctx.struct_lin;
    let decls = lctx.decls;
    match expr {
        Expr::ListFold {
            list,
            init,
            acc_var,
            elem_var,
            body,
            span,
        } => {
            let a = check_expr_lin(list, env, lctx)?.0;
            let b = check_expr_lin(init, env, lctx)?.0;
            let types = [
                decls
                    .infer(expr, &env.var_types)
                    .unwrap_or_else(unknown_type),
                decls.element_type(list, &env.var_types),
            ];
            let params = [
                Pat::Var(acc_var.clone(), *span),
                Pat::Var(elem_var.clone(), *span),
            ];
            let out = check_callback(&params, &types, &[b, a], body, env, lctx)?;
            Ok(inferred(expr, env, lctx, max_linearity(out, b)))
        }
        Expr::Lambda { params, body, .. } => {
            let out = check_callback(params, &[], &[], body, env, lctx)?;
            Ok((out, None))
        }
        Expr::Forall {
            var,
            list_id,
            pred,
            span,
        }
        | Expr::Exists {
            var,
            list_id,
            pred,
            span,
        } => {
            let list = Expr::Var(list_id.clone(), *span);
            let ty = decls.element_type(&list, &env.var_types);
            check_callback(&[Pat::Var(var.clone(), *span)], &[ty], &[], pred, env, lctx)?;
            Ok((Linearity::Copyable, Some(TypeExpr::Bool)))
        }
        Expr::TemporalMatch {
            trace,
            clauses,
            then_br,
            else_br,
            span,
            ..
        } => {
            use crate::lang::ast::QueryClause;
            check_expr_lin(trace, env, lctx)?;
            let mut branch = env.clone();
            for clause in clauses {
                match clause {
                    QueryClause::Let(p, v, sp) => {
                        let (lin, ty) = check_expr_lin(v, &mut branch, lctx)?;
                        branch.check_binding(p, *sp)?;
                        branch.bind_pat_typed(p, ty.as_ref(), lin, struct_lin, decls)?;
                    }
                    QueryClause::Requires(e, _) => {
                        check_expr_lin(e, &mut branch, lctx)?;
                    }
                    QueryClause::RequiresForall {
                        var,
                        list_id,
                        pred,
                        span,
                    } => {
                        check_expr_lin(
                            &Expr::Forall {
                                var: var.clone(),
                                list_id: list_id.clone(),
                                pred: Box::new(pred.clone()),
                                span: *span,
                            },
                            &mut branch,
                            lctx,
                        )?;
                    }
                }
            }
            let a = check_expr_lin(then_br, &mut branch, lctx)?.0;
            branch.ensure_all_consumed_since(&env.vars.keys().cloned().collect(), *span)?;
            let mut other = env.clone();
            let b = check_expr_lin(else_br, &mut other, lctx)?.0;
            reconcile_branch_envs(env, &[branch, other], *span)?;
            Ok(inferred(expr, env, lctx, max_linearity(a, b)))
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
            env.check_binding(pat, *span)?;
            let saved = env.var_types.clone();
            env.bind_pat_typed(pat, eff_ty, vlin, struct_lin, decls)?;
            let res = check_expr_lin(body, env, lctx)?;
            env.ensure_all_consumed_since(&outer_keys, *span)?;
            env.var_types = saved;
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
            let (a, _) = check_expr_lin(then_br, &mut env_then, lctx)?;
            let (b, _) = check_expr_lin(else_br, &mut env_else, lctx)?;
            reconcile_branch_envs(env, &[env_then, env_else], *span)?;
            Ok(inferred(expr, env, lctx, max_linearity(a, b)))
        }
        Expr::Match {
            scrutinee,
            arms,
            span,
        } => {
            let (slin, sty) = check_expr_lin(scrutinee, env, lctx)?;
            let outer_keys: BTreeSet<String> = env.vars.keys().cloned().collect();
            let mut arm_envs = Vec::with_capacity(arms.len());
            let mut ret = Linearity::Copyable;
            for (pat, body) in arms {
                let mut aenv = env.clone();
                aenv.check_binding(pat, *span)?;
                aenv.bind_pat_typed(pat, sty.as_ref(), slin, struct_lin, decls)?;
                let r = check_expr_lin(body, &mut aenv, lctx)?;
                aenv.ensure_all_consumed_since(&outer_keys, *span)?;
                aenv.vars.retain(|k, _| outer_keys.contains(k));
                ret = max_linearity(ret, r.0);
                arm_envs.push(aenv);
            }
            reconcile_branch_envs(env, &arm_envs, *span)?;
            Ok(inferred(expr, env, lctx, ret))
        }
        _ => unreachable!(),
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
        entry.consumed = all_consumed;
    }
    Ok(())
}
