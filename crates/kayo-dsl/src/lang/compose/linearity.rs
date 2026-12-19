#![forbid(unsafe_code)]
//! Static `linear`/`affine` type checker for `fn`, `rule`, `test`, and `compose`.

use crate::lang::ast::{
    BitField, Expr, FieldDecl, FieldPat, Linearity, Param, Pat, StructDecl, TypeExpr, VariantKind,
};
use crate::lang::resolve::{Declarations, unknown_type};
use crate::lang::span::{LangError, Span};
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
    data_linearities(structs, &Declarations::default())
}

pub(crate) fn data_linearities(
    structs: &[StructDecl],
    decls: &Declarations<'_>,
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
        for (&(mname, _), tape_ty) in &decls.tapes {
            let prev = map.get(mname).copied().unwrap_or(Linearity::Copyable);
            let lin = max_linearity(prev, type_linearity(tape_ty, &map));
            if lin != prev {
                map.insert(mname.to_owned(), lin);
                changed = true;
            }
            for derived in [format!("{mname}__Inst"), format!("Pool__{mname}")] {
                let dprev = map.get(&derived).copied().unwrap_or(Linearity::Copyable);
                let dlin = max_linearity(dprev, lin);
                if dlin != dprev {
                    map.insert(derived, dlin);
                    changed = true;
                }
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
    pub(super) decls: &'a Declarations<'a>,
    pub(super) visiting_generics: &'a BTreeSet<String>,
}

type BinderVisitor<'a> = dyn FnMut(Option<&str>, bool, Option<&TypeExpr>, Span) + 'a;

#[expect(clippy::too_many_lines, reason = "exhaustive surface pattern binder traversal")]
pub(crate) fn collect_pat_binders(
    pat: &Pat,
    ty: Option<&TypeExpr>,
    decls: &Declarations<'_>,
    visit: &mut BinderVisitor<'_>,
) {
    let checked = decls.types.pat(pat).map(crate::lang::typed_ir::Ty::surface);
    let ty = checked.as_ref().or(ty);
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
            let inner = match ty {
                Some(TypeExpr::Option(t) | TypeExpr::List(t)) => Some(t.as_ref()),
                Some(TypeExpr::Result(a, b)) => Some(if matches!(pat, Pat::Ok(..)) {
                    a.as_ref()
                } else {
                    b.as_ref()
                }),
                _ => None,
            };
            collect_pat_binders(p, inner, decls, visit);
        }
        Pat::Neg(p, _) => collect_pat_binders(p, ty, decls, visit),
        Pat::TupleList(es, _) => {
            for p in es {
                collect_pat_binders(p, None, decls, visit);
            }
        }
        Pat::Tuple(a, b, _, _) => {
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
        | Pat::Float(..)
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
    decls: &Declarations<'_>,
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
    pub(super) fn check_binding(&self, pat: &Pat, span: Span) -> Result<(), LangError> {
        if self.vars.is_empty() {
            return Ok(());
        }
        let mut names = Vec::new();
        crate::lang::usefulness::collect_binders(pat, &mut names, &mut false, &|_| Ok(()))?;
        if let Some(name) = names.iter().find(|k| self.vars.contains_key(*k)) {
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
        decls: &Declarations<'_>,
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
    decls: &Declarations<'_>,
) -> Result<(), LangError> {
    check_body_linearity(params, std::iter::empty(), body, struct_lin, decls)
}

pub(crate) fn check_body_linearity<'a>(
    params: &[Param],
    guards: impl Iterator<Item = &'a Expr>,
    body: &Expr,
    struct_lin: &BTreeMap<String, Linearity>,
    decls: &Declarations<'_>,
) -> Result<(), LangError> {
    let visiting = BTreeSet::new();
    check_body_linearity_with_visiting(params, guards, body, struct_lin, decls, &visiting)
}

fn check_body_linearity_with_visiting<'a>(
    params: &[Param],
    guards: impl Iterator<Item = &'a Expr>,
    body: &Expr,
    struct_lin: &BTreeMap<String, Linearity>,
    decls: &Declarations<'_>,
    visiting_generics: &BTreeSet<String>,
) -> Result<(), LangError> {
    if struct_lin.values().all(|&l| l == Linearity::Copyable) {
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
    let lctx = LinCtx {
        struct_lin,
        decls,
        visiting_generics,
    };
    for guard in guards {
        check_expr_lin(guard, &mut env, lctx)?;
    }
    check_expr_lin(body, &mut env, lctx)?;
    env.ensure_all_consumed_since(&BTreeSet::new(), body.span())
}

pub(crate) fn check_machine_linearity(
    machine: &crate::lang::stage::StageMachine,
    source: &crate::lang::ast::MachineDecl,
    struct_lin: &BTreeMap<String, Linearity>,
    decls: &Declarations<'_>,
) -> Result<(), LangError> {
    use crate::lang::ast::WhereClause;
    if struct_lin.values().all(|&l| l == Linearity::Copyable) {
        return Ok(());
    }
    let visiting = BTreeSet::new();
    let ctx = LinCtx {
        struct_lin,
        decls,
        visiting_generics: &visiting,
    };
    for item in &source.items {
        let crate::lang::ast::MachineItem::Rule(rule) = item else {
            continue;
        };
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
        let _inputs: BTreeSet<_> = env.vars.keys().cloned().collect();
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
            check_state(&st.to, &mut env, ctx, st.span)?;
        }
        for expr in rule
            .diffs
            .iter()
            .filter_map(|d| d.after.as_ref())
            .chain(&rule.ret_expr)
        {
            check_expr_lin(expr, &mut env, ctx)?;
        }
        env.ensure_all_consumed_since(&BTreeSet::new(), rule.span)?;
    }
    Ok(())
}

// Keep the identity of state payloads and predicates when reading their types.
fn check_state(
    state: &crate::lang::ast::StateExpr,
    env: &mut LinEnv,
    ctx: LinCtx<'_>,
    sp: Span,
) -> Result<(), LangError> {
    use crate::lang::ast::StateExpr;
    match state {
        StateExpr::Unit(_) => {}
        StateExpr::Tuple(_, xs) => check_args(xs, env, ctx)?,
        StateExpr::Struct(_, fs) => {
            for (_, x) in fs {
                check_expr_lin(x, env, ctx)?;
            }
        }
        StateExpr::Match { scrutinee, arms } => {
            let (lin, ty) = check_expr_lin(scrutinee, env, ctx)?;
            let outer = env.vars.keys().cloned().collect();
            let mut branches = Vec::with_capacity(arms.len());
            for (pat, st) in arms {
                let mut branch = env.clone();
                branch.check_binding(pat, sp)?;
                branch.bind_pat_typed(pat, ty.as_ref(), lin, ctx.struct_lin, ctx.decls)?;
                check_state(st, &mut branch, ctx, sp)?;
                branch.ensure_all_consumed_since(&outer, sp)?;
                branch.vars.retain(|k, _| outer.contains(k));
                branches.push(branch);
            }
            reconcile_branch_envs(env, &branches, sp)?;
        }
        StateExpr::If {
            cond,
            then_st,
            else_st,
        } => {
            check_expr_lin(cond, env, ctx)?;
            let mut left = env.clone();
            let mut right = env.clone();
            check_state(then_st, &mut left, ctx, sp)?;
            check_state(else_st, &mut right, ctx, sp)?;
            reconcile_branch_envs(env, &[left, right], sp)?;
        }
    }
    Ok(())
}

fn check_predicate(
    var: &str,
    list_id: &str,
    pred: &Expr,
    span: Span,
    env: &LinEnv,
    ctx: LinCtx<'_>,
) -> Result<(), LangError> {
    let ty = if let Some(TypeExpr::List(t)) = env.var_types.get(list_id) {
        *t.clone()
    } else {
        unknown_type()
    };
    check_callback(&[Pat::Var(var.to_owned(), span)], &[ty], pred, env, ctx)
}

fn check_callback(
    params: &[Pat],
    types: &[TypeExpr],
    body: &Expr,
    env: &LinEnv,
    ctx: LinCtx<'_>,
) -> Result<(), LangError> {
    let mut inner = env.clone();
    for entry in inner.vars.values_mut() {
        entry.consumed = true;
    }
    for (i, p) in params.iter().enumerate() {
        inner.check_binding(p, body.span())?;
        inner.bind_pat_typed(
            p,
            types.get(i),
            Linearity::Copyable,
            ctx.struct_lin,
            ctx.decls,
        )?;
    }
    check_expr_lin(body, &mut inner, ctx)?;
    inner.ensure_all_consumed_since(&env.vars.keys().cloned().collect(), body.span())
}

fn check_args(args: &[Expr], env: &mut LinEnv, ctx: LinCtx<'_>) -> Result<(), LangError> {
    for arg in args {
        check_expr_lin(arg, env, ctx)?;
    }
    Ok(())
}

#[expect(
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "linearity checker over full Expr AST"
)]
pub(super) fn check_expr_lin(
    expr: &Expr,
    env: &mut LinEnv,
    lctx: LinCtx<'_>,
) -> Result<(Linearity, Option<TypeExpr>), LangError> {
    let struct_lin = lctx.struct_lin;
    let decls = lctx.decls;
    match expr {
        Expr::Pipe { lhs, rhs, .. } => {
            check_expr_lin(lhs, env, lctx)?;
            check_expr_lin(rhs, env, lctx)?;
        }
        Expr::TupleList(es, _) => {
            for e in es {
                check_expr_lin(e, env, lctx)?;
            }
        }
        Expr::Var(name, sp) => {
            env.consume_var(name, *sp)?;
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
            let ty = decls.types.surface(expr);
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
        }
        Expr::Tuple(a, b, _, _)
        | Expr::ListCons {
            head: a, tail: b, ..
        }
        | Expr::Binary { lhs: a, rhs: b, .. } => {
            check_expr_lin(a, env, lctx)?;
            check_expr_lin(b, env, lctx)?;
        }
        Expr::Some(x, _)
        | Expr::Ok(x, _)
        | Expr::Err(x, _)
        | Expr::Unary { expr: x, .. }
        | Expr::Try(x, _)
        | Expr::IsPat { expr: x, .. } => {
            check_expr_lin(x, env, lctx)?;
        }
        Expr::MachineInit {
            fields, hook_binds, ..
        }
        | Expr::MachineRun {
            fields, hook_binds, ..
        } => {
            for hook in hook_binds {
                check_args(&hook.args, env, lctx)?;
                check_expr_lin(&hook.result, env, lctx)?;
            }
            if let Expr::MachineRun { handle_arms, .. } = expr {
                for arm in handle_arms {
                    check_callback(&[], &[], &arm.arg, env, lctx)?;
                }
            }
            for (_, v) in fields {
                check_expr_lin(v, env, lctx)?;
            }
        }
        Expr::StructLit { fields, .. } | Expr::CtorStruct { fields, .. } => {
            if let Expr::StructLit { base: Some(b), .. } = expr {
                check_expr_lin(b, env, lctx)?;
            }
            for (_, v) in fields {
                check_expr_lin(v, env, lctx)?;
            }
        }
        Expr::QualCall {
            ns,
            op,
            args: Some(args),
            span,
        } => {
            if matches!(
                decls.types.expr(expr),
                Some(crate::lang::typed_ir::Ty::Discarded)
            ) {
                let mut lin = Linearity::Copyable;
                for arg in args {
                    lin = max_linearity(lin, check_expr_lin(arg, env, lctx)?.0);
                }
                return Ok((lin, None));
            }
            check_builtin_linearity(ns, op, args, *span, env, lctx)?;
        }
        Expr::List(args, _) => {
            if matches!(
                decls.types.expr(expr),
                Some(crate::lang::typed_ir::Ty::Discarded)
            ) {
                let mut lin = Linearity::Copyable;
                for arg in args {
                    lin = max_linearity(lin, check_expr_lin(arg, env, lctx)?.0);
                }
                return Ok((lin, None));
            }
            check_args(args, env, lctx)?;
        }
        Expr::Call { callee, args, span } => {
            if matches!(
                decls.types.expr(expr),
                Some(crate::lang::typed_ir::Ty::Discarded)
            ) {
                let mut lin = Linearity::Copyable;
                for arg in args {
                    lin = max_linearity(lin, check_expr_lin(arg, env, lctx)?.0);
                }
                return Ok((lin, None));
            }
            check_generic_call_linearity(callee, args, expr, *span, lctx)?;
            check_args(args, env, lctx)?;
        }
        Expr::MethodCall { base, args, .. } => {
            check_expr_lin(base, env, lctx)?;
            check_args(args, env, lctx)?;
        }
        Expr::HandleEffect {
            expr: inner,
            handlers,
            ..
        } => {
            check_expr_lin(inner, env, lctx)?;
            for (_, h) in handlers {
                check_expr_lin(h, env, lctx)?;
            }
        }
        Expr::Assert { cond, rest, .. } => {
            check_expr_lin(cond, env, lctx)?;
            if let Some(r) = rest {
                check_expr_lin(r, env, lctx)?;
            }
        }
        Expr::Unconstrained(..)
        | Expr::Unit(_)
        | Expr::Int(..)
        | Expr::BigInt(..)
        | Expr::Float(..)
        | Expr::Bool(..)
        | Expr::Str(..)
        | Expr::None(_)
        | Expr::QualCall { args: None, .. } => {}
        Expr::ListFold {
            list,
            init,
            acc_var,
            elem_var,
            body,
            span,
        } => {
            use crate::lang::typed_ir::{Ty, id};
            check_expr_lin(list, env, lctx)?;
            check_expr_lin(init, env, lctx)?;
            let Some(Ty::Fn(args, _)) = decls.types.callbacks.get(&id(expr)) else {
                return Err(LangError::refusal(
                    "type-mismatch",
                    *span,
                    "missing fold callback type",
                ));
            };
            let types = args.iter().map(Ty::surface).collect::<Vec<_>>();
            let params = [
                Pat::Var(acc_var.clone(), *span),
                Pat::Var(elem_var.clone(), *span),
            ];
            check_callback(&params, &types, body, env, lctx)?;
        }
        Expr::Lambda { params, body, .. } => {
            check_callback(params, &[], body, env, lctx)?;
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
            check_predicate(var, list_id, pred, *span, env, lctx)?;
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
                        check_predicate(var, list_id, pred, *span, &branch, lctx)?;
                    }
                }
            }
            check_expr_lin(then_br, &mut branch, lctx)?;
            branch.ensure_all_consumed_since(&env.vars.keys().cloned().collect(), *span)?;
            let mut other = env.clone();
            check_expr_lin(else_br, &mut other, lctx)?;
            reconcile_branch_envs(env, &[branch, other], *span)?;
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
            check_expr_lin(body, env, lctx)?;
            env.ensure_all_consumed_since(&outer_keys, *span)?;
            env.var_types = saved;
            env.vars.retain(|k, _| outer_keys.contains(k));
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
            check_expr_lin(then_br, &mut env_then, lctx)?;
            check_expr_lin(else_br, &mut env_else, lctx)?;
            reconcile_branch_envs(env, &[env_then, env_else], *span)?;
        }
        Expr::Match {
            scrutinee,
            arms,
            span,
        } => {
            let (slin, sty) = check_expr_lin(scrutinee, env, lctx)?;
            let outer_keys: BTreeSet<String> = env.vars.keys().cloned().collect();
            let mut arm_envs = Vec::with_capacity(arms.len());
            for (pat, body) in arms {
                let mut aenv = env.clone();
                aenv.check_binding(pat, *span)?;
                aenv.bind_pat_typed(pat, sty.as_ref(), slin, struct_lin, decls)?;
                check_expr_lin(body, &mut aenv, lctx)?;
                aenv.ensure_all_consumed_since(&outer_keys, *span)?;
                aenv.vars.retain(|k, _| outer_keys.contains(k));
                arm_envs.push(aenv);
            }
            reconcile_branch_envs(env, &arm_envs, *span)?;
        }
    }
    let ty = decls.types.surface(expr).ok_or_else(|| {
        LangError::refusal(
            "type-mismatch",
            expr.span(),
            "untyped expression in linearity check",
        )
    })?;
    Ok((type_linearity(&ty, struct_lin), Some(ty)))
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

/// Borrow an argument without consuming it (for read-only inspection builtins such as `List::len`,
/// `Map::contains`, `Set::contains`, `Pool::len`, `Option::is_some`).
fn check_borrow_arg(
    arg: &Expr,
    ns: &str,
    op: &str,
    env: &mut LinEnv,
    lctx: LinCtx<'_>,
) -> Result<(), LangError> {
    if let Expr::Var(name, sp) = arg {
        if let Some(entry) = env.vars.get(name)
            && entry.consumed
        {
            return Err(LangError::refusal(
                "linear-already-consumed",
                *sp,
                format!("resource `{name}` was already consumed"),
            ));
        }
        return Ok(());
    }
    let (lin, _) = check_expr_lin(arg, env, lctx)?;
    match lin {
        Linearity::Copyable => Ok(()),
        Linearity::Linear => Err(LangError::refusal(
            "linear-cannot-discard",
            arg.span(),
            format!("`{ns}::{op}` borrows its argument and would drop a temporary `linear` value"),
        )),
        Linearity::Affine => Err(LangError::refusal(
            "affine-unconsumed",
            arg.span(),
            format!("`{ns}::{op}` borrows its argument and would drop a temporary `affine` value"),
        )),
    }
}

/// Enforce borrow vs consume vs non-dropping signatures on qualified builtins (`List::*`, `Map::*`,
/// `Set::*`, `Pool::*`, `Option::*`, `Result::*`).
fn check_builtin_linearity(
    ns: &str,
    op: &str,
    args: &[Expr],
    span: Span,
    env: &mut LinEnv,
    lctx: LinCtx<'_>,
) -> Result<(), LangError> {
    let struct_lin = lctx.struct_lin;
    let decls = lctx.decls;

    // 1. Read-only inspection builtins borrow their container/subject without consuming it.
    let is_borrow_first = matches!(
        (ns, op),
        (
            "List" | "Map" | "Set" | "Pool" | "Bytes",
            "len" | "is_empty"
        ) | ("Map", "contains" | "has" | "contains_key")
            | ("Set", "contains")
            | ("Option", "is_some" | "is_none")
            | ("Result", "is_ok" | "is_err")
    );
    if is_borrow_first && !args.is_empty() {
        check_borrow_arg(&args[0], ns, op, env, lctx)?;
        for rest in &args[1..] {
            check_borrow_arg(rest, ns, op, env, lctx)?;
        }
        return Ok(());
    }

    // 2. Lossy / overwriting container operations cannot silently drop `linear` elements.
    if let Some(first) = args.first()
        && let Some(container_ty) = decls.types.surface(first)
    {
        let drops_linear = match (ns, op, &container_ty) {
            (
                "Map",
                "insert" | "get" | "get_or" | "remove" | "keys",
                TypeExpr::Map(_, v),
            ) if type_linearity(v, struct_lin) == Linearity::Linear => true,
            (
                "Map",
                "get" | "get_or" | "remove" | "values",
                TypeExpr::Map(k, _),
            ) if type_linearity(k, struct_lin) == Linearity::Linear => true,
            (
                "List",
                "set" | "get" | "get_or" | "head" | "tail" | "first" | "last" | "take" | "drop"
                | "slice" | "filter",
                TypeExpr::List(elem),
            ) if type_linearity(elem, struct_lin) == Linearity::Linear => true,
            ("Set", "insert" | "remove", TypeExpr::Set(elem))
                if type_linearity(elem, struct_lin) == Linearity::Linear =>
            {
                true
            }
            _ => false,
        };
        if drops_linear {
            return Err(LangError::refusal(
                "linear-cannot-discard",
                span,
                format!(
                    "`{ns}::{op}` may overwrite or drop `linear` elements inside `{container_ty:?}`"
                ),
            ));
        }
    }

    // 3. Default: consuming signature over all arguments.
    check_args(args, env, lctx)
}

/// Check call-site type-parameter instantiations of generic functions so linear/affine arguments
/// cannot be duplicated or dropped by polymorphic callees (`fn dup<T>(x: T) -> (T, T)` etc.).
fn check_generic_call_linearity(
    callee: &str,
    args: &[Expr],
    call_expr: &Expr,
    span: Span,
    lctx: LinCtx<'_>,
) -> Result<(), LangError> {
    let Some(f) = lctx.decls.functions.get(callee) else {
        return Ok(());
    };
    if f.type_params.is_empty() || lctx.visiting_generics.contains(callee) {
        return Ok(());
    }

    let mut subst = BTreeMap::new();
    for (param, arg) in f.params.iter().zip(args) {
        if let Some(arg_ty) = lctx.decls.types.surface(arg) {
            match_type_params(&param.ty, &arg_ty, &f.type_params, &mut subst);
        }
    }
    if let Some(ret_ty) = lctx.decls.types.surface(call_expr) {
        match_type_params(&f.ret_ty, &ret_ty, &f.type_params, &mut subst);
    }

    for tp in &f.type_params {
        let Some(actual_ty) = subst.get(tp) else {
            continue;
        };
        let actual_lin = type_linearity(actual_ty, lctx.struct_lin);
        if actual_lin == Linearity::Copyable {
            continue;
        }
        let mut test_lin = lctx.struct_lin.clone();
        test_lin.insert(tp.clone(), actual_lin);
        let mut next_visiting = lctx.visiting_generics.clone();
        next_visiting.insert(callee.to_owned());
        if let Err(err) = check_body_linearity_with_visiting(
            &f.params,
            f.decreases.iter().chain(&f.requires),
            &f.body,
            &test_lin,
            lctx.decls,
            &next_visiting,
        ) {
            return Err(LangError::refusal(
                "linear-generic-violation",
                span,
                format!(
                    "cannot instantiate generic parameter `{tp}` of `{callee}` with {actual_lin:?} type: {err}"
                ),
            ));
        }
    }
    Ok(())
}

fn match_type_params(
    pattern: &TypeExpr,
    actual: &TypeExpr,
    type_params: &[String],
    subst: &mut BTreeMap<String, TypeExpr>,
) {
    match (pattern, actual) {
        (TypeExpr::Named(name, args), act)
            if args.is_empty() && type_params.iter().any(|tp| tp == name) =>
        {
            subst.entry(name.clone()).or_insert_with(|| act.clone());
        }
        (TypeExpr::Named(n1, a1), TypeExpr::Named(n2, a2)) if n1 == n2 => {
            for (p, a) in a1.iter().zip(a2) {
                match_type_params(p, a, type_params, subst);
            }
        }
        (TypeExpr::Option(p), TypeExpr::Option(a))
        | (TypeExpr::List(p), TypeExpr::List(a))
        | (TypeExpr::Set(p), TypeExpr::Set(a))
        | (TypeExpr::Pool(p), TypeExpr::Pool(a)) => match_type_params(p, a, type_params, subst),
        (TypeExpr::Map(pk, pv), TypeExpr::Map(ak, av))
        | (TypeExpr::Result(pk, pv), TypeExpr::Result(ak, av))
        | (TypeExpr::Tuple(pk, pv, ..), TypeExpr::Tuple(ak, av, ..)) => {
            match_type_params(pk, ak, type_params, subst);
            match_type_params(pv, av, type_params, subst);
        }
        _ => {}
    }
}
