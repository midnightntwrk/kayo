//! Lower function components in dependency order. A potential timeout
//! propagates to callers independently of the ordinary refusal effects.

use super::{
    CoreProgram, FnDecl, LeanEmitCtx, LeanMonad, Project, TypeExpr, collect_expr_callees,
    lean_fn_type_params, lean_ident, lean_type, tarjan_scc,
};
use crate::lang::core_ir::{BinOp, BuiltinOp as B, DeclNamespace as Ns, Expr, Pat, RecursionClass, UnOp};
use crate::lang::backend::native::types::TypeCtx as Types;
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
};

#[derive(Clone)]
pub(super) struct TypeCtx {
    pub mathematical: bool,
    pub enums: crate::lang::usefulness::EnumSigs,
    math_pure: BTreeSet<String>,
    // Share the sealed expression types and lowered representations with Native.
    base: Types,
    coerced: BTreeSet<String>,
    groups: Vec<Vec<String>>,
    pub fuel: BTreeMap<String, String>,
    pub timeout: BTreeSet<String>,
    pub pure: BTreeSet<String>,
    pub hook_fns: BTreeSet<String>,
    pub measured: BTreeMap<String, usize>,
}

impl std::ops::Deref for TypeCtx {
    type Target = Types;
    fn deref(&self) -> &Types {
        &self.base
    }
}

impl TypeCtx {
    pub fn from_core(core: &CoreProgram) -> Self {
        let base = Types::from_core(core);
        let mut adj = BTreeMap::new();
        let mut measured = BTreeMap::new();
        for f in &core.fns {
            let mut calls = BTreeSet::new();
            for e in std::iter::once(&f.body)
                .chain(&f.requires)
                .chain(&f.decreases)
            {
                collect_expr_callees(e, &mut calls);
            }
            adj.insert(
                f.name.as_str(),
                calls
                    .into_iter()
                    .filter_map(|c| base.fns.get_key_value(&c).map(|(k, _)| k.as_str()))
                    .collect::<Vec<_>>(),
            );
            if let Some(Expr::Var(n, _)) = &f.decreases
                && let Some(i) = f.params.iter().position(|p| p.id == n.id)
            {
                measured.insert(f.name.clone(), i);
            }
        }
        let mut groups = vec![];
        let mut fuel = BTreeMap::new();
        let mut timeout = BTreeSet::new();
        let mut pure = BTreeSet::new();
        let mut hook_fns = BTreeSet::new();
        for group in tarjan_scc(adj.keys().copied(), &adj) {
            let first = group[0];
            let recursive = group.len() > 1
                || matches!(
                    core.fn_recursion.get(first),
                    Some(RecursionClass::Divergent | RecursionClass::DeclaredPartial)
                )
                || (adj[first].contains(&first)
                    && !matches!(
                        core.fn_recursion.get(first),
                        Some(RecursionClass::Structural { .. })
                    )
                    && !measured.contains_key(first));
            for &name in &group {
                if recursive {
                    fuel.insert(name.to_owned(), format!("kayo_{first}"));
                    measured.remove(name);
                }
                if recursive || adj[name].iter().any(|c| timeout.contains(*c)) {
                    timeout.insert(name.to_owned());
                }
                if let Some(ef) = core.fn_effects.get(name) {
                    if ef.uses_hooks {
                        hook_fns.insert(name.to_owned());
                    }
                    if !timeout.contains(name)
                        && !ef.uses_hooks
                        && !ef.propagates_opt
                        && !ef.propagates_err
                        && !base.fns[name].2
                        && (!ef.may_refuse
                            || ef.refusal_codes.iter().all(|c| {
                                matches!(
                                    c.as_str(),
                                    "int-overflow" | "int-underflow" | "div-by-zero"
                                )
                            }) && !ef.refusal_codes.is_empty())
                        && adj[name].iter().all(|c| *c == name || pure.contains(*c))
                    {
                        pure.insert(name.to_owned());
                    }
                }
            }
            groups.push(group.into_iter().map(str::to_owned).collect());
        }
        let mut types = Self {
            mathematical: true,
            enums: crate::lang::usefulness::enum_sigs(&core.enums, &core.machines),
            math_pure: BTreeSet::new(),
            base,
            coerced: BTreeSet::new(),
            groups,
            fuel,
            timeout,
            pure,
            hook_fns,
            measured,
        };
        types.refine_pure_functions(core);
        // Keep the pure equations used by mathematical proofs. Runtime calls use
        // checked definitions for partial operations such as division by zero.
        types.math_pure.clone_from(&types.pure);
        types.mathematical = false;
        types.refine_pure_functions(core);
        types
    }

    pub fn fn_ident(&self, name: &str) -> String {
        if self.math_pure.contains(name) && !self.pure.contains(name) {
            format!("__kayo_checked_{name}")
        } else {
            format!("__kayo_fn_{name}")
        }
    }

    fn refine_pure_functions(&mut self, core: &CoreProgram) {
        let by_name = core
            .fns
            .iter()
            .map(|f| (&f.name, f))
            .collect::<BTreeMap<_, _>>();
        for group in &self.groups {
            let name = &group[0];
            if self.pure.contains(name) {
                let f = by_name[name];
                let (needs_res, needs_coercion) =
                    analyze_core_purity(self, &f.body, Some(&f.ret_ty));
                if needs_res {
                    self.pure.remove(name);
                } else if needs_coercion {
                    self.coerced.insert(name.clone());
                }
            }
        }
    }
}

fn is_int_type(t: &TypeExpr) -> bool {
    matches!(
        t,
        TypeExpr::U8
            | TypeExpr::U16
            | TypeExpr::U32
            | TypeExpr::U64
            | TypeExpr::I64
            | TypeExpr::U256
            | TypeExpr::Int
    )
}

fn pick_arith_type_core(
    types: &TypeCtx,
    lhs: &Expr,
    rhs: &Expr,
    expected: Option<&TypeExpr>,
) -> Option<TypeExpr> {
    if let Some(t) = expected
        && is_int_type(t)
        && !matches!(t, TypeExpr::Int)
    {
        return Some(t.clone());
    }
    for t in [lhs.ty().repr(), rhs.ty().repr()].into_iter().flatten() {
        if is_int_type(&t) && !matches!(t, TypeExpr::Int) {
            return Some(t);
        }
    }
    if matches!(expected, Some(TypeExpr::Int))
        || [lhs, rhs]
            .iter()
            .all(|e| e.ty().repr() == Some(TypeExpr::Int))
            && (!types.mathematical || !matches!((lhs, rhs), (Expr::Int(..), Expr::Int(..))))
    {
        return Some(TypeExpr::Int);
    }
    None
}

fn pat_is_irrefutable(pat: &Pat) -> bool {
    match pat {
        Pat::Wild | Pat::Bind(_) => true,
        Pat::At(_, inner) => pat_is_irrefutable(inner),
        Pat::Tuple(a, b) => pat_is_irrefutable(a) && pat_is_irrefutable(b),
        _ => false,
    }
}

/// Pure Core-IR refusal and coercion classifier (replaces trial Lean string emission).
fn analyze_core_purity(
    types: &TypeCtx,
    expr: &Expr,
    expected: Option<&TypeExpr>,
) -> (bool, bool) {
    let mut needs_res = false;
    let mut needs_coercion = false;
    walk_core_purity(
        types,
        expr,
        expected,
        &mut needs_res,
        &mut needs_coercion,
    );
    (needs_res, needs_coercion)
}

#[expect(
    clippy::too_many_lines,
    reason = "exhaustive Core-IR refusal and coercion analysis"
)]
fn walk_core_purity(
    types: &TypeCtx,
    expr: &Expr,
    expected: Option<&TypeExpr>,
    needs_res: &mut bool,
    needs_coercion: &mut bool,
) {
    if let Some(target) = expected
        && is_int_type(target)
        && let Some(actual) = expr.ty().repr()
        && ((actual == TypeExpr::U256 && target != &actual)
            || (matches!(
                actual,
                TypeExpr::U8 | TypeExpr::U16 | TypeExpr::U32 | TypeExpr::U64 | TypeExpr::I64
            ) && target == &TypeExpr::Int))
    {
        *needs_coercion = true;
    }
    match expr {
        Expr::Unconstrained(_)
        | Expr::Assert { .. }
        | Expr::Try(..)
        | Expr::MachineInit { .. }
        | Expr::MachineRun { .. }
        | Expr::MethodCall { .. }
        | Expr::TemporalMatch { .. } => {
            *needs_res = true;
        }
        Expr::Unit(_)
        | Expr::Int(..)
        | Expr::BigInt(..)
        | Expr::Float(..)
        | Expr::Bool(..)
        | Expr::Str(..)
        | Expr::Var(..)
        | Expr::Const(..)
        | Expr::None(_) => {}
        Expr::Some(e, _) | Expr::Ok(e, _) | Expr::Err(e, _) => {
            let inner_exp = match (expr, expected) {
                (Expr::Some(..), Some(TypeExpr::Option(t)))
                | (Expr::Ok(..), Some(TypeExpr::Result(t, _)))
                | (Expr::Err(..), Some(TypeExpr::Result(_, t))) => Some(t.as_ref()),
                _ => None,
            };
            walk_core_purity(types, e, inner_exp, needs_res, needs_coercion);
        }
        Expr::Tuple(a, b, _) => {
            let (ta, tb) = match expected {
                Some(TypeExpr::Tuple(x, y, _)) => (Some(x.as_ref()), Some(y.as_ref())),
                _ => (None, None),
            };
            walk_core_purity(types, a, ta, needs_res, needs_coercion);
            walk_core_purity(types, b, tb, needs_res, needs_coercion);
        }
        Expr::List(xs, _) => {
            let et = match expected {
                Some(TypeExpr::List(t)) => Some(t.as_ref()),
                _ => None,
            };
            for x in xs {
                walk_core_purity(types, x, et, needs_res, needs_coercion);
            }
        }
        Expr::ListCons { head, tail, .. } => {
            let et = match expected {
                Some(TypeExpr::List(t)) => Some(t.as_ref()),
                _ => None,
            };
            walk_core_purity(types, head, et, needs_res, needs_coercion);
            walk_core_purity(types, tail, expected, needs_res, needs_coercion);
        }
        Expr::Unary { op, expr: inner, .. } => {
            if *op == UnOp::Neg {
                if matches!(inner.ty(), crate::lang::core_ir::CoreTy::Float(_)) {
                    let ty = inner.ty().repr();
                    walk_core_purity(types, inner, ty.as_ref(), needs_res, needs_coercion);
                } else {
                    let ty = pick_arith_type_core(types, inner, inner, expected)
                        .or(Some(TypeExpr::Int));
                    if !(types.mathematical && matches!(ty, Some(TypeExpr::Int))) {
                        *needs_res = true;
                    }
                    walk_core_purity(types, inner, ty.as_ref(), needs_res, needs_coercion);
                }
            } else {
                walk_core_purity(types, inner, Some(&TypeExpr::Bool), needs_res, needs_coercion);
            }
        }
        Expr::Binary {
            op, mode, lhs, rhs, ..
        } => match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                if let crate::lang::core_ir::BinaryMode::Float(fw) = mode {
                    let ty = fw.to_type_expr();
                    walk_core_purity(types, lhs, Some(&ty), needs_res, needs_coercion);
                    walk_core_purity(types, rhs, Some(&ty), needs_res, needs_coercion);
                } else {
                    let ty = pick_arith_type_core(types, lhs, rhs, expected);
                    if !(types.mathematical && ty == Some(TypeExpr::Int)) {
                        *needs_res = true;
                    }
                    walk_core_purity(types, lhs, ty.as_ref(), needs_res, needs_coercion);
                    walk_core_purity(types, rhs, ty.as_ref(), needs_res, needs_coercion);
                }
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let (lt, rt) =
                    crate::lang::backend::native::types::TypeCtx::comparison_types(lhs, rhs);
                let ty = match (lt, rt) {
                    (Some(ref l), Some(ref r)) if l != r && is_int_type(l) && is_int_type(r) => {
                        Some(TypeExpr::Int)
                    }
                    (Some(TypeExpr::Int), Some(r)) if !matches!(r, TypeExpr::Int) => Some(r),
                    (Some(l), _) if !matches!(l, TypeExpr::Int) => Some(l),
                    (_, Some(r)) if !matches!(r, TypeExpr::Int) => Some(r),
                    _ => None,
                };
                if ty == Some(TypeExpr::Int)
                    && [lhs, rhs]
                        .iter()
                        .any(|x| x.ty().repr() == Some(TypeExpr::U256))
                {
                    *needs_coercion = true;
                }
                walk_core_purity(types, lhs, ty.as_ref(), needs_res, needs_coercion);
                walk_core_purity(types, rhs, ty.as_ref(), needs_res, needs_coercion);
            }
            BinOp::And | BinOp::Or | BinOp::Implies => {
                walk_core_purity(types, lhs, Some(&TypeExpr::Bool), needs_res, needs_coercion);
                walk_core_purity(types, rhs, Some(&TypeExpr::Bool), needs_res, needs_coercion);
            }
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr => {
                let ty = pick_arith_type_core(types, lhs, rhs, expected);
                walk_core_purity(types, lhs, ty.as_ref(), needs_res, needs_coercion);
                walk_core_purity(types, rhs, ty.as_ref(), needs_res, needs_coercion);
            }
            BinOp::Concat => {
                walk_core_purity(types, lhs, expected, needs_res, needs_coercion);
                walk_core_purity(types, rhs, expected, needs_res, needs_coercion);
            }
        },
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => {
            walk_core_purity(types, cond, Some(&TypeExpr::Bool), needs_res, needs_coercion);
            walk_core_purity(types, then_br, expected, needs_res, needs_coercion);
            walk_core_purity(types, else_br, expected, needs_res, needs_coercion);
        }
        Expr::Let {
            pat,
            ty,
            value,
            body,
            ..
        } => {
            if !pat_is_irrefutable(pat) {
                *needs_res = true;
            }
            walk_core_purity(types, value, ty.as_deref(), needs_res, needs_coercion);
            walk_core_purity(types, body, expected, needs_res, needs_coercion);
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            walk_core_purity(
                types,
                scrutinee,
                scrutinee.ty().repr().as_ref(),
                needs_res,
                needs_coercion,
            );
            if arms.is_empty() {
                *needs_res = true;
            }
            for (_, body) in arms {
                walk_core_purity(types, body, expected, needs_res, needs_coercion);
            }
        }
        Expr::Call { callee, args, .. } => {
            let ptys = types
                .fns
                .get(callee)
                .map(|(ps, _, _)| ps.clone())
                .unwrap_or_default();
            for (i, a) in args.iter().enumerate() {
                walk_core_purity(types, a, ptys.get(i), needs_res, needs_coercion);
            }
            if !types.pure.contains(callee)
                && !callee.ends_with("_parse")
                && !callee.ends_with("_parse_str")
                && !callee.ends_with("_highlight")
                && !callee.ends_with("_encode")
                && !callee.ends_with("_decode")
            {
                *needs_res = true;
            }
        }
        Expr::QualCall {
            builtin, args, ..
        } => {
            if let Some(op) = builtin {
                match op {
                    B::IntTruncDiv(_) | B::IntTruncRem(_) => {
                        if !(types.mathematical
                            && matches!(
                                op,
                                B::IntTruncDiv(crate::lang::core_ir::IntWidth::Int)
                                    | B::IntTruncRem(crate::lang::core_ir::IntWidth::Int)
                            ))
                        {
                            *needs_res = true;
                        }
                    }
                    B::IntWrappingAdd(w) | B::IntWrappingSub(w) | B::IntWrappingMul(w) => {
                        let wty = w.repr();
                        if matches!(
                            wty,
                            TypeExpr::U8 | TypeExpr::U16 | TypeExpr::U32 | TypeExpr::U64
                        ) && let Some(as_) = args
                        {
                            for a in as_ {
                                if matches!(a.ty().repr(), Some(TypeExpr::Int | TypeExpr::I64))
                                    && !matches!(a, Expr::Int(0.., _))
                                {
                                    *needs_coercion = true;
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            if let Some(as_) = args {
                for a in as_ {
                    walk_core_purity(types, a, a.ty().repr().as_ref(), needs_res, needs_coercion);
                }
            }
        }
        Expr::Field { base, field, .. } => {
            if matches!(field.as_str(), "first" | "last") {
                *needs_res = true;
            }
            walk_core_purity(types, base, base.ty().repr().as_ref(), needs_res, needs_coercion);
        }
        Expr::Coerce { value, result_ty, .. } => {
            *needs_coercion = true;
            walk_core_purity(types, value, result_ty.repr().as_ref(), needs_res, needs_coercion);
        }
        Expr::Quantifier { pred, .. } => {
            walk_core_purity(types, pred, Some(&TypeExpr::Bool), needs_res, needs_coercion);
        }
        Expr::IsPat { expr: inner, .. } => {
            walk_core_purity(
                types,
                inner,
                inner.ty().repr().as_ref(),
                needs_res,
                needs_coercion,
            );
        }
        Expr::StructLit { base, fields, .. } => {
            if let Some(b) = base {
                walk_core_purity(types, b, expected, needs_res, needs_coercion);
            }
            for (_, v) in fields {
                walk_core_purity(types, v, v.ty().repr().as_ref(), needs_res, needs_coercion);
            }
        }
        Expr::CtorStruct { fields, .. } => {
            for (_, v) in fields {
                walk_core_purity(types, v, v.ty().repr().as_ref(), needs_res, needs_coercion);
            }
        }
        Expr::ListFold {
            list, init, body, ..
        } => {
            walk_core_purity(types, list, list.ty().repr().as_ref(), needs_res, needs_coercion);
            walk_core_purity(types, init, expected, needs_res, needs_coercion);
            walk_core_purity(types, body, expected, needs_res, needs_coercion);
        }
    }
}

fn signature(f: &FnDecl, t: &TypeCtx) -> (String, String) {
    let mut ps = lean_fn_type_params(&f.type_params);
    let mut vs = String::new();
    if t.hook_fns.contains(&f.name) {
        ps.push_str(" (__kayo_hooks : __KayoHooks)");
        vs.push_str(" __kayo_hooks");
    }
    for p in &f.params {
        let v = lean_ident(&p.name);
        let _ = write!(ps, " ({v} : {})", lean_type(&p.ty));
        let _ = write!(vs, " {v}");
    }
    (ps, vs)
}

fn function_ctx<'a>(
    core: &'a CoreProgram,
    t: &'a TypeCtx,
    f: &'a FnDecl,
    monad: LeanMonad,
) -> LeanEmitCtx<'a> {
    let mut ctx = LeanEmitCtx::new(core, t, monad);
    ctx.function = Some(&f.name);
    for p in &f.params {
        ctx.locals.insert(p.name.clone(), p.ty.clone());
    }
    ctx
}

fn body(core: &CoreProgram, t: &TypeCtx, f: &FnDecl) -> String {
    let ef = core.fn_effects.get(&f.name);
    let monad = if ef.is_some_and(|e| e.propagates_opt) {
        LeanMonad::Opt
    } else if ef.is_some_and(|e| e.propagates_err) {
        LeanMonad::Err
    } else {
        LeanMonad::Res
    };
    if t.pure.contains(&f.name)
        && !t.coerced.contains(&f.name)
        && let Some(term) = super::direct::term(f, t)
    {
        return term;
    }
    let mut ctx = function_ctx(core, t, f, monad);
    let mut term = ctx.emit_expr(&f.body, Some(&f.ret_ty));
    if let Some(req) = &f.requires {
        let r = ctx.emit_expr(req, Some(&TypeExpr::Bool));
        term = format!(
            "(do let __req ← {r}; if __req then {term} else KayoLift.kRefuse \"fn-requires-failed\")"
        );
    }
    if let Some(d) = &f.decreases {
        let m = ctx.emit_expr(d, None);
        if t.fuel.contains_key(&f.name) {
            term = format!(
                "(if __prev.any (fun n => decide (__dec ≥ n)) then KayoLift.kRefuse \"decreases-not-decreasing\" else {term})"
            );
        }
        term = format!(
            "(do let __raw ← {m}; let __dec := KayoMeasure.kMeasure __raw; if __dec < 0 then KayoLift.kRefuse \"decreases-negative\" else {term})"
        );
    }
    let ty = lean_type(&f.ret_ty);
    let err = if let TypeExpr::Result(_, e) = &f.ret_ty {
        lean_type(e)
    } else {
        "Unit".into()
    };
    if t.timeout.contains(&f.name) {
        let args = t
            .fuel
            .get(&f.name)
            .map_or_else(|| "Unit Unit".to_owned(), |tag| format!("{tag}In {tag}Out"));
        let finished = match monad {
            LeanMonad::Opt => {
                format!("KayoBody.finish ({term} : KayoBody {args} Unit {ty}) (fun _ => none)")
            }
            LeanMonad::Err => {
                format!("KayoBody.finish ({term} : KayoBody {args} {err} {ty}) Except.error")
            }
            LeanMonad::Res => term,
        };
        if t.fuel.contains_key(&f.name) {
            finished
        } else {
            format!("({finished} : KayoBody Unit Unit Empty {ty}).run (fun _ => .timeout)")
        }
    } else if t.pure.contains(&f.name) {
        format!("Id.run ({term} : Id {ty})")
    } else {
        match monad {
            LeanMonad::Res => term,
            LeanMonad::Opt => format!("kayoFinishOpt ({term} : KayoOpt {ty})"),
            LeanMonad::Err => format!("kayoFinishErr ({term} : KayoErr {err} {ty})"),
        }
    }
}

pub(super) fn emit_lean_fns_topo(project: &mut Project, core: &CoreProgram, t: &TypeCtx) {
    let by_name = core
        .fns
        .iter()
        .map(|f| (&f.name, f))
        .collect::<BTreeMap<_, _>>();
    let mut math = t.clone();
    math.mathematical = true;
    math.pure.clone_from(&t.math_pure);
    for group in &t.groups {
        let name = &group[0];
        let out = project.source(Ns::Value, name);
        if let Some(tag) = t.fuel.get(name) {
            let fs = group.iter().map(|n| by_name[n]).collect::<Vec<_>>();
            emit_group(out, core, t, tag, &fs);
            continue;
        }
        let f = by_name[name];
        if t.math_pure.contains(name) && !t.pure.contains(name) {
            emit_function(out, core, &math, f);
        }
        emit_function(out, core, t, f);
    }
}

fn emit_function(out: &mut String, core: &CoreProgram, t: &TypeCtx, f: &FnDecl) {
    let name = &f.name;
    let (ps, _) = signature(f, t);
    let wrap = if t.timeout.contains(name) {
        "Outcome "
    } else if t.pure.contains(name) {
        ""
    } else {
        "KayoRes "
    };
    let ty = lean_type(&f.ret_ty);
    let term = body(core, t, f);
    if core.pub_decls.contains(&(Ns::Value, name.clone())) {
        out.push_str("@[expose] ");
    }
    let _ = writeln!(
        out,
        "def {}{ps} : {wrap}{ty} :=\n  {term}",
        t.fn_ident(name)
    );
    if let Some(&i) = t.measured.get(name)
        && matches!(core.fn_recursion.get(name), Some(RecursionClass::Measure))
    {
        let v = lean_ident(&f.params[i].name);
        let _ = writeln!(
            out,
            "termination_by (KayoMeasure.kMeasure {v}).toNat\ndecreasing_by all_goals first | omega | simp [KayoMeasure.kMeasure]"
        );
    } else if let Some(RecursionClass::Structural {
        param_name,
        param_index,
    }) = core.fn_recursion.get(name)
        && !matches!(f.params[*param_index].ty, TypeExpr::List(_))
    {
        let _ = writeln!(out, "termination_by structural {}", lean_ident(param_name));
    }
}

// Pack the differently typed calls and returns of one recursive component
// into two sums. Each body uses KayoBody.request for recursive calls. The
// monad carries the refinement proof through bind, so the only remaining
// obligation is the same for every component, regardless of its size.
fn emit_group(out: &mut String, core: &CoreProgram, t: &TypeCtx, tag: &str, fs: &[&FnDecl]) {
    let _ = writeln!(out, "inductive {tag}In where");
    for f in fs {
        let (ps, _) = signature(f, t);
        let prev = if f.decreases.is_some() {
            " (__prev : Option Int)"
        } else {
            ""
        };
        let _ = writeln!(out, "  | call_{}{ps}{prev}", f.name);
    }
    let _ = writeln!(out, "inductive {tag}Out where");
    for f in fs {
        let _ = writeln!(
            out,
            "  | ret_{} : {} → {tag}Out",
            f.name,
            lean_type(&f.ret_ty)
        );
    }
    for f in fs {
        let (ps, vs) = signature(f, t);
        let prev = if f.decreases.is_some() {
            " (__prev : Option Int)"
        } else {
            ""
        };
        let prev_arg = if f.decreases.is_some() { " __prev" } else { "" };
        let n = &f.name;
        let ty = lean_type(&f.ret_ty);
        let _ = writeln!(
            out,
            "abbrev __kayo_req_{n} {{ε : Type}}{ps}{prev} : KayoBody {tag}In {tag}Out ε {ty} :=\n  KayoBody.bind (KayoBody.request (.call_{n}{vs}{prev_arg})) fun\n    | .ret_{n} v => pure v\n    | _ => KayoLift.kRefuse \"invalid-dispatch\""
        );
    }
    for f in fs {
        let (ps, _) = signature(f, t);
        let prev = if f.decreases.is_some() {
            " (__prev : Option Int)"
        } else {
            ""
        };
        let term = body(core, t, f);
        let _ = writeln!(
            out,
            "def __kayo_body_{}{ps}{prev} : KayoBody {tag}In {tag}Out Empty {} :=\n  {term}",
            f.name,
            lean_type(&f.ret_ty)
        );
    }
    let _ = writeln!(
        out,
        "def {tag}_body : {tag}In → KayoBody {tag}In {tag}Out Empty {tag}Out"
    );
    for f in fs {
        let (_, vs) = signature(f, t);
        let prev = if f.decreases.is_some() { " __prev" } else { "" };
        let n = &f.name;
        let _ = writeln!(
            out,
            "  | .call_{n}{vs}{prev} => do let v ← __kayo_body_{n}{vs}{prev}; pure (.ret_{n} v)"
        );
    }
    let _ = writeln!(
        out,
        "def {tag}_step (r : {tag}In → Outcome {tag}Out) (s : {tag}In) := ({tag}_body s).run r\ntheorem {tag}_fuel_mono : FuelMono (runFuel {tag}_step) :=\n  runFuel_mono_of_step_mono _ (KayoBody.mono {tag}_body)"
    );
    for f in fs {
        let (ps, vs) = signature(f, t);
        let prev = if f.decreases.is_some() { " none" } else { "" };
        let n = &f.name;
        let ty = lean_type(&f.ret_ty);
        let mut fuel = String::from("fuel");
        while f.params.iter().any(|p| p.name == fuel) || f.type_params.contains(&fuel) {
            fuel.push('\'');
        }
        let _ = writeln!(
            out,
            "def __kayo_fn_{n}_fuel ({fuel} : Nat){ps} : Outcome {ty} := do\n  match ← runFuel {tag}_step {fuel} (.call_{n}{vs}{prev}) with\n  | .ret_{n} v => pure v\n  | _ => .refused \"invalid-dispatch\""
        );
        if core.pub_decls.contains(&(Ns::Value, n.clone())) {
            out.push_str("@[expose] ");
        }
        let _ = writeln!(
            out,
            "def __kayo_fn_{n}{ps} : Outcome {ty} := __kayo_fn_{n}_fuel defaultFuel{vs}"
        );
    }
}
