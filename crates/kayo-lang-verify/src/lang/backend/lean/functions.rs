//! Lower function components in dependency order. A potential timeout
//! propagates to callers independently of the ordinary refusal effects.

use super::{names,
    CoreProgram, FnDecl, LeanEmitCtx, LeanMonad, LeanUnsupported, Project, TopoValueItem, TypeExpr,
    WithTypeParams, collect_expr_callees, emit_lean_const, lean_fn_type_params, lean_ident,
    lean_type, order_fns_and_deferred_consts, tarjan_scc,
};
use crate::lang::analyze::{BounceReason, StructuralMatch, lean_structural_shape_check};
use crate::lang::core_hash::QualKey;
use crate::lang::core_ir::{
    BinOp, BuiltinOp as B, CoreGenericParam, DeclNamespace as Ns, Expr, Pat, RecursionClass, UnOp,
};
use crate::lang::backend::native::types::TypeCtx as Types;
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
};

#[cfg(test)]
#[path = "structural_mutual_tests.rs"]
mod structural_mutual_tests;

#[derive(Clone)]
pub(super) struct TypeCtx {
    pub mathematical: bool,
    pub enums: crate::lang::usefulness::EnumSigs,
    math_pure: BTreeSet<String>,
    // Share the sealed expression types and lowered representations with Native.
    base: Types,
    coerced: BTreeSet<String>,
    pub groups: Vec<Vec<String>>,
    pub fuel: BTreeMap<String, String>,
    /// Each member of a structural `mutual` block, with the least member of its block.
    pub structural: BTreeMap<String, String>,
    /// Why each Core-structural function that Lean does not eliminate runs on fuel.
    pub bounced: BTreeMap<String, BounceReason>,
    pub timeout: BTreeSet<String>,
    pub world_fuel: BTreeSet<String>,
    entry_functions: BTreeSet<String>,
    pub ir_machine: bool,
    pub pure: BTreeSet<String>,
    pub hook_fns: BTreeSet<String>,
    pub measured: BTreeMap<String, usize>,
    pub cross_measured: BTreeSet<String>,
}

impl std::ops::Deref for TypeCtx {
    type Target = Types;
    fn deref(&self) -> &Types {
        &self.base
    }
}

impl TypeCtx {
    #[expect(clippy::too_many_lines, reason = "builds full inter-function call graph, SCCs, and recursive contract tables")]
    pub fn from_core(core: &CoreProgram) -> Self {
        let base = Types::from_core(core);
        let mut adj = BTreeMap::new();
        let mut measured = BTreeMap::new();
        let mut recursive_contracts = BTreeSet::new();
        for f in core.fns.iter().filter(|f| !super::is_synthesized_tool_fn(f)) {
            let mut calls = BTreeSet::new();
            for e in f.requires.iter().chain(&f.decreases) {
                collect_expr_callees(e, &mut calls);
            }
            if calls.contains(&f.name) {
                recursive_contracts.insert(f.name.as_str());
            }
            collect_expr_callees(&f.body, &mut calls);
            adj.insert(
                f.name.as_str(),
                calls
                    .into_iter()
                    .filter_map(|c| base.fns.get_key_value(&c).map(|(k, _)| k.as_str()))
                    .collect::<Vec<_>>(),
            );
            if let Some(Expr::Var(n, _)) = &f.decreases
                && let Some(i) = f.params.iter().position(|p| p.id == n.id)
                && !all_self_calls_fix_all_params(f)
            {
                measured.insert(f.name.clone(), i);
            }
        }
        let mut groups = vec![];
        let mut fuel = BTreeMap::new();
        let mut structural = BTreeMap::new();
        let mut bounced = BTreeMap::new();
        let mut timeout = BTreeSet::new();
        let mut pure = BTreeSet::new();
        let mut hook_fns = BTreeSet::new();
        let by_name: BTreeMap<&str, &FnDecl> = core
            .fns
            .iter()
            .filter(|f| !super::is_synthesized_tool_fn(f))
            .map(|f| (f.name.as_str(), f))
            .collect();
        for mut group in tarjan_scc(adj.keys().copied(), &adj) {
            group.sort_unstable();
            let first = group[0];
            let block = structural_block(core, &base, &by_name, &group)
                && group.iter().all(|n| adj[n].iter().all(|c| !timeout.contains(*c)));
            if block {
                structural.extend(group.iter().map(|n| ((*n).to_owned(), first.to_owned())));
            }
            let recurses = group.len() > 1 || adj[first].contains(&first);
            let core_structural = matches!(
                core.fn_recursion.get(first),
                Some(RecursionClass::Structural { .. })
            );
            let bounce = (recurses && core_structural && !block)
                .then(|| lean_structural_shape_check(core, &group).err())
                .flatten();
            if let Some(reason) = &bounce {
                bounced.extend(group.iter().map(|n| ((*n).to_owned(), reason.clone())));
            }
            let recursive = (!block && group.len() > 1)
                || bounce.is_some()
                || recursive_contracts.contains(first)
                || matches!(
                    core.fn_recursion.get(first),
                    Some(RecursionClass::Divergent | RecursionClass::DeclaredPartial)
                )
                || (recurses && !core_structural && !measured.contains_key(first));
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
        let mut cross_measured = BTreeSet::new();
        for f in core.fns.iter().filter(|f| !super::is_synthesized_tool_fn(f)) {
            if f.decreases.is_none() {
                continue;
            }
            let owner = f.measure_owner();
            for &callee_name in &adj[f.name.as_str()] {
                if callee_name == f.name.as_str() || fuel.contains_key(callee_name) {
                    continue;
                }
                if let Some(&cf) = by_name.get(callee_name)
                    && cf.decreases.is_some()
                    && cf.measure_owner() == owner
                {
                    cross_measured.insert(callee_name.to_owned());
                }
            }
        }
        let mut types = Self {
            mathematical: true,
            enums: crate::lang::usefulness::enum_sigs(&core.enums, &core.machines),
            math_pure: BTreeSet::new(),
            base,
            coerced: BTreeSet::new(),
            groups,
            ir_machine: {
                let ir_mod = |ns, name, expected| {
                    core.decl_modules.get(ns, name).and_then(|m| {
                        let (pkg, modu) = QualKey::split_module_id(m);
                        ((pkg.is_empty() || pkg == "kayo_lang_ir") && modu == expected)
                            .then_some(pkg)
                    })
                };
                match (
                    ir_mod(Ns::Value, "run_core_machine", "eval_full"),
                    ir_mod(Ns::Value, "run_machine_loop", "eval_full"),
                    ir_mod(Ns::Type, "CoreMachine", "core_ast"),
                ) {
                    (Some(p1), Some(p2), Some(p3)) => {
                        p1 == p2 && p2 == p3 && fuel.contains_key("run_machine_loop")
                    }
                    _ => false,
                }
            },
            fuel,
            structural,
            bounced,
            timeout,
            world_fuel: BTreeSet::new(),
            entry_functions: BTreeSet::new(),
            pure,
            hook_fns,
            measured,
            cross_measured,
        };
        types.refine_pure_functions(core);
        // Keep the pure equations used by mathematical proofs. Runtime calls use
        // checked definitions for partial operations such as division by zero.
        types.math_pure.clone_from(&types.pure);
        types.mathematical = false;
        types.refine_pure_functions(core);
        types
    }

    pub fn plan_entry_fuel(&mut self, core: &CoreProgram, order: &[String]) {
        use super::LawBody;
        let bodies = core
            .queries
            .iter()
            .map(|q| (&q.name, &q.body))
            .chain(core.laws.iter().filter_map(|l| match &l.body {
                LawBody::Expr(e) | LawBody::ForallVal { body: e, .. } => Some((&l.name, e)),
                _ => None,
            }))
            .collect::<BTreeMap<_, _>>();
        for name in order {
            let Some(body) = bodies.get(name) else {
                continue;
            };
            let mut calls = BTreeSet::new();
            collect_expr_callees(body, &mut calls);
            if calls
                .iter()
                .any(|c| self.timeout.contains(c) || self.world_fuel.contains(c))
            {
                self.world_fuel.insert(name.clone());
                self.entry_functions.extend(calls);
            }
        }
        for group in self.groups.iter().rev() {
            let name = &group[0];
            if self.entry_functions.contains(name)
                && self.timeout.contains(name)
                && !self.fuel.contains_key(name)
                && let Some(f) = core.fns.iter().find(|f| &f.name == name)
            {
                for e in std::iter::once(&f.body)
                    .chain(&f.requires)
                    .chain(&f.decreases)
                {
                    collect_expr_callees(e, &mut self.entry_functions);
                }
            }
        }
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
            .filter(|f| !super::is_synthesized_tool_fn(f))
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

/// Whether `group`, in name order, is emitted as one structural `mutual` block, apart from the
/// rule that no member calls a fuel-bounded function.
///
/// The Core classification holds for the group, no member uses a hook or decreases on an indexed
/// data type, and Lean 4 patterns express every arm pattern of each `match` on a variable that
/// holds a call into the group.
fn structural_block(
    core: &CoreProgram,
    base: &Types,
    by_name: &BTreeMap<&str, &FnDecl>,
    group: &[&str],
) -> bool {
    let Some(scc) = core
        .lean_structural_sccs()
        .iter()
        .find(|scc| scc.members.iter().map(|(n, _)| n.as_str()).eq(group.iter().copied()))
    else {
        return false;
    };
    scc.members.iter().all(|(name, index)| {
        let f = by_name[name.as_str()];
        let param = &f.params[*index];
        !core.fn_effects.get(name).is_some_and(|ef| ef.uses_hooks)
            && !super::mentions_indexed_data(core, &param.ty)
            && recursive_matches_are_native(base, &f.body, group)
    })
}

fn recursive_matches_are_native(base: &Types, e: &Expr, group: &[&str]) -> bool {
    if let Expr::Match { scrutinee, arms, .. } = e
        && matches!(scrutinee.as_ref(), Expr::Var(..))
    {
        let mut callees = BTreeSet::new();
        for (_, arm) in arms {
            collect_expr_callees(arm, &mut callees);
        }
        let native = |pat: &Pat| {
            crate::lang::core_ir::expand_or(pat)
                .iter()
                .all(|alt| LeanEmitCtx::native_pat(base, alt, &mut BTreeSet::new()).is_some())
        };
        if group.iter().any(|n| callees.contains(*n)) && !arms.iter().all(|(pat, _)| native(pat)) {
            return false;
        }
    }
    let mut ok = true;
    crate::lang::core_ir::for_each_child(e, &mut |child| {
        ok = ok && recursive_matches_are_native(base, child, group);
    });
    ok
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
        | Expr::ConstParam { .. }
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
            if !LeanEmitCtx::is_irrefutable_pat(pat, &types.enums) {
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
            let guarded = arms.iter().any(|(pat, _)| {
                crate::lang::core_ir::expand_or(pat)
                    .iter()
                    .any(|alt| LeanEmitCtx::native_pat(types, alt, &mut BTreeSet::new()).is_none())
            });
            let guarded_needs_fail = guarded
                && !arms
                    .iter()
                    .any(|(pat, _)| LeanEmitCtx::is_irrefutable_pat(pat, &types.enums));
            if arms.is_empty()
                || guarded_needs_fail
                || (!guarded && crate::lang::usefulness::core_needs_fallback(arms, &types.enums))
            {
                *needs_res = true;
            }
            for (_, body) in arms {
                walk_core_purity(types, body, expected, needs_res, needs_coercion);
            }
        }
        Expr::Call {
            callee,
            target,
            args,
            ..
        } => {
            use crate::lang::core_ir::{CalleeTarget, GrammarOp};
            let ptys = match target {
                CalleeTarget::Fn(_) | CalleeTarget::Mapping { .. } => types
                    .fns
                    .get(callee)
                    .map(|(ps, _, _)| ps.clone())
                    .unwrap_or_default(),
                CalleeTarget::Query(_) => types
                    .queries
                    .get(callee)
                    .map(|(ps, _)| ps.clone())
                    .unwrap_or_default(),
                CalleeTarget::Law(_) => types.laws.get(callee).cloned().unwrap_or_default(),
                CalleeTarget::Grammar { .. } | CalleeTarget::Builtin(_) => Vec::new(),
            };
            for (i, a) in args.iter().enumerate() {
                walk_core_purity(types, a, ptys.get(i), needs_res, needs_coercion);
            }
            let is_pure_call = match target {
                CalleeTarget::Fn(_) | CalleeTarget::Mapping { .. } => types.pure.contains(callee),
                CalleeTarget::Grammar { op, .. } => matches!(
                    op,
                    GrammarOp::Parse | GrammarOp::ParseStr | GrammarOp::Lex | GrammarOp::Highlight
                ),
                CalleeTarget::Query(_) | CalleeTarget::Law(_) | CalleeTarget::Builtin(_) => false,
            };
            if !is_pure_call {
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
                    B::IntDivS(_) | B::IntRemS(_) | B::IntSext(_) => *needs_res = true,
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

fn is_const_generic(f: &FnDecl) -> bool {
    f.generic_params
        .iter()
        .any(|p| matches!(p, CoreGenericParam::ConstNat { .. }))
}

fn calls_const_generic(core: &CoreProgram, body: &Expr) -> bool {
    let mut callees = BTreeSet::new();
    collect_expr_callees(body, &mut callees);
    core.fns
        .iter()
        .any(|f| !super::is_synthesized_tool_fn(f) && is_const_generic(f) && callees.contains(&f.name))
}

/// Whether `e` or one of its subexpressions is a value of a const-generic data type, whose
/// members need index casts.
fn uses_indexed_data(core: &CoreProgram, e: &Expr) -> bool {
    let mut found = e.ty().repr().is_some_and(|ty| super::mentions_indexed_data(core, &ty));
    crate::lang::core_ir::for_each_child(e, &mut |child| {
        found = found || uses_indexed_data(core, child);
    });
    found
}

/// Refuses a const-generic function in a fuel group.
///
/// The request and response sums `{tag}In` and `{tag}Out` of a fuel group are closed types, so a
/// const `Nat` parameter of a member would occur unbound in them.
///
/// # Errors
/// Returns [`LeanUnsupported::ConstGenericFuelFn`] naming the first such function.
pub(super) fn refuse_const_generic_fuel(
    core: &CoreProgram,
    t: &TypeCtx,
) -> Result<(), LeanUnsupported> {
    match core
        .fns
        .iter()
        .find(|f| !super::is_synthesized_tool_fn(f) && is_const_generic(f) && t.fuel.contains_key(&f.name))
    {
        Some(f) => Err(LeanUnsupported::ConstGenericFuelFn {
            function: f.name.clone(),
            group: t.fuel[&f.name].clone(),
        }),
        None => Ok(()),
    }
}

fn fn_type_scope<'a>(t: &'a TypeCtx, f: &'a FnDecl) -> WithTypeParams<'a, TypeCtx> {
    WithTypeParams {
        scope: t,
        params: &f.generic_params,
    }
}

fn signature(f: &FnDecl, t: &TypeCtx) -> (String, String) {
    let mut ps = lean_fn_type_params(&f.generic_params);
    let mut vs = String::new();
    let scope = fn_type_scope(t, f);
    if t.hook_fns.contains(&f.name) {
        ps.push_str(" (__kayo_hooks : __KayoHooks)");
        vs.push_str(" __kayo_hooks");
    }
    for p in &f.params {
        let v = lean_ident(&p.name);
        let _ = write!(ps, " ({v} : {})", lean_type(&scope, &p.ty));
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

fn call_signature(f: &FnDecl, t: &TypeCtx) -> String {
    let mut vs = String::new();
    for p in &f.generic_params {
        if let CoreGenericParam::ConstNat { name, min } = p {
            let _ = write!(vs, " {}", lean_ident(name));
            if *min > 0 {
                let _ = write!(vs, " {}", super::lean_bound_hyp(name));
            }
        }
    }
    if t.hook_fns.contains(&f.name) {
        vs.push_str(" __kayo_hooks");
    }
    for p in &f.params {
        let _ = write!(vs, " {}", lean_ident(&p.name));
    }
    vs
}

fn pat_signature(f: &FnDecl, t: &TypeCtx) -> String {
    let mut vs = String::new();
    if t.hook_fns.contains(&f.name) {
        vs.push_str(" __kayo_hooks");
    }
    for (i, p) in f.params.iter().enumerate() {
        if super::expr::is_lean_pattern_name_str(&p.name) {
            let _ = write!(vs, " __k_p_{i}");
        } else {
            let _ = write!(vs, " {}", lean_ident(&p.name));
        }
    }
    vs
}

fn body_shadows_measured_param(t: &TypeCtx, f: &FnDecl) -> Option<usize> {
    let &i = t.measured.get(&f.name)?;
    let p = &f.params[i];
    super::expr::expr_binds_name(&f.body, &p.name, p.id).then_some(i)
}

fn body(core: &CoreProgram, t: &TypeCtx, f: &FnDecl, entry_fuel: bool) -> String {
    let monad = fn_monad(core, f);
    // The direct equations apply a callee to its value arguments only and cast no index.
    if t.pure.contains(&f.name)
        && !t.coerced.contains(&f.name)
        && !calls_const_generic(core, &f.body)
        && !uses_indexed_data(core, &f.body)
        && let Some(term) = super::direct::term(f, t)
    {
        return term;
    }
    let mut ctx = function_ctx(core, t, f, monad);
    ctx.law_fuel_param = entry_fuel;
    let shadowed_measure = body_shadows_measured_param(t, f);
    if shadowed_measure.is_some() {
        ctx.measured_old = Some("__kayo_old_measure".to_owned());
    }
    let mut term = ctx.emit_expr(&f.body, Some(&f.ret_ty));
    if let Some(i) = shadowed_measure {
        let param_v = lean_ident(&f.params[i].name);
        term = format!("(let __kayo_old_measure := {param_v}; {term})");
    }
    // Calls in a contract run before the current invocation has a measure.
    ctx.in_contract = true;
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
    if let Some(req) = &f.requires {
        let r = ctx.emit_expr(req, Some(&TypeExpr::Bool));
        term = format!(
            "(do let __req ← {r}; if __req then {term} else KayoLift.kRefuse \"fn-requires-failed\")"
        );
    }
    let scope = fn_type_scope(t, f);
    let ty = lean_type(&scope, &f.ret_ty);
    let err = if let TypeExpr::Result(_, e) = &f.ret_ty {
        lean_type(&scope, e)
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
                format!("KayoBody.finish ({term} : KayoBody {args} Unit {ty}) (fun _ => Option.none)")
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
    } else {
        finish(t, f, monad, term)
    }
}

fn body_with_prev(core: &CoreProgram, t: &TypeCtx, f: &FnDecl, entry_fuel: bool) -> String {
    let monad = fn_monad(core, f);
    let mut ctx = function_ctx(core, t, f, monad);
    ctx.law_fuel_param = entry_fuel;
    let vs = call_signature(f, t);
    let target = if entry_fuel {
        format!("__kayo_fn_{}_fuel __kayo_fuel{vs}", f.name)
    } else {
        format!("{}{vs}", t.fn_ident(&f.name))
    };
    let mut term = if t.timeout.contains(&f.name) {
        format!("KayoBody.lift ({target})")
    } else if monad == LeanMonad::Res {
        target
    } else {
        format!("KayoLift.kLift ({target})")
    };
    ctx.in_contract = true;
    if let Some(d) = &f.decreases {
        let m = ctx.emit_expr(d, None);
        term = format!(
            "(if __prev.any (fun n => decide (__dec ≥ n)) then KayoLift.kRefuse \"decreases-not-decreasing\" else {term})"
        );
        term = format!(
            "(do let __raw ← {m}; let __dec := KayoMeasure.kMeasure __raw; if __dec < 0 then KayoLift.kRefuse \"decreases-negative\" else {term})"
        );
    }
    if let Some(req) = &f.requires {
        let r = ctx.emit_expr(req, Some(&TypeExpr::Bool));
        term = format!(
            "(do let __req ← {r}; if __req then {term} else KayoLift.kRefuse \"fn-requires-failed\")"
        );
    }
    let scope = fn_type_scope(t, f);
    let ty = lean_type(&scope, &f.ret_ty);
    let err = if let TypeExpr::Result(_, e) = &f.ret_ty {
        lean_type(&scope, e)
    } else {
        "Unit".into()
    };
    if t.timeout.contains(&f.name) {
        let finished = match monad {
            LeanMonad::Opt => {
                format!("KayoBody.finish ({term} : KayoBody Unit Unit Unit {ty}) (fun _ => Option.none)")
            }
            LeanMonad::Err => {
                format!("KayoBody.finish ({term} : KayoBody Unit Unit {err} {ty}) Except.error")
            }
            LeanMonad::Res => term,
        };
        format!("({finished} : KayoBody Unit Unit Empty {ty}).run (fun _ => .timeout)")
    } else {
        finish(t, f, monad, term)
    }
}

fn fn_monad(core: &CoreProgram, f: &FnDecl) -> LeanMonad {
    let ef = core.fn_effects.get(&f.name);
    if ef.is_some_and(|e| e.propagates_opt) {
        LeanMonad::Opt
    } else if ef.is_some_and(|e| e.propagates_err) {
        LeanMonad::Err
    } else {
        LeanMonad::Res
    }
}

/// Runs the body `term` of the fuel-free function `f` in its result type.
fn finish(t: &TypeCtx, f: &FnDecl, monad: LeanMonad, term: String) -> String {
    let scope = fn_type_scope(t, f);
    let ty = lean_type(&scope, &f.ret_ty);
    if t.pure.contains(&f.name) {
        return format!("Id.run ({term} : Id {ty})");
    }
    match monad {
        LeanMonad::Res => term,
        LeanMonad::Opt => format!("kayoFinishOpt ({term} : KayoOpt {ty})"),
        LeanMonad::Err => {
            let err = match &f.ret_ty {
                TypeExpr::Result(_, e) => lean_type(&scope, e),
                _ => "Unit".into(),
            };
            format!("kayoFinishErr ({term} : KayoErr {err} {ty})")
        }
    }
}

/// Emits `fs`, in name order, as one `mutual` block of structurally recursive definitions.
///
/// Each definition is a `match` on its decreasing parameter, so that Lean derives one case of
/// `mutual_induct` per arm. The block is followed by an alias of `mutual_induct` per member and
/// by checks that Lean derives `eq_def` and `mutual_induct`. For `hidden` bodies `mutual_induct`
/// is private, and so are its aliases.
pub(super) fn emit_structural_group(
    out: &mut String,
    core: &CoreProgram,
    t: &TypeCtx,
    fs: &[&FnDecl],
    hidden: bool,
) {
    out.push_str("@[expose] section\nmutual\n");
    for &f in fs {
        let Some(RecursionClass::Structural { param_index, .. }) = core.fn_recursion.get(&f.name)
        else {
            continue;
        };
        let param = &f.params[*param_index];
        let Some(shape) = StructuralMatch::of(&f.body, param.id) else {
            continue;
        };
        let monad = fn_monad(core, f);
        let term = function_ctx(core, t, f, monad).emit_hoisted_match(
            &shape,
            param,
            &f.ret_ty,
            &|term| finish(t, f, monad, term),
        );
        let (ps, _) = signature(f, t);
        let wrap = if t.pure.contains(&f.name) { "" } else { "KayoRes " };
        let _ = writeln!(
            out,
            "def {}{ps} : {wrap}{} :=\n  {term}\ntermination_by structural {}",
            t.fn_ident(&f.name),
            lean_type(&fn_type_scope(t, f), &f.ret_ty),
            lean_ident(&param.name)
        );
    }
    out.push_str("end\n");
    let first = t.fn_ident(&fs[0].name);
    let scope = if hidden { "private " } else { "" };
    for f in fs {
        let _ = writeln!(
            out,
            "{scope}abbrev {} := @{first}.mutual_induct",
            lean_ident(&format!("kayo_{}_mutual_induct", f.name))
        );
    }
    for f in fs {
        let _ = writeln!(
            out,
            "example : True := by have := @{}.eq_def; trivial",
            t.fn_ident(&f.name)
        );
    }
    let _ = writeln!(out, "example : True := by have := @{first}.mutual_induct; trivial\nend");
}

fn emit_fn_group(
    project: &mut Project<'_>,
    core: &CoreProgram,
    t: &TypeCtx,
    math: &TypeCtx,
    by_name: &BTreeMap<&String, &FnDecl>,
    group: &[String],
) {
    let name = &group[0];
    let out = project.source(Ns::Value, name);
    let start = out.len();
    if t.structural.contains_key(name) {
        let fs = group.iter().map(|n| by_name[n]).collect::<Vec<_>>();
        emit_structural_group(out, core, t, &fs, false);
        let text = names::declared(&out[start..]);
        for name in group {
            project.record_function(core, &text, name, names::STRUCTURAL);
        }
        return;
    }
    if let Some(tag) = t.fuel.get(name) {
        let fs = group.iter().map(|n| by_name[n]).collect::<Vec<_>>();
        emit_group(out, core, t, tag, &fs);
        let text = names::declared(&out[start..]);
        for name in group {
            project.record_function(core, &text, name, names::DISPATCHED);
        }
        return;
    }
    let f = by_name[name];
    if t.math_pure.contains(name) && !t.pure.contains(name) {
        emit_function(out, core, math, f, false);
    }
    emit_function(out, core, t, f, false);
    if t.timeout.contains(name) && t.entry_functions.contains(name) {
        emit_function(out, core, t, f, true);
    }
    let text = names::declared(&out[start..]);
    project.record_function(core, &text, name, names::FUNCTION);
}

pub(super) fn emit_lean_fns_topo(
    project: &mut Project<'_>,
    core: &CoreProgram,
    t: &TypeCtx,
    deferred_consts: &BTreeSet<&str>,
) -> Result<(), crate::lang::span::LangError> {
    let by_name = core
        .fns
        .iter()
        .filter(|f| !super::is_synthesized_tool_fn(f))
        .map(|f| (&f.name, f))
        .collect::<BTreeMap<_, _>>();
    let mut math = t.clone();
    math.mathematical = true;
    math.pure.clone_from(&t.math_pure);
    if deferred_consts.is_empty() {
        for group in &t.groups {
            emit_fn_group(project, core, t, &math, &by_name, group);
        }
    } else {
        let type_used = core.type_index_consts();
        for item in order_fns_and_deferred_consts(core, &t.groups, deferred_consts) {
            match item {
                TopoValueItem::FnGroup(i) => {
                    emit_fn_group(project, core, t, &math, &by_name, &t.groups[i]);
                }
                TopoValueItem::Const(c) => {
                    let out = project.source(Ns::Constant, &c.name);
                    let start = out.len();
                    emit_lean_const(out, core, t, c, &type_used);
                    let text = names::declared(&out[start..]);
                    project.record(&text, Ns::Constant, &c.name, names::CONSTANT);
                }
            }
        }
    }
    if project.is_modular() {
        use names::Equation::{RequestEval, RequestRun, Succ, Zero};
        let language = core
            .decl_modules
            .get(Ns::Type, "KProgram")
            .is_some_and(|m| {
                let (pkg, modu) = QualKey::split_module_id(m);
                (pkg.is_empty() || pkg == "kayo_lang_spec") && modu == "ast"
            });
        let mut specialized = Vec::new();
        let mut select = |owner: &'static str,
                          source: &'static str,
                          dependencies: &[(&str, names::Equation)]| {
            if !t.fuel.contains_key(owner) || project.imported_owner(Ns::Value, owner).is_some() {
                return;
            }
            for &(name, kind) in dependencies {
                kind.include(project.equations.entry(name.to_owned()).or_default());
            }
            specialized.push((owner, source));
        };
        if language {
            select(
                "match_pat",
                PATTERN_EQNS,
                &[
                    ("vals_eq", Succ),
                    ("match_pat", RequestEval),
                    ("match_tuple_pat", RequestEval),
                ],
            );
            select(
                "eval_expr_eff",
                EVAL_EQNS,
                &[
                    ("eval_expr", Succ),
                    ("eval_expr_eff", RequestRun),
                    ("eval_block_eff", RequestRun),
                    ("eval_match_arms_eff", RequestRun),
                ],
            );
        }
        if t.ir_machine {
            select(
                "run_machine_loop",
                MACHINE_EQNS,
                &[("run_machine_loop", Zero), ("run_machine_loop", RequestRun)],
            );
        }
        for (name, selected) in std::mem::take(&mut project.equations) {
            let Some(tag) = t.fuel.get(&name) else {
                return Err(super::project::backend_error(&format!(
                    "missing dispatcher for equation dependency `{name}`"
                )));
            };
            let out = project.source(Ns::Value, &name);
            let start = out.len();
            emit_dispatch_equations(out, t, tag, by_name[&name], &selected);
            let equations = names::declared(&out[start..]);
            project.record_function(core, &equations, &name, names::DISPATCH_EQUATIONS);
        }
        for (name, source) in specialized {
            project.source(Ns::Value, name).push_str(source);
            project.record_fixed(source);
        }
    }
    Ok(())
}

fn all_self_calls_fix_all_params(f: &FnDecl) -> bool {
    fn resolve(aliases: &BTreeMap<u32, u32>, mut id: u32) -> u32 {
        while let Some(&next) = aliases.get(&id) {
            if next == id {
                break;
            }
            id = next;
        }
        id
    }
    fn visit(
        e: &Expr,
        f: &FnDecl,
        aliases: &mut BTreeMap<u32, u32>,
        saw_call: &mut bool,
        all_fixed: &mut bool,
    ) {
        if !*all_fixed {
            return;
        }
        if let Expr::Let {
            pat: Pat::Bind(v),
            value,
            body,
            ..
        } = e
        {
            visit(value, f, aliases, saw_call, all_fixed);
            let prev = if let Expr::Var(rhs, _) = value.as_ref() {
                aliases.insert(v.id, resolve(aliases, rhs.id))
            } else {
                None
            };
            visit(body, f, aliases, saw_call, all_fixed);
            match prev {
                Some(old) => {
                    aliases.insert(v.id, old);
                }
                None => {
                    aliases.remove(&v.id);
                }
            }
            return;
        }
        if let Expr::Call { callee, args, .. } = e
            && callee == &f.name
        {
            *saw_call = true;
            let fixed = args.len() == f.params.len()
                && args.iter().zip(&f.params).all(|(a, p)| {
                    matches!(a, Expr::Var(v, _) if resolve(aliases, v.id) == p.id)
                });
            if !fixed {
                *all_fixed = false;
                return;
            }
        }
        crate::lang::core_ir::for_each_child(e, &mut |child| {
            visit(child, f, aliases, saw_call, all_fixed);
        });
    }
    let mut aliases = BTreeMap::new();
    let mut saw_call = false;
    let mut all_fixed = true;
    visit(&f.body, f, &mut aliases, &mut saw_call, &mut all_fixed);
    saw_call && all_fixed
}

pub(super) fn emit_function(
    out: &mut String,
    core: &CoreProgram,
    t: &TypeCtx,
    f: &FnDecl,
    entry_fuel: bool,
) {
    let name = &f.name;
    let (ps, _) = signature(f, t);
    let wrap = if t.timeout.contains(name) {
        "Outcome "
    } else if t.pure.contains(name) {
        ""
    } else {
        "KayoRes "
    };
    let ty = lean_type(&fn_type_scope(t, f), &f.ret_ty);
    let term = body(core, t, f, entry_fuel);
    let mut ident = t.fn_ident(name);
    if entry_fuel {
        ident.push_str("_fuel (__kayo_fuel : Nat)");
    }
    // A bound hypothesis, or a parameter that only pins an index, is part of the signature even
    // when the body never refers to it.
    if is_const_generic(f) {
        out.push_str("set_option linter.unusedVariables false in\n");
    }
    if core.pub_decls.contains(&(Ns::Value, name.clone())) || name == "malt" {
        out.push_str("@[expose] ");
    }
    let _ = writeln!(out, "def {ident}{ps} : {wrap}{ty} :=\n  {term}");
    if let Some(&i) = t.measured.get(name)
        && matches!(core.fn_recursion.get(name), Some(RecursionClass::Measure))
    {
        let v = lean_ident(&f.params[i].name);
        let decreasing = if body_shadows_measured_param(t, f).is_some() {
            "all_goals (try dsimp +zetaDelta at *); first | omega | (simp [KayoMeasure.kMeasure] at *; try omega)"
        } else {
            "all_goals first | omega | simp [KayoMeasure.kMeasure]"
        };
        let _ = writeln!(
            out,
            "termination_by (KayoMeasure.kMeasure {v}).toNat\ndecreasing_by {decreasing}"
        );
    } else if let Some(RecursionClass::Structural {
        param_name,
        param_index,
    }) = core.fn_recursion.get(name)
        && !matches!(f.params[*param_index].ty, TypeExpr::List(_))
    {
        let _ = writeln!(out, "termination_by structural {}", lean_ident(param_name));
    }
    if t.cross_measured.contains(name) && !t.mathematical {
        let worker_term = body_with_prev(core, t, f, entry_fuel);
        let worker_ident = if entry_fuel {
            format!("__kayo_worker_{name}_fuel (__kayo_fuel : Nat)")
        } else {
            format!("__kayo_worker_{name}")
        };
        if is_const_generic(f) {
            out.push_str("set_option linter.unusedVariables false in\n");
        }
        if core.pub_decls.contains(&(Ns::Value, name.clone())) || name == "malt" {
            out.push_str("@[expose] ");
        }
        let _ = writeln!(
            out,
            "def {worker_ident}{ps} (__prev : Option Int) : {wrap}{ty} :=\n  {worker_term}"
        );
    }
}

// Pack the differently typed calls and returns of one recursive component
// into two sums. Each body uses KayoBody.request for recursive calls. The
// monad carries the refinement proof through bind, so the only remaining
// obligation is the same for every component, regardless of its size.
fn emit_group(out: &mut String, core: &CoreProgram, t: &TypeCtx, tag: &str, fs: &[&FnDecl]) {
    out.push_str("@[expose] section\n");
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
            lean_type(&fn_type_scope(t, f), &f.ret_ty)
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
        let ty = lean_type(&fn_type_scope(t, f), &f.ret_ty);
        let _ = writeln!(
            out,
            "abbrev __kayo_req_{n} {{ε : Type}}{ps}{prev} : KayoBody {tag}In {tag}Out ε {ty} :=\n  KayoBody.bind (KayoBody.request (.call_{n}{vs}{prev_arg})) fun\n    | .ret_{n} v => pure v\n    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])"
        );
    }
    for f in fs {
        let (ps, _) = signature(f, t);
        let prev = if f.decreases.is_some() {
            " (__prev : Option Int)"
        } else {
            ""
        };
        let term = body(core, t, f, false);
        let _ = writeln!(
            out,
            "def __kayo_body_{}{ps}{prev} : KayoBody {tag}In {tag}Out Empty {} :=\n  {term}",
            f.name,
            lean_type(&fn_type_scope(t, f), &f.ret_ty)
        );
    }
    let _ = writeln!(
        out,
        "def {tag}_body : {tag}In → KayoBody {tag}In {tag}Out Empty {tag}Out"
    );
    for f in fs {
        let pvs = pat_signature(f, t);
        let prev = if f.decreases.is_some() { " __prev" } else { "" };
        let n = &f.name;
        let _ = writeln!(
            out,
            "  | .call_{n}{pvs}{prev} => do let v ← __kayo_body_{n}{pvs}{prev}; pure (.ret_{n} v)"
        );
    }
    let _ = writeln!(
        out,
        "def {tag}_step (r : {tag}In → Outcome {tag}Out) (s : {tag}In) := ({tag}_body s).run r\ntheorem {tag}_fuel_mono : FuelMono (runFuel {tag}_step) :=\n  runFuel_mono_of_step_mono _ (KayoBody.mono {tag}_body)"
    );
    if fs.len() > 1 {
        emit_member_addresses(out, t, tag, fs);
    }
    for f in fs {
        let (ps, vs) = signature(f, t);
        let prev = if f.decreases.is_some() { " Option.none" } else { "" };
        let n = &f.name;
        let ty = lean_type(&fn_type_scope(t, f), &f.ret_ty);
        let mut fuel = String::from("fuel");
        while f.params.iter().any(|p| p.name == fuel) || f.has_generic_param(&fuel) {
            fuel.push('\'');
        }
        let (worker, extra, arg) = worker_signature(f);
        let _ = writeln!(
            out,
            "def {worker} ({fuel} : Nat){ps}{extra} : Outcome {ty} := do\n  match ← runFuel {tag}_step {fuel} (.call_{n}{vs}{arg}) with\n  | .ret_{n} v => pure v\n  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])"
        );
        if f.decreases.is_some() {
            let _ = writeln!(
                out,
                "def __kayo_fn_{n}_fuel ({fuel} : Nat){ps} : Outcome {ty} := {worker} {fuel}{vs}{prev}"
            );
        } else {
            let _ = writeln!(out, "abbrev __kayo_worker_{n} := @__kayo_fn_{n}_fuel");
        }
        let _ = writeln!(
            out,
            "def __kayo_fn_{n}{ps} : Outcome {ty} := __kayo_fn_{n}_fuel defaultFuel{vs}"
        );
    }
    out.push_str("end\n");
}

fn emit_member_addresses(out: &mut String, t: &TypeCtx, tag: &str, fs: &[&FnDecl]) {
    for f in fs {
        let n = &f.name;
        if format!("kayo_{n}") != tag {
            let _ = writeln!(
                out,
                "abbrev kayo_{n}In := {tag}In\nabbrev kayo_{n}Out := {tag}Out\nabbrev kayo_{n}_step := {tag}_step\ntheorem kayo_{n}_fuel_mono : FuelMono (runFuel kayo_{n}_step) := {tag}_fuel_mono"
            );
        }
        let (ps, vs) = signature(f, t);
        let (prev, prev_arg) = if f.decreases.is_some() {
            (" (__prev : Option Int)", " __prev")
        } else {
            ("", "")
        };
        let mut r = String::from("__r");
        while f.params.iter().any(|p| p.name == r) || f.has_generic_param(&r) {
            r.push('\'');
        }
        let _ = writeln!(
            out,
            "theorem kayo_{n}_step_eq ({r} : {tag}In → Outcome {tag}Out){ps}{prev} :\n    kayo_{n}_step {r} (.call_{n}{vs}{prev_arg}) =\n      KayoProg.run (do let v ← __kayo_body_{n}{vs}{prev_arg}; pure (.ret_{n} v)) {r} := rfl"
        );
    }
}

fn worker_signature(f: &FnDecl) -> (String, &'static str, &'static str) {
    if f.decreases.is_some() {
        (
            format!("__kayo_worker_{}", f.name),
            " (__prev : Option Int)",
            " __prev",
        )
    } else {
        (format!("__kayo_fn_{}_fuel", f.name), "", "")
    }
}

pub(super) const FUEL_API: &str = r"
theorem defaultFuel_ge_four : 4 ≤ defaultFuel := by decide
theorem defaultFuel_succ : ∃ k : Nat, defaultFuel = k + 1 :=
  ⟨defaultFuel - 1, by have := defaultFuel_ge_four; omega⟩
theorem defaultFuel_four : ∃ k : Nat, defaultFuel = k + 4 :=
  ⟨defaultFuel - 4, by have := defaultFuel_ge_four; omega⟩

def irMachineStepLimit : Nat := 10000
def irMachineDispatcherFuel : Nat := irMachineStepLimit + 1

namespace KayoProg
variable {σ τ ε α β : Type}

theorem run_map_ret (x : KayoProg σ τ Empty α) (f : σ → Outcome τ) (g : α → β) :
    (do let v ← x; pure (g v) : KayoProg σ τ Empty β).run f = tagOutcome g (x.run f) := by
  rw [run_bind]
  cases x.run f <;> rfl

theorem eval_request_bind (s : σ) (k : τ → KayoProg σ τ ε α) (f : σ → Outcome τ) :
    (bind (request s) k).eval f =
      match f s with
      | .ok t => (k t).eval f
      | .refused c => .refused c
      | .timeout => .timeout := by
  rw [eval_bind, eval_request]
  cases f s <;> rfl

end KayoProg
";

pub(super) fn emit_dispatch_equations(
    out: &mut String,
    t: &TypeCtx,
    tag: &str,
    f: &FnDecl,
    selected: &BTreeSet<names::Equation>,
) {
    use names::Equation;
    let n = &f.name;
    let ty = lean_type(&fn_type_scope(t, f), &f.ret_ty);
    let (ps, vs) = signature(f, t);
    let (worker, extra, arg) = worker_signature(f);
    let params = format!("{ps}{extra}");
    let args = format!("{vs}{arg}");
    let raw = format!("runFuel {tag}_step");
    let call = format!("(.call_{n}{args})");
    let body = format!("(__kayo_body_{n}{args})");
    let ret = format!("{tag}Out.ret_{n}");
    for kind in selected {
        let _ = match kind {
            Equation::Zero => writeln!(
                out,
                r"
theorem {n}_zero{params} :
    {worker} 0{args} = .timeout := rfl"
            ),
            Equation::RawSucc => writeln!(
                out,
                r"
theorem {n}_raw_succ (__k : Nat){params} :
    {raw} (__k + 1) {call} =
      tagOutcome {ret} (KayoProg.run {body} ({raw} __k)) :=
  KayoProg.run_map_ret {body} ({raw} __k) {ret}"
            ),
            Equation::Succ => writeln!(
                out,
                r"
theorem {n}_succ (__k : Nat){params} :
    {worker} (__k + 1){args} = KayoProg.run {body} ({raw} __k) := by
  unfold {worker}
  rw [{n}_raw_succ]
  cases KayoProg.run {body} ({raw} __k) <;> rfl"
            ),
            Equation::Dispatch => writeln!(
                out,
                r"
theorem {n}_dispatch (__k : Nat){params} :
    {raw} __k {call} = tagOutcome {ret} ({worker} __k{args}) := by
  cases __k with
  | zero => rfl
  | succ k => rw [{n}_raw_succ, {n}_succ]"
            ),
            Equation::ReturnTag => writeln!(
                out,
                r"
theorem {n}_return_tag (__k : Nat){params} (__out : {tag}Out)
    (__h : {raw} __k {call} = .ok __out) :
    ∃ __v : {ty}, __out = .ret_{n} __v ∧ {worker} __k{args} = .ok __v := by
  rw [{n}_dispatch] at __h
  cases __r : {worker} __k{args} <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩"
            ),
            Equation::RequestEval => writeln!(
                out,
                r"
theorem {n}_request_eval {{ε : Type}} (__k : Nat){params} :
    KayoProg.eval (__kayo_req_{n} (ε := ε){args}) ({raw} __k) =
      match {worker} __k{args} with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_{n} KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, {n}_dispatch]
  cases {worker} __k{args} <;> rfl"
            ),
            Equation::RequestRun => writeln!(
                out,
                r"
theorem {n}_request_run (__k : Nat){params} :
    KayoProg.run (__kayo_req_{n} (ε := Empty){args}) ({raw} __k) = {worker} __k{args} := by
  unfold KayoProg.run
  rw [{n}_request_eval]
  cases {worker} __k{args} <;> rfl"
            ),
        };
    }
}

const PATTERN_EQNS: &str = r"
theorem vals_eq_U256Val_Int (k : Nat) (a : KayoU256) (w : KWidth) (n : Int) :
    __kayo_fn_vals_eq_fuel (k + 1) (.U256Val a) (.Int w n) =
      .ok (if n ≥ 0 then Int.ofNat a.val == n else false) := by
  rw [vals_eq_succ]
  simp only [__kayo_body_vals_eq, decide_eq_true_eq]
  split <;> rfl

theorem vals_eq_Int_U256Val (k : Nat) (a : KayoU256) (w : KWidth) (n : Int) :
    __kayo_fn_vals_eq_fuel (k + 1) (.Int w n) (.U256Val a) =
      .ok (if n ≥ 0 then n == Int.ofNat a.val else false) := by
  rw [vals_eq_succ]
  simp only [__kayo_body_vals_eq, decide_eq_true_eq]
  split <;> rfl

theorem match_pat_Wild (k : Nat) (v : KVal) (env : KayoMap String KVal) :
    __kayo_fn_match_pat_fuel (k + 1) .Wild v env = .ok (some env) := by
  rw [match_pat_succ]
  rfl

theorem match_pat_Var_fresh (k : Nat) (x : String) (v : KVal) (env : KayoMap String KVal)
    (fresh : env.get x = none) :
    __kayo_fn_match_pat_fuel (k + 1) (.Var x) v env = .ok (some (env.insert x v)) := by
  rw [match_pat_succ]
  simp only [__kayo_body_match_pat, fresh]
  rfl

theorem match_pat_Var_bound (k : Nat) (x : String) (v old : KVal) (env : KayoMap String KVal)
    (bound : env.get x = some old) :
    __kayo_fn_match_pat_fuel (k + 1) (.Var x) v env =
      (do let same ← __kayo_fn_vals_eq old v; pure (if same then some env else none)) := by
  rw [match_pat_succ]
  simp only [__kayo_body_match_pat, bound]
  cases __kayo_fn_vals_eq old v with
  | ok b => cases b <;> rfl
  | _ => rfl

theorem match_pat_Tuple (k : Nat) (p : KPat) (ps : KPatList) (v : KVal)
    (env : KayoMap String KVal) :
    __kayo_fn_match_pat_fuel (k + 1) (.Tuple p ps) v env =
      __kayo_fn_match_tuple_pat_fuel k (p :: __kayo_fn_pat_list_vec ps) v env := by
  rw [match_pat_succ]
  simp only [__kayo_body_match_pat, List.cons_append, List.nil_append, KayoBody.finish,
    KayoProg.run_finish, match_tuple_pat_request_eval]
  cases __kayo_fn_match_tuple_pat_fuel k (p :: __kayo_fn_pat_list_vec ps) v env <;> rfl

theorem match_tuple_pat_single (k : Nat) (p : KPat) (v : KVal) (env : KayoMap String KVal) :
    __kayo_fn_match_tuple_pat_fuel (k + 1) [p] v env = __kayo_fn_match_pat_fuel k p v env := by
  rw [match_tuple_pat_succ]
  simp only [__kayo_body_match_tuple_pat, KayoBody.finish, KayoProg.run_finish, match_pat_request_eval]
  cases __kayo_fn_match_pat_fuel k p v env <;> rfl

theorem match_tuple_pat_pair (k : Nat) (p q : KPat) (a b : KVal) (env : KayoMap String KVal) :
    __kayo_fn_match_tuple_pat_fuel (k + 1) [p, q] (.Tuple a b) env =
      (do match ← __kayo_fn_match_pat_fuel k p a env with
          | none => pure none
          | some e => __kayo_fn_match_tuple_pat_fuel k [q] b e) := by
  rw [match_tuple_pat_succ]
  simp only [__kayo_body_match_tuple_pat, KayoBody.finish, KayoProg.run_finish,
    KayoProg.eval_bind_op, match_pat_request_eval]
  cases __kayo_fn_match_pat_fuel k p a env with
  | ok opt =>
    cases opt with
    | none => rfl
    | some e =>
      simp only [KayoBody.opt, KayoProg.eval_opt, match_tuple_pat_request_eval, Bind.bind, Outcome.bind]
      cases __kayo_fn_match_tuple_pat_fuel k [q] b e <;> rfl
  | _ => rfl
";

const EVAL_EQNS: &str = r#"
theorem eval_expr_step (k : Nat) (e : KExpr) (w : EvalWorld) (env : KayoMap String KVal) :
    __kayo_fn_eval_expr_fuel (k + 1) e w env =
      (do let v ← __kayo_fn_eval_expr_eff_fuel k e w env KayoMap.empty; pure v.1) := by
  rw [eval_expr_succ]
  simp only [__kayo_body_eval_expr, KayoProg.run_bind, eval_expr_eff_request_run]
  cases __kayo_fn_eval_expr_eff_fuel k e w env KayoMap.empty <;> rfl

theorem eval_expr_eff_Unit (k : Nat) (w : EvalWorld) (env effs : KayoMap String KVal) :
    __kayo_fn_eval_expr_eff_fuel (k + 1) .Unit w env effs = .ok (.Ok .Unit, effs) := by
  rw [eval_expr_eff_succ]
  rfl

theorem eval_expr_eff_Block (k : Nat) (b : KBlock) (w : EvalWorld) (env effs : KayoMap String KVal) :
    __kayo_fn_eval_expr_eff_fuel (k + 1) (.Block b) w env effs =
      __kayo_fn_eval_block_eff_fuel k b w env effs := by
  rw [eval_expr_eff_succ]
  exact eval_block_eff_request_run k b w env effs

theorem eval_expr_eff_HexLit (k : Nat) (h : String) (w : EvalWorld) (env effs : KayoMap String KVal) :
    __kayo_fn_eval_expr_eff_fuel (k + 1) (.HexLit h) w env effs =
      (do let n ← __kayo_fn_hex_integer h
          pure (.Ok (__kayo_fn_decimal_value n .Int), effs)) := by
  rw [eval_expr_eff_succ]
  simp only [__kayo_body_eval_expr_eff]
  cases __kayo_fn_hex_integer h <;> rfl

theorem eval_match_arms_eff_nil (k : Nat) (v : KVal) (w : EvalWorld) (env effs : KayoMap String KVal) :
    __kayo_fn_eval_match_arms_eff_fuel (k + 1) [] v w env effs =
      .ok (.Refused "non-exhaustive-match", effs) := by
  rw [eval_match_arms_eff_succ]
  rfl

theorem eval_match_arms_eff_miss (k : Nat) (p : KPat) (wh : Option KBlock)
    (rhs : KExpr) (rest : List KMatchArm) (v : KVal) (w : EvalWorld) (env effs : KayoMap String KVal)
    (regular : __kayo_fn_is_temporal_pat p = none)
    (miss : __kayo_fn_match_pat p v KayoMap.empty = .ok none) :
    __kayo_fn_eval_match_arms_eff_fuel (k + 1) (.Arm p wh rhs :: rest) v w env effs =
      __kayo_fn_eval_match_arms_eff_fuel k rest v w env effs := by
  rw [eval_match_arms_eff_succ]
  simp only [__kayo_body_eval_match_arms_eff, regular, miss, KayoProg.run_bind,
    KayoBody.lift, KayoProg.run_lift, eval_match_arms_eff_request_run]
"#;

const MACHINE_EQNS: &str = r"
theorem ordinary_dispatcher_budget : defaultFuel = 4096 := by decide
theorem machine_dispatcher_budget : irMachineDispatcherFuel = 10001 := by decide
theorem machine_step_limit : __kayo_fn_machine_steps_limit = 200000 := rfl

theorem machine_zero_dispatcher (m : CoreMachine) (remaining : Int) (tr : List CoreStep)
    (s : CoreStep) (w : World) :
    __kayo_fn_run_machine_loop_fuel 0 m remaining tr s w = .timeout :=
  run_machine_loop_zero m remaining tr s w

theorem machine_zero_counter (k : Nat) (m : CoreMachine) (tr : List CoreStep) (s : CoreStep) (w : World)
    {next : CoreStep} (ht : __kayo_fn_is_terminal_state m s.cur_state = .ok false)
    (hf : __kayo_fn_try_auto_rules m m.rules s w = .ok (.Fired next)) :
    __kayo_fn_run_machine_loop_fuel (k + 1) m 0 tr s w =
      .ok (.error __kayo_fn_incomplete_fuel_exhausted) := by
  rw [run_machine_loop_succ]
  simp only [__kayo_body_run_machine_loop, ht, hf, KayoProg.run_bind, KayoProg.run_kLift,
    KayoBody.lift, KayoProg.run_lift, Bool.false_eq_true, ↓reduceIte]
  rfl

def AlwaysFires (m : CoreMachine) (w : World) : Prop :=
  ∀ s : CoreStep, __kayo_fn_is_terminal_state m s.cur_state = .ok false ∧
    ∃ next, __kayo_fn_try_auto_rules m m.rules s w = .ok (.Fired next)

theorem machine_firing_step (m : CoreMachine) (w : World) (fires : AlwaysFires m w)
    (n k : Nat) (tr : List CoreStep) (s : CoreStep) :
    ∃ next, __kayo_fn_run_machine_loop_fuel (k + 1) m (Int.ofNat (n + 1)) tr s w =
      __kayo_fn_run_machine_loop_fuel k m (Int.ofNat n) (tr ++ [next]) next w := by
  obtain ⟨ht, next, hf⟩ := fires s
  refine ⟨next, ?_⟩
  rw [run_machine_loop_succ]
  have sub : KayoInt.kSub (Int.ofNat (n + 1)) 1 = .ok (Int.ofNat n) := by
    change KayoRes.ok (Int.ofNat (n + 1) - 1) = _
    congr 1
    change ((n : Int) + 1) - 1 = (n : Int)
    omega
  have pos : ¬ Int.ofNat (n + 1) ≤ 0 := by
    change ¬ (n : Int) + 1 ≤ 0
    omega
  simp only [__kayo_body_run_machine_loop, decide_eq_true_eq, pos, ht, hf, sub,
    KayoProg.run_bind, KayoProg.run_kLift, KayoBody.lift, KayoProg.run_lift,
    Bool.false_eq_true, ↓reduceIte, run_machine_loop_request_run]

theorem machine_limit_exact (m : CoreMachine) (w : World) (fires : AlwaysFires m w)
    (n : Nat) (tr : List CoreStep) (s : CoreStep) :
    __kayo_fn_run_machine_loop_fuel (n + 1) m (Int.ofNat n) tr s w =
      .ok (.error __kayo_fn_incomplete_fuel_exhausted) := by
  induction n generalizing tr s with
  | zero =>
    obtain ⟨ht, next, hf⟩ := fires s
    exact machine_zero_counter 0 m tr s w ht hf
  | succ n ih =>
    obtain ⟨next, h⟩ := machine_firing_step m w fires n (n + 1) tr s
    exact h.trans (ih _ _)

theorem machine_limit_one_short (m : CoreMachine) (w : World) (fires : AlwaysFires m w)
    (n : Nat) (tr : List CoreStep) (s : CoreStep) :
    __kayo_fn_run_machine_loop_fuel n m (Int.ofNat n) tr s w = .timeout := by
  induction n generalizing tr s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨next, h⟩ := machine_firing_step m w fires n n tr s
    exact h.trans (ih _ _)
";

#[cfg(test)]
mod tests {
    use super::TypeCtx;
    use crate::lang::core_ir::DeclNamespace as Ns;

    fn write_ir_consumer_workspace(
        root: &std::path::Path,
        dep_pkg: &str,
        dep_ident: &str,
        consumer_pkg: &str,
    ) -> (std::path::PathBuf, std::path::PathBuf) {
        let dep = root.join(dep_pkg);
        let app = root.join(consumer_pkg);
        std::fs::create_dir_all(&dep).expect("mkdir dep");
        std::fs::create_dir_all(&app).expect("mkdir app");
        std::fs::write(
            dep.join("kayo.toml"),
            format!("[package]\nname = \"{dep_pkg}\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n"),
        )
        .expect("dep manifest");
        std::fs::write(dep.join("core_ast.kayo"), "pub struct CoreMachine { x: Int }\n")
            .expect("core_ast");
        std::fs::write(
            dep.join("eval_full.kayo"),
            r"import core_ast::{CoreMachine};
pub partial fn run_machine_loop(m: CoreMachine, n: Int) -> Int {
    if n <= 0 { 0 } else { run_machine_loop(m, n - 1) }
}
pub fn run_core_machine(m: CoreMachine, n: Int) -> Int { run_machine_loop(m, n) }
",
        )
        .expect("eval_full");
        std::fs::write(
            dep.join("main.kayo"),
            "import eval_full::{run_core_machine};\npub fn ok() -> Int { 0 }\n",
        )
        .expect("dep main");
        std::fs::write(
            app.join("kayo.toml"),
            format!(
                "[package]\nname = \"{consumer_pkg}\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n\n[dependencies]\n{dep_pkg} = {{ path = \"../{dep_pkg}\" }}\n"
            ),
        )
        .expect("app manifest");
        std::fs::write(
            app.join("main.kayo"),
            format!(
                "import {dep_ident}::core_ast::{{CoreMachine}};\nimport {dep_ident}::eval_full::{{run_core_machine}};\npub fn entry(m: CoreMachine) -> Int {{ run_core_machine(m, 1) }}\n"
            ),
        )
        .expect("app main");
        (dep.join("main.kayo"), app.join("main.kayo"))
    }

    #[test]
    fn ir_machine_matches_qualified_cross_package_module_ids() {
        let dir = tempfile::tempdir().expect("tempdir");
        let (dep_main, app_main) =
            write_ir_consumer_workspace(dir.path(), "kayo-lang-ir", "kayo_lang_ir", "consumer");

        let (_, dep_core) = crate::lang::load_and_elaborate_with_overrides(
            &dep_main,
            &std::collections::BTreeMap::new(),
        )
        .expect("elaborate dep");
        assert_eq!(
            dep_core
                .decl_modules
                .get(Ns::Value, "run_core_machine")
                .map(String::as_str),
            Some("eval_full")
        );
        assert!(TypeCtx::from_core(&dep_core).ir_machine);

        let (_, app_core) = crate::lang::load_and_elaborate_with_overrides(
            &app_main,
            &std::collections::BTreeMap::new(),
        )
        .expect("elaborate app");
        assert_eq!(
            app_core
                .decl_modules
                .get(Ns::Value, "run_core_machine")
                .map(String::as_str),
            Some("kayo_lang_ir::eval_full")
        );
        assert_eq!(
            app_core
                .decl_modules
                .get(Ns::Type, "CoreMachine")
                .map(String::as_str),
            Some("kayo_lang_ir::core_ast")
        );
        assert!(TypeCtx::from_core(&app_core).ir_machine);

        let (_, uapp_main) =
            write_ir_consumer_workspace(dir.path(), "other-pkg", "other_pkg", "uconsumer");
        let (_, uapp_core) = crate::lang::load_and_elaborate_with_overrides(
            &uapp_main,
            &std::collections::BTreeMap::new(),
        )
        .expect("elaborate uapp");
        assert!(
            !TypeCtx::from_core(&uapp_core).ir_machine,
            "unrelated package must not match kayo-lang-ir ir_machine"
        );
    }

    #[test]
    fn kayo_lang_spec_cross_package_kprogram_emits_pattern_eqns() {
        let manifest_path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../semantics/kayo-lang/spec/kayo.toml");
        let manifest = std::fs::read_to_string(&manifest_path).expect("read kayo-lang manifest");
        assert!(
            manifest.contains("name = \"kayo-lang-spec\""),
            "manifest package name changed; update kayo_lang_spec check in functions.rs"
        );

        let dir = tempfile::tempdir().expect("tempdir");
        let lang = dir.path().join("lang");
        let app = dir.path().join("app");
        std::fs::create_dir_all(&lang).expect("mkdir lang");
        std::fs::create_dir_all(&app).expect("mkdir app");
        std::fs::write(
            lang.join("kayo.toml"),
            "[package]\nname = \"kayo-lang-spec\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n",
        )
        .expect("lang manifest");
        std::fs::write(lang.join("ast.kayo"), "pub struct KProgram { x: Int }\n").expect("ast");
        std::fs::write(
            lang.join("eval.kayo"),
            "import ast::{KProgram};\npub partial fn vals_eq(n: Int) -> Int { vals_eq(n) }\npub partial fn match_tuple_pat(n: Int) -> Int { match_tuple_pat(n) }\npub partial fn match_pat(p: KProgram, n: Int) -> Int { if n <= 0 { p.x } else { match_pat(p, n - 1) } }\n",
        )
        .expect("eval");
        std::fs::write(
            lang.join("main.kayo"),
            "import eval::{match_pat};\npub fn ok() -> Int { 0 }\n",
        )
        .expect("lang main");
        std::fs::write(
            app.join("kayo.toml"),
            "[package]\nname = \"consumer\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n\n[dependencies]\nkayo-lang-spec = { path = \"../lang\" }\n",
        )
        .expect("app manifest");
        std::fs::write(
            app.join("main.kayo"),
            "import kayo_lang_spec::ast::{KProgram};\nimport kayo_lang_spec::eval::{match_pat};\npub fn entry(p: KProgram) -> Int { match_pat(p, 1) }\n",
        )
        .expect("app main");

        let (_, app_core) = crate::lang::load_and_elaborate_with_overrides(
            &app.join("main.kayo"),
            &std::collections::BTreeMap::new(),
        )
        .expect("elaborate consumer");
        assert_eq!(
            app_core.decl_modules.get(Ns::Type, "KProgram").map(String::as_str),
            Some("kayo_lang_spec::ast")
        );
        let prelude_path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../lean/kayo-prelude");
        let emitted = super::super::LeanBackend::emit_modular(&app_core, &prelude_path)
            .expect("emit modular");
        assert!(
            emitted
                .files
                .iter()
                .any(|f| f.contents.contains("theorem match_pat_Wild")),
            "consumer of kayo-lang-spec must receive PATTERN_EQNS"
        );
    }
}
