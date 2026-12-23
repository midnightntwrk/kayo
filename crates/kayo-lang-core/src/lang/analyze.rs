#![forbid(unsafe_code)]
//! Shared static analyses over [`CoreProgram`]: transitive function effects, 4-tier SCC recursion
//! classification, and per-module content digests for modular incremental Lean 4 codegen.

use crate::lang::core_ir::DeclNamespace as Ns;
use crate::lang::core_ir::{BinOp, Expr, FieldPat, FnDecl, Pat, TypeExpr, UnOp};
use crate::lang::core_ir::{BitField, QueryClause, StatePat};
use crate::lang::core_ir::{BuiltinOp as B, IntWidth as W};
use crate::lang::core_ir::{CoreProgramData, FnEffects, RecursionClass};
use std::collections::{BTreeMap, BTreeSet};

/// Populate `fn_effects`, `fn_recursion`, and per-module BLAKE3 digests on `core`.
pub fn analyze_core_program(core: &mut CoreProgramData) {
    let table = crate::lang::core_hash::compute_digest_table(core);
    analyze_core_program_with_table(core, &table);
}

pub(crate) fn compute_effects_and_recursion(
    core: &CoreProgramData,
) -> (
    BTreeMap<String, FnEffects>,
    BTreeMap<String, RecursionClass>,
) {
    let hook_names: BTreeSet<&str> = core.hooks.iter().map(|h| h.name.as_str()).collect();
    let fn_names: BTreeSet<&str> = core.fns.iter().map(|f| f.name.as_str()).collect();
    let fn_map: BTreeMap<&str, &FnDecl> = core.fns.iter().map(|f| (f.name.as_str(), f)).collect();
    let enum_names: BTreeSet<&str> = core.enums.iter().map(|e| e.name.as_str()).collect();

    let call_graph = build_call_graph(core, &fn_names);
    let fn_effects = compute_fn_effects(core, &hook_names, &call_graph);
    let fn_recursion = classify_fn_recursion(core, &fn_map, &enum_names, &call_graph);
    (fn_effects, fn_recursion)
}

pub(crate) fn analyze_core_program_with_table(
    core: &mut CoreProgramData,
    table: &crate::lang::core_hash::CoreDigestTable,
) {
    let (fn_effects, fn_recursion) = compute_effects_and_recursion(core);
    core.fn_effects = fn_effects;
    core.fn_recursion = fn_recursion;
    compute_module_digests_with_table(core, table);
}

#[doc(hidden)]
pub fn world2_order(core: &CoreProgramData) -> Result<Vec<String>, super::LangError> {
    use super::core_ir::LawBody;

    let mut nodes: Vec<_> = core.queries.iter().map(|q| q.name.clone()).collect();
    nodes.sort_unstable();
    nodes.extend(core.laws.iter().map(|l| l.name.clone()));
    let names = nodes.iter().map(String::as_str).collect();
    let mut graph = BTreeMap::new();
    let mut spans = BTreeMap::new();
    for (name, body, span) in core
        .queries
        .iter()
        .map(|q| (&q.name, &q.body, super::Span::default()))
        .chain(core.laws.iter().map(|l| {
            let body = match &l.body {
                LawBody::Expr(body)
                | LawBody::ForallVal { body, .. }
                | LawBody::Steps { body, .. }
                | LawBody::Runs { body, .. } => body,
            };
            (&l.name, body, super::Span::default())
        }))
    {
        let mut calls = BTreeSet::new();
        collect_callees(body, &names, &mut calls);
        graph.insert(name.clone(), calls);
        spans.insert(name, span);
    }
    let mut order = Vec::new();
    for group in tarjan_scc(&nodes, &graph) {
        let first = &group[0];
        if group.len() > 1 || graph[first].contains(first) {
            return Err(super::LangError::refusal(
                "world2-cycle",
                spans[first],
                format!(
                    "recursive query or law dependency involving {}",
                    group.join(", ")
                ),
            ));
        }
        order.extend(group);
    }
    Ok(order)
}

pub(crate) fn build_call_graph(
    core: &CoreProgramData,
    fn_names: &BTreeSet<&str>,
) -> BTreeMap<String, BTreeSet<String>> {
    let mut graph = BTreeMap::new();
    for f in &core.fns {
        let mut callees = BTreeSet::new();
        if let Some(req) = &f.requires {
            collect_callees(req, fn_names, &mut callees);
        }
        if let Some(dec) = &f.decreases {
            collect_callees(dec, fn_names, &mut callees);
        }
        collect_callees(&f.body, fn_names, &mut callees);
        graph.insert(f.name.clone(), callees);
    }
    graph
}

fn collect_callees(expr: &Expr, fn_names: &BTreeSet<&str>, out: &mut BTreeSet<String>) {
    if let Expr::Call { callee, .. } = expr
        && fn_names.contains(callee.as_str())
    {
        out.insert(callee.clone());
    }
    super::core_ir::for_each_child(expr, &mut |child| collect_callees(child, fn_names, out));
}

fn compute_fn_effects(
    core: &CoreProgramData,
    hook_names: &BTreeSet<&str>,
    call_graph: &BTreeMap<String, BTreeSet<String>>,
) -> BTreeMap<String, FnEffects> {
    let mut effects: BTreeMap<String, FnEffects> = BTreeMap::new();
    let variants = core
        .enums
        .iter()
        .map(|e| (e.name.as_str(), e.variants.len()))
        .collect();
    for f in &core.fns {
        let mut ef = FnEffects::default();
        if f.requires.is_some() {
            ef.may_refuse = true;
            ef.refusal_codes.insert("fn-requires-failed".to_owned());
        }
        for expr in f.requires.iter().chain(&f.decreases).chain([&f.body]) {
            scan_direct_effects(expr, hook_names, &variants, &mut ef);
        }
        effects.insert(f.name.clone(), ef);
    }

    // Transitive fixpoint over the call graph (monotone over finite sets/booleans).
    loop {
        let mut changed = false;
        let snapshot = effects.clone();
        for (fname, callees) in call_graph {
            let Some(ef) = effects.get_mut(fname) else {
                continue;
            };
            for callee in callees {
                if let Some(cef) = snapshot.get(callee) {
                    if cef.may_refuse && !ef.may_refuse {
                        ef.may_refuse = true;
                        changed = true;
                    }
                    if cef.uses_hooks && !ef.uses_hooks {
                        ef.uses_hooks = true;
                        changed = true;
                    }
                    for code in &cef.refusal_codes {
                        if ef.refusal_codes.insert(code.clone()) {
                            changed = true;
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    effects
}

fn field_pat_is_irrefutable_simple(fp: &FieldPat) -> bool {
    match fp {
        FieldPat::Named(_, p) => pat_is_irrefutable_simple(p),
        FieldPat::Shorthand(_) | FieldPat::Rest => true,
    }
}

fn pat_is_irrefutable_simple(pat: &Pat) -> bool {
    match pat {
        Pat::Wild | Pat::Bind(_) => true,
        Pat::Tuple(a, b) => pat_is_irrefutable_simple(a) && pat_is_irrefutable_simple(b),
        Pat::At(_, p) => pat_is_irrefutable_simple(p),
        Pat::Struct { fields, .. } => fields.iter().all(field_pat_is_irrefutable_simple),
        _ => false,
    }
}

fn match_has_catchall(arms: &[(Pat, Expr)], enum_variants: &BTreeMap<&str, usize>) -> bool {
    if arms.iter().any(|(p, _)| pat_is_irrefutable_simple(p)) {
        return true;
    }
    // Check simple exhaustive top-level enum/bool/Option/Result with irrefutable payloads
    let mut covered_bool = (false, false);
    let mut covered_opt = (false, false);
    let mut covered_res = (false, false);
    let mut enum_seen: Option<&str> = None;
    let mut covered_enum: BTreeSet<&str> = BTreeSet::new();
    let mut pure_enum = true;
    for (p, _) in arms {
        match p {
            Pat::Bool(true) => covered_bool.0 = true,
            Pat::Bool(false) => covered_bool.1 = true,
            Pat::Some(inner) if pat_is_irrefutable_simple(inner) => covered_opt.0 = true,
            Pat::None => covered_opt.1 = true,
            Pat::Ok(inner) if pat_is_irrefutable_simple(inner) => covered_res.0 = true,
            Pat::Err(inner) if pat_is_irrefutable_simple(inner) => covered_res.1 = true,
            Pat::Ctor {
                enum_name,
                variant,
                args,
                ..
            } if args.iter().all(pat_is_irrefutable_simple) => {
                match enum_seen {
                    None => enum_seen = Some(enum_name.as_str()),
                    Some(prev) if prev != enum_name => pure_enum = false,
                    _ => {}
                }
                covered_enum.insert(variant.as_str());
            }
            Pat::CtorStruct {
                enum_name,
                variant,
                fields,
                ..
            } if fields.iter().all(field_pat_is_irrefutable_simple) => {
                match enum_seen {
                    None => enum_seen = Some(enum_name.as_str()),
                    Some(prev) if prev != enum_name => pure_enum = false,
                    _ => {}
                }
                covered_enum.insert(variant.as_str());
            }
            _ => pure_enum = false,
        }
    }
    if covered_bool == (true, true) || covered_opt == (true, true) || covered_res == (true, true) {
        return true;
    }
    if pure_enum
        && let Some(en) = enum_seen
        && let Some(&total) = enum_variants.get(en)
        && covered_enum.len() >= total
    {
        return true;
    }
    false
}

fn scan_direct_effects(
    expr: &Expr,
    hook_names: &BTreeSet<&str>,
    variants: &BTreeMap<&str, usize>,
    ef: &mut FnEffects,
) {
    use super::core_ir::{BinaryMode, CoreTy, TryKind};
    let mut refuse = |code: &str| {
        ef.may_refuse = true;
        ef.refusal_codes.insert(code.to_owned());
    };
    match expr {
        Expr::Field { field, .. } if matches!(field.as_str(), "first" | "last") => {
            refuse("empty-trace");
        }
        Expr::Try(_, TryKind::Option, _) => ef.propagates_opt = true,
        Expr::Try(_, TryKind::Result, _) => ef.propagates_err = true,
        Expr::Unconstrained(_) => refuse("unconstrained"),
        Expr::Assert { .. } => refuse("assertion-failed"),
        Expr::Unary {
            op: UnOp::Neg,
            result_ty,
            ..
        } if !matches!(result_ty, CoreTy::Int(W::Int)) => {
            refuse("int-underflow");
            if matches!(result_ty, CoreTy::Int(W::I64)) {
                refuse("int-overflow");
            }
        }
        Expr::Binary {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul,
            mode: BinaryMode::Numeric(w),
            ..
        } if *w != W::Int => refuse("int-overflow"),
        Expr::Binary {
            op: op @ (BinOp::Div | BinOp::Rem),
            ..
        } => {
            refuse("div-by-zero");
            if *op == BinOp::Div {
                refuse("int-overflow");
            }
        }
        Expr::QualCall { target, .. }
            if let Some(label) = super::resolve::undef_label(target) =>
        {
            refuse(&format!("{}{label}", super::val::UNDEF_REFUSAL_PREFIX));
        }
        Expr::QualCall { ns, builtin, .. } => {
            ef.uses_hooks |= hook_names.contains(ns.as_str());
            if matches!(builtin, Some(B::IntTruncDiv(_) | B::IntTruncRem(_))) {
                refuse("div-by-zero");
                if matches!(builtin, Some(B::IntTruncDiv(W::I64 | W::Int))) {
                    refuse("int-overflow");
                }
            }
            match builtin {
                Some(B::IntDivS(_)) => {
                    refuse("div-by-zero");
                    refuse("signed-div-overflow");
                }
                Some(B::IntRemS(_)) => refuse("div-by-zero"),
                Some(B::IntSext(_)) => refuse("sext-zero-width"),
                _ => {}
            }
        }
        Expr::Let { pat, .. } if !pat_is_irrefutable_simple(pat) => refuse("let-pattern-mismatch"),
        Expr::Match { arms, .. } if !match_has_catchall(arms, variants) => {
            refuse("non-exhaustive-match");
        }
        Expr::MachineInit { .. } | Expr::MethodCall { .. } => ef.may_refuse = true,
        Expr::MachineRun { .. } => {
            ef.may_refuse = true;
            ef.uses_hooks = true;
        }
        _ => {}
    }
    super::core_ir::for_each_child(expr, &mut |child| {
        scan_direct_effects(child, hook_names, variants, ef);
    });
}

fn classify_fn_recursion(
    core: &CoreProgramData,
    fn_map: &BTreeMap<&str, &FnDecl>,
    enum_names: &BTreeSet<&str>,
    call_graph: &BTreeMap<String, BTreeSet<String>>,
) -> BTreeMap<String, RecursionClass> {
    let nodes: Vec<String> = core.fns.iter().map(|f| f.name.clone()).collect();
    let sccs = tarjan_scc(&nodes, call_graph);
    let mut out = BTreeMap::new();

    let struct_names: BTreeSet<&str> = core.structs.iter().map(|s| s.name.as_str()).collect();
    let mut inductive_names = enum_names.clone();
    inductive_names.extend(struct_names);

    for scc in sccs {
        if scc.len() == 1 {
            let name = &scc[0];
            let Some(&f) = fn_map.get(name.as_str()) else {
                continue;
            };
            let self_rec = call_graph.get(name).is_some_and(|cs| cs.contains(name));
            let cls = if f.is_partial {
                RecursionClass::DeclaredPartial
            } else if !self_rec {
                RecursionClass::NonRec
            } else if f.decreases.is_some() {
                RecursionClass::Measure
            } else if let Some((idx, pname)) = find_structural_param(f, &inductive_names) {
                RecursionClass::Structural {
                    param_index: idx,
                    param_name: pname,
                }
            } else {
                RecursionClass::Divergent
            };
            out.insert(name.clone(), cls);
        } else {
            let mutual_structural = find_scc_structural_params(&scc, fn_map, &inductive_names);
            for name in scc {
                let Some(&f) = fn_map.get(name.as_str()) else {
                    continue;
                };
                let cls = if f.is_partial {
                    RecursionClass::DeclaredPartial
                } else if f.decreases.is_some() {
                    RecursionClass::Measure
                } else if let Some((idx, pname)) = mutual_structural.get(&name) {
                    RecursionClass::Structural {
                        param_index: *idx,
                        param_name: pname.clone(),
                    }
                } else {
                    RecursionClass::Divergent
                };
                out.insert(name, cls);
            }
        }
    }
    out
}

fn is_structural_type(ty: &TypeExpr, inductive_names: &BTreeSet<&str>) -> bool {
    match ty {
        TypeExpr::List(_) | TypeExpr::Option(_) | TypeExpr::Result(_, _) | TypeExpr::Tuple(..) => {
            true
        }
        TypeExpr::Named(n, _) => inductive_names.contains(n.as_str()),
        _ => false,
    }
}

fn find_structural_param(f: &FnDecl, inductive_names: &BTreeSet<&str>) -> Option<(usize, String)> {
    for (idx, param) in f.params.iter().enumerate() {
        if !is_structural_type(&param.ty, inductive_names) {
            continue;
        }
        let mut scc_params = BTreeMap::new();
        scc_params.insert(f.name.as_str(), idx);
        let mut saw_call = false;
        let ok = check_structural_calls(
            &f.body,
            &scc_params,
            param.id,
            &StrictSet::new(),
            &mut saw_call,
        );
        if ok && saw_call {
            return Some((idx, param.name.clone()));
        }
    }
    None
}

fn find_scc_structural_params(
    scc: &[String],
    fn_map: &BTreeMap<&str, &FnDecl>,
    inductive_names: &BTreeSet<&str>,
) -> BTreeMap<String, (usize, String)> {
    // Candidate inductive parameter indices per function in the SCC.
    let mut candidates: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for name in scc {
        let Some(&f) = fn_map.get(name.as_str()) else {
            return BTreeMap::new();
        };
        if f.is_partial || f.decreases.is_some() {
            continue;
        }
        let idxs: Vec<usize> = f
            .params
            .iter()
            .enumerate()
            .filter(|(_, p)| is_structural_type(&p.ty, inductive_names))
            .map(|(i, _)| i)
            .collect();
        if idxs.is_empty() {
            return BTreeMap::new();
        }
        candidates.insert(name.as_str(), idxs);
    }

    // Iteratively prune any parameter index `idx` of `f` if `f`'s body makes an SCC call
    // `g(args)` where NO remaining candidate index of `g` receives a strict subterm of `f.params[idx]`.
    // For single-candidate-per-fn verification we then verify the chosen tuple directly.
    let mut changed = true;
    while changed {
        changed = false;
        let snapshot = candidates.clone();
        for (&fname, idxs) in &mut candidates {
            let f = fn_map[fname];
            let before = idxs.len();
            idxs.retain(|&idx| {
                check_scc_calls_any(&f.body, &snapshot, f.params[idx].id, &StrictSet::new())
            });
            if idxs.is_empty() {
                return BTreeMap::new();
            }
            if idxs.len() != before {
                changed = true;
            }
        }
    }

    // Pick the first surviving candidate for each function and verify the exact assignment.
    let scc_params: BTreeMap<&str, usize> = candidates
        .iter()
        .map(|(&name, idxs)| (name, idxs[0]))
        .collect();
    let mut chosen = BTreeMap::new();
    for (&name, &idx) in &scc_params {
        let f = fn_map[name];
        let param = &f.params[idx];
        let mut saw_call = false;
        if !check_structural_calls(
            &f.body,
            &scc_params,
            param.id,
            &StrictSet::new(),
            &mut saw_call,
        ) {
            return BTreeMap::new();
        }
        chosen.insert(name.to_owned(), (idx, param.name.clone()));
    }
    chosen
}

/// Binder identities ([`VarId::id`](crate::lang::core_ir::VarId)) known to denote strict
/// subterms of the decreasing parameter. Termination decisions never read `name_hint`.
type StrictSet = BTreeSet<u32>;

fn check_scc_calls_any(
    expr: &Expr,
    candidates: &BTreeMap<&str, Vec<usize>>,
    param: u32,
    strict: &StrictSet,
) -> bool {
    let mut on_call = |callee: &str, args: &[Expr], scope: &StrictSet| {
        candidates.get(callee).is_none_or(|target_idxs| {
            target_idxs.iter().any(|&ti| {
                args.get(ti)
                    .is_some_and(|a| is_strict_subterm_expr(a, param, scope))
            })
        })
    };
    walk_structural(expr, param, strict, &mut on_call)
}

fn check_structural_calls(
    expr: &Expr,
    scc_params: &BTreeMap<&str, usize>,
    param: u32,
    strict: &StrictSet,
    saw_call: &mut bool,
) -> bool {
    let mut on_call = |callee: &str, args: &[Expr], scope: &StrictSet| {
        let Some(&target_idx) = scc_params.get(callee) else {
            return true;
        };
        *saw_call = true;
        args.get(target_idx)
            .is_some_and(|a| is_strict_subterm_expr(a, param, scope))
    };
    walk_structural(expr, param, strict, &mut on_call)
}

/// Walk `expr`, threading the strict-subterm set through every binder, and consult `on_call`
/// at each plain call with the set in scope at that call.
#[expect(clippy::too_many_lines, reason = "exhaustive Expr AST walk threading VarId-keyed strict-subterm sets")]
fn walk_structural<F>(expr: &Expr, param: u32, strict: &StrictSet, on_call: &mut F) -> bool
where
    F: FnMut(&str, &[Expr], &StrictSet) -> bool,
{
    match expr {
        Expr::Call { callee, args, .. } => {
            if !on_call(callee, args, strict) {
                return false;
            }
            for a in args {
                if !walk_structural(a, param, strict, on_call) {
                    return false;
                }
            }
            true
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            if !walk_structural(scrutinee, param, strict, on_call) {
                return false;
            }
            let matching_target = is_target_var(scrutinee, param, strict)
                || is_strict_subterm_expr(scrutinee, param, strict);
            for (pat, body) in arms {
                let destructures = matching_target && pat_destructures_strict(pat);
                let Some(arm_sub) = pattern_scope(pat, param, strict, destructures) else {
                    return false;
                };
                if !walk_structural(body, param, &arm_sub, on_call) {
                    return false;
                }
            }
            true
        }
        Expr::Let {
            pat, value, body, ..
        } => {
            if !walk_structural(value, param, strict, on_call) {
                return false;
            }
            let destructures = (is_target_var(value, param, strict) && pat_destructures_strict(pat))
                || is_strict_subterm_expr(value, param, strict);
            let Some(body_sub) = pattern_scope(pat, param, strict, destructures) else {
                return false;
            };
            walk_structural(body, param, &body_sub, on_call)
        }
        Expr::ListFold {
            list,
            init,
            acc_var,
            elem_var,
            body,
            ..
        } => {
            if !walk_structural(list, param, strict, on_call)
                || !walk_structural(init, param, strict, on_call)
            {
                return false;
            }
            if acc_var.id == param || elem_var.id == param {
                return false;
            }
            let mut body_sub = strict.clone();
            body_sub.remove(&acc_var.id);
            body_sub.remove(&elem_var.id);
            if is_target_var(list, param, strict) || is_strict_subterm_expr(list, param, strict) {
                body_sub.insert(elem_var.id);
            }
            walk_structural(body, param, &body_sub, on_call)
        }
        Expr::Quantifier { var, pred, .. } => {
            if var.id == param {
                return false;
            }
            let mut pred_sub = strict.clone();
            pred_sub.remove(&var.id);
            walk_structural(pred, param, &pred_sub, on_call)
        }
        Expr::TemporalMatch {
            trace,
            s1,
            mid,
            s2,
            clauses,
            then_br,
            else_br,
            ..
        } => {
            if !walk_structural(trace, param, strict, on_call) {
                return false;
            }
            let mut inner = strict.clone();
            for v in [s1, mid, s2] {
                if v.id == param {
                    return false;
                }
                inner.remove(&v.id);
            }
            for c in clauses {
                match c {
                    QueryClause::Let(pat, _) => {
                        if drop_binders(pat, param, &mut inner) {
                            return false;
                        }
                    }
                    QueryClause::RequiresForall { var, .. } => {
                        if var.id == param {
                            return false;
                        }
                        inner.remove(&var.id);
                    }
                    QueryClause::Requires(_) => {}
                }
            }
            let clause_exprs = clauses.iter().map(|c| match c {
                QueryClause::Requires(x) | QueryClause::Let(_, x) => x,
                QueryClause::RequiresForall { pred, .. } => pred,
            });
            for x in clause_exprs.chain([then_br.as_ref(), else_br.as_ref()]) {
                if !walk_structural(x, param, &inner, on_call) {
                    return false;
                }
            }
            true
        }
        Expr::MachineRun {
            fields,
            handle_arms,
            hook_binds,
            ..
        } => {
            for (_, x) in fields {
                if !walk_structural(x, param, strict, on_call) {
                    return false;
                }
            }
            for arm in handle_arms {
                let mut arm_sub = strict.clone();
                if drop_state_binders(&arm.state_pat, param, &mut arm_sub) {
                    return false;
                }
                if !walk_structural(&arm.arg, param, &arm_sub, on_call) {
                    return false;
                }
            }
            for hb in hook_binds {
                for a in hb.args.iter().chain(std::iter::once(&hb.result)) {
                    if !walk_structural(a, param, strict, on_call) {
                        return false;
                    }
                }
            }
            true
        }
        _ => {
            let mut ok = true;
            super::core_ir::for_each_child(expr, &mut |child| {
                if ok {
                    ok = walk_structural(child, param, strict, on_call);
                }
            });
            ok
        }
    }
}

#[inline]
fn is_target_var(e: &Expr, param: u32, strict: &StrictSet) -> bool {
    matches!(e, Expr::Var(v, _) if v.id == param || strict.contains(&v.id))
}

/// Strict-subterm set for the scope under `pat`. Every identifier bound by `pat` is dropped
/// first, then the strict subterms introduced by `pat` are added when `destructures` holds.
/// Returns `None` when `pat` rebinds the decreasing parameter itself.
fn pattern_scope(
    pat: &Pat,
    param: u32,
    strict: &StrictSet,
    destructures: bool,
) -> Option<StrictSet> {
    let mut sub = strict.clone();
    if drop_binders(pat, param, &mut sub) {
        return None;
    }
    if destructures {
        collect_strict_subterm_vars(pat, &mut sub);
    }
    Some(sub)
}

/// Remove every identifier bound by `pat` from `set`. Returns `true` when `pat` binds `param`.
fn drop_binders(pat: &Pat, param: u32, set: &mut StrictSet) -> bool {
    let drop_id = |id: u32, set: &mut StrictSet| {
        set.remove(&id);
        id == param
    };
    match pat {
        Pat::Bind(v) => drop_id(v.id, set),
        Pat::At(v, p) => drop_id(v.id, set) | drop_binders(p, param, set),
        Pat::Tuple(a, b) | Pat::Or(a, b) => {
            drop_binders(a, param, set) | drop_binders(b, param, set)
        }
        Pat::Some(p) | Pat::Ok(p) | Pat::Err(p) | Pat::ListSingle(p) => {
            drop_binders(p, param, set)
        }
        Pat::ListCons { head, tail } => {
            drop_binders(head, param, set) | drop_binders(tail, param, set)
        }
        Pat::Ctor { args, .. } => args
            .iter()
            .fold(false, |acc, a| drop_binders(a, param, set) | acc),
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
            drop_field_binders(fields, param, set)
        }
        Pat::Bits(bfs) => bfs.iter().fold(false, |acc, bf| match bf {
            BitField::Var { name, .. } => drop_id(name.id, set) | acc,
            BitField::Lit { .. } => acc,
        }),
        Pat::Wild
        | Pat::EqVar(_)
        | Pat::Int(_)
        | Pat::BigZ(_)
        | Pat::U256(_)
        | Pat::Float(_, _)
        | Pat::Bool(_)
        | Pat::Str(_)
        | Pat::None
        | Pat::ListEmpty => false,
    }
}

fn drop_field_binders(fields: &[FieldPat], param: u32, set: &mut StrictSet) -> bool {
    fields.iter().fold(false, |acc, f| {
        let binds_param = match f {
            FieldPat::Named(_, p) => drop_binders(p, param, set),
            FieldPat::Shorthand(v) => {
                set.remove(&v.id);
                v.id == param
            }
            FieldPat::Rest => false,
        };
        binds_param | acc
    })
}

fn drop_state_binders(sp: &StatePat, param: u32, set: &mut StrictSet) -> bool {
    match sp {
        StatePat::Unit(_) => false,
        StatePat::Tuple(_, ps) => ps
            .iter()
            .fold(false, |acc, p| drop_binders(p, param, set) | acc),
        StatePat::Struct(_, fs) => drop_field_binders(fs, param, set),
    }
}

fn collect_strict_subterm_vars(pat: &Pat, out: &mut StrictSet) {
    match pat {
        Pat::Bind(v) | Pat::EqVar(v) => {
            out.insert(v.id);
        }
        Pat::Tuple(a, b) => {
            collect_strict_subterm_vars(a, out);
            collect_strict_subterm_vars(b, out);
        }
        Pat::At(v, inner) => {
            out.insert(v.id);
            collect_strict_subterm_vars(inner, out);
        }
        Pat::Some(p) | Pat::Ok(p) | Pat::Err(p) | Pat::ListSingle(p) => {
            collect_strict_subterm_vars(p, out);
        }
        Pat::ListCons { head, tail, .. } => {
            collect_strict_subterm_vars(head, out);
            collect_strict_subterm_vars(tail, out);
        }
        Pat::Ctor { args, .. } => {
            for a in args {
                collect_strict_subterm_vars(a, out);
            }
        }
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
            for f in fields {
                match f {
                    FieldPat::Named(_, p) => collect_strict_subterm_vars(p, out),
                    FieldPat::Shorthand(name) => {
                        out.insert(name.id);
                    }
                    FieldPat::Rest => {}
                }
            }
        }
        Pat::Or(a, b) => {
            let mut sa = StrictSet::new();
            let mut sb = StrictSet::new();
            collect_strict_subterm_vars(a, &mut sa);
            collect_strict_subterm_vars(b, &mut sb);
            out.extend(sa.intersection(&sb).copied());
        }
        Pat::Wild
        | Pat::Int(_)
        | Pat::BigZ(_)
        | Pat::U256(_)
        | Pat::Float(_, _)
        | Pat::Bool(_)
        | Pat::Str(_)
        | Pat::None
        | Pat::Bits(_)
        | Pat::ListEmpty => {}
    }
}

fn pat_destructures_strict(pat: &Pat) -> bool {
    matches!(
        pat,
        Pat::Ctor { args, .. } if !args.is_empty()
    ) || matches!(
        pat,
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } if !fields.is_empty()
    ) || matches!(
        pat,
        Pat::ListCons { .. }
            | Pat::ListSingle(_)
            | Pat::Some(_)
            | Pat::Ok(_)
            | Pat::Err(_)
            | Pat::Tuple(..)
    )
}

fn is_strict_subterm_expr(expr: &Expr, param: u32, strict: &StrictSet) -> bool {
    match expr {
        Expr::Var(v, _) => strict.contains(&v.id),
        Expr::Field { base, .. } => {
            is_target_var(base, param, strict) || is_strict_subterm_expr(base, param, strict)
        }
        _ => false,
    }
}

#[doc(hidden)]
#[must_use]
pub fn tarjan_scc(
    nodes: &[String],
    graph: &BTreeMap<String, BTreeSet<String>>,
) -> Vec<Vec<String>> {
    struct State<'a> {
        index: usize,
        indices: BTreeMap<&'a str, usize>,
        lowlink: BTreeMap<&'a str, usize>,
        on_stack: BTreeSet<&'a str>,
        stack: Vec<&'a str>,
        sccs: Vec<Vec<String>>,
    }

    fn strongconnect<'a>(
        v: &'a str,
        graph: &'a BTreeMap<String, BTreeSet<String>>,
        st: &mut State<'a>,
    ) {
        st.indices.insert(v, st.index);
        st.lowlink.insert(v, st.index);
        st.index += 1;
        st.stack.push(v);
        st.on_stack.insert(v);

        if let Some(neighbors) = graph.get(v) {
            for w in neighbors {
                let ws = w.as_str();
                if !st.indices.contains_key(ws) {
                    strongconnect(ws, graph, st);
                    let lw = st.lowlink[ws];
                    let lv = st.lowlink[v];
                    st.lowlink.insert(v, lv.min(lw));
                } else if st.on_stack.contains(ws) {
                    let iw = st.indices[ws];
                    let lv = st.lowlink[v];
                    st.lowlink.insert(v, lv.min(iw));
                }
            }
        }

        if st.lowlink[v] == st.indices[v] {
            let mut scc = Vec::new();
            while let Some(w) = st.stack.pop() {
                st.on_stack.remove(w);
                scc.push(w.to_owned());
                if w == v {
                    break;
                }
            }
            st.sccs.push(scc);
        }
    }

    let mut st = State {
        index: 0,
        indices: BTreeMap::new(),
        lowlink: BTreeMap::new(),
        on_stack: BTreeSet::new(),
        stack: Vec::new(),
        sccs: Vec::new(),
    };
    for n in nodes {
        if !st.indices.contains_key(n.as_str()) {
            strongconnect(n.as_str(), graph, &mut st);
        }
    }
    st.sccs
}

pub(crate) fn compute_module_digests_with_table(
    core: &mut CoreProgramData,
    table: &crate::lang::core_hash::CoreDigestTable,
) {
    let mut digests: BTreeMap<String, String> = BTreeMap::new();
    let tracked = core.decl_modules.is_tracked();
    for m in &mut core.modules {
        let owns = |ns: Ns, name: &str| {
            core.decl_modules
                .get(ns, name)
                .map_or(!tracked && m.id == "main", |owner| owner == &m.id)
        };
        let identity = |id: &str| {
            let (pkg, module) = crate::lang::core_hash::QualKey::split_module_id(id);
            core.decl_modules.package(pkg).map_or_else(
                || id.to_owned(),
                |p| format!("{}@{}::{module}", p.name, p.version),
            )
        };
        let imports: Vec<String> = m.imports.iter().map(|imp| identity(imp)).collect();
        let import_digests: Vec<(&str, &str)> = imports
            .iter()
            .zip(&m.imports)
            .map(|(shown, imp)| {
                (
                    shown.as_str(),
                    digests.get(imp).map_or("", String::as_str),
                )
            })
            .collect();
        let mut owned_defs: Vec<(crate::lang::core_ir::DeclKey, kayo_cas_core::ContentDigest)> = table
            .defs
            .iter()
            .filter(|((ns, name), _)| owns(*ns, name))
            .map(|((ns, name), def)| {
                let source = core.decl_modules.source_name(name).into_owned();
                ((*ns, source), def.transitive)
            })
            .collect();
        owned_defs.sort();
        let hex = crate::lang::core_hash::canon_module_digest(
            &identity(&m.id),
            &import_digests,
            &owned_defs,
        )
        .to_string();
        digests.insert(m.id.clone(), hex.clone());
        m.digest = hex;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::{check::check_and_elaborate, load_program_with_imports};
    use std::path::PathBuf;

    #[test]
    fn analyzes_module_ownership_digests_and_structural_recursion() {
        let entry = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../semantics/kayo-lang/spec/main.kayo");
        let prog = load_program_with_imports(&entry).expect("load kayo-lang/spec");
        let core = check_and_elaborate(&prog).expect("elaborate kayo-lang/spec");

        let mut modules: Vec<_> = core.modules.iter().map(|m| m.id.as_str()).collect();
        modules.sort_unstable();
        assert_eq!(
            modules,
            [
                "ast",
                "check",
                "eval",
                "eval_base",
                "helpers",
                "kayo_regex::ast",
                "kayo_regex::regex",
                "limits",
                "lower_to_core",
                "main",
                "syntax"
            ]
        );
        assert!(core.modules.iter().all(|m| !m.digest.is_empty()));
        assert_eq!(
            core.decl_modules
                .get(Ns::Type, "KProgram")
                .map(String::as_str),
            Some("ast")
        );
        assert_eq!(
            core.decl_modules
                .get(Ns::Value, "eval_kayo_source")
                .map(String::as_str),
            Some("main")
        );
        assert!(
            matches!(
                core.fn_recursion.get("id_list_vec"),
                Some(RecursionClass::Structural { .. })
            ),
            "id_list_vec must classify as Structural, got {:?}",
            core.fn_recursion.get("id_list_vec")
        );
        assert!(
            matches!(
                core.fn_recursion.get("type_list_vec"),
                Some(RecursionClass::Structural { .. })
            ),
            "type_list_vec must classify as Structural, got {:?}",
            core.fn_recursion.get("type_list_vec")
        );
        assert!(core.fns.iter().all(|f| core.fn_effects.contains_key(&f.name)));
    }

    #[test]
    fn propagates_hook_effects_only_to_callers() {
        let core = crate::lang::elaborate_spec(
            "effect Input { fn read() -> Int; }
             fn pure(x: Int) -> Int { x }
             fn direct() -> Int { pure(Input::read()) }
             fn indirect() -> Int { direct() }",
        )
        .expect("effectful program");
        assert!(!core.fn_effects["pure"].uses_hooks);
        assert!(core.fn_effects["direct"].uses_hooks);
        assert!(core.fn_effects["indirect"].uses_hooks);
    }
}

#[cfg(test)]
mod termination_ids {
    use crate::lang::core_ir::RecursionClass;

    fn assert_refused(src: &str) {
        match crate::lang::elaborate_spec(src) {
            Err(e) => assert_eq!(
                e.refusal_code(),
                Some("non-terminating-recursion"),
                "unexpected refusal: {e}"
            ),
            Ok(core) => panic!(
                "expected non-terminating-recursion, got {:?}",
                core.fn_recursion
            ),
        }
    }

    #[test]
    fn shadowed_param_refused() {
        assert_refused(
            "fn f(l: List<U8>) -> U8 { let l = [1, l @ ..]; match l { [] => 0, [_, t @ ..] => f(t) } }",
        );
    }

    #[test]
    fn structural_control_accepted() {
        let core = crate::lang::elaborate_spec(
            "fn g(l: List<U8>) -> U8 { match l { [] => 0, [_, t @ ..] => g(t) } }",
        )
        .expect("structural recursion");
        assert!(
            matches!(
                core.fn_recursion.get("g"),
                Some(RecursionClass::Structural { param_index: 0, .. })
            ),
            "got {:?}",
            core.fn_recursion.get("g")
        );
    }

    #[test]
    fn mutual_shadow_refused() {
        assert_refused(
            "fn even(l: List<U8>) -> Bool { let l = [1, l @ ..]; match l { [] => true, [_, t @ ..] => odd(t) } }
             fn odd(l: List<U8>) -> Bool { match l { [] => false, [_, t @ ..] => even(t) } }",
        );
    }

    #[test]
    fn enum_shadow_refused() {
        assert_refused(
            "enum Nat { Z, S(Nat) }
             fn h(n: Nat) -> U8 { let n = Nat::S(n); match n { Nat::Z => 0, Nat::S(m) => h(m) } }",
        );
    }
}
