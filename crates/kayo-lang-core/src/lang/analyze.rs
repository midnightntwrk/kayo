#![forbid(unsafe_code)]
//! Shared static analyses over [`CoreProgram`]: transitive function effects, 4-tier SCC recursion
//! classification, and per-module content digests for modular incremental Lean 4 codegen.

use crate::lang::core_ir::DeclNamespace as Ns;
use crate::lang::core_ir::{BinOp, Expr, FieldPat, FnDecl, Pat, TypeExpr, UnOp};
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
        } if !matches!(result_ty, CoreTy::Int(W::Int)) => refuse("int-underflow"),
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
        Expr::QualCall { ns, builtin, .. } => {
            ef.uses_hooks |= hook_names.contains(ns.as_str());
            if matches!(builtin, Some(B::IntTruncDiv(_) | B::IntTruncRem(_))) {
                refuse("div-by-zero");
                if matches!(builtin, Some(B::IntTruncDiv(W::I64 | W::Int))) {
                    refuse("int-overflow");
                }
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
        let mut subterms: BTreeSet<String> = BTreeSet::new();
        let mut saw_call = false;
        let ok = check_structural_calls(
            &f.body,
            &scc_params,
            &param.name,
            &mut subterms,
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
                let mut subterms = BTreeSet::new();
                check_scc_calls_any(
                    &f.body,
                    &snapshot,
                    &f.params[idx].name,
                    &mut subterms,
                )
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
        let pname = &f.params[idx].name;
        let mut subterms = BTreeSet::new();
        let mut saw_call = false;
        if !check_structural_calls(&f.body, &scc_params, pname, &mut subterms, &mut saw_call) {
            return BTreeMap::new();
        }
        chosen.insert(name.to_owned(), (idx, pname.clone()));
    }
    chosen
}

fn check_scc_calls_any(
    expr: &Expr,
    candidates: &BTreeMap<&str, Vec<usize>>,
    param_name: &str,
    strict_subterms: &mut BTreeSet<String>,
) -> bool {
    match expr {
        Expr::Call { callee, args, .. } => {
            if let Some(target_idxs) = candidates.get(callee.as_str()) {
                let ok = target_idxs.iter().any(|&ti| {
                    args.get(ti)
                        .is_some_and(|a| is_strict_subterm_expr(a, param_name, strict_subterms))
                });
                if !ok {
                    return false;
                }
            }
            args.iter()
                .all(|a| check_scc_calls_any(a, candidates, param_name, strict_subterms))
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            if !check_scc_calls_any(scrutinee, candidates, param_name, strict_subterms) {
                return false;
            }
            let matching_target = matches!(
                scrutinee.as_ref(),
                Expr::Var(v, _) if v.as_str() == param_name || strict_subterms.contains(&v.name_hint)
            ) || is_strict_subterm_expr(scrutinee, param_name, strict_subterms);
            for (pat, body) in arms {
                let mut arm_sub = strict_subterms.clone();
                if matching_target && pat_destructures_strict(pat) {
                    collect_strict_subterm_vars(pat, &mut arm_sub);
                }
                if !check_scc_calls_any(body, candidates, param_name, &mut arm_sub) {
                    return false;
                }
            }
            true
        }
        Expr::Let {
            pat, value, body, ..
        } => {
            if !check_scc_calls_any(value, candidates, param_name, strict_subterms) {
                return false;
            }
            let mut body_sub = strict_subterms.clone();
            let val_is_target = matches!(
                value.as_ref(),
                Expr::Var(v, _) if v.as_str() == param_name || strict_subterms.contains(&v.name_hint)
            );
            if (val_is_target && pat_destructures_strict(pat))
                || is_strict_subterm_expr(value, param_name, strict_subterms)
            {
                collect_strict_subterm_vars(pat, &mut body_sub);
            }
            check_scc_calls_any(body, candidates, param_name, &mut body_sub)
        }
        Expr::ListFold {
            list,
            init,
            elem_var,
            body,
            ..
        } => {
            if !check_scc_calls_any(list, candidates, param_name, strict_subterms)
                || !check_scc_calls_any(init, candidates, param_name, strict_subterms)
            {
                return false;
            }
            let mut body_sub = strict_subterms.clone();
            if matches!(
                list.as_ref(),
                Expr::Var(v, _) if v.as_str() == param_name || strict_subterms.contains(&v.name_hint)
            ) || is_strict_subterm_expr(list, param_name, strict_subterms)
            {
                body_sub.insert(elem_var.name_hint.clone());
            }
            check_scc_calls_any(body, candidates, param_name, &mut body_sub)
        }
        _ => {
            let mut ok = true;
            super::core_ir::for_each_child(expr, &mut |child| {
                if ok {
                    ok = check_scc_calls_any(child, candidates, param_name, strict_subterms);
                }
            });
            ok
        }
    }
}

fn collect_strict_subterm_vars(pat: &Pat, out: &mut BTreeSet<String>) {
    match pat {
        Pat::Bind(v) | Pat::EqVar(v) => {
            out.insert(v.name_hint.clone());
        }
        Pat::Tuple(a, b) => {
            collect_strict_subterm_vars(a, out);
            collect_strict_subterm_vars(b, out);
        }
        Pat::At(v, inner) => {
            out.insert(v.name_hint.clone());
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
                        out.insert(name.name_hint.clone());
                    }
                    FieldPat::Rest => {}
                }
            }
        }
        Pat::Or(a, b) => {
            let mut sa = BTreeSet::new();
            let mut sb = BTreeSet::new();
            collect_strict_subterm_vars(a, &mut sa);
            collect_strict_subterm_vars(b, &mut sb);
            for v in sa.intersection(&sb) {
                out.insert(v.clone());
            }
        }
        Pat::Wild
        | Pat::Int(_)
        | Pat::BigInt(_)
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

fn is_strict_subterm_expr(
    expr: &Expr,
    param_name: &str,
    strict_subterms: &BTreeSet<String>,
) -> bool {
    match expr {
        Expr::Var(v, _) => strict_subterms.contains(&v.name_hint),
        Expr::Field { base, .. } => {
            matches!(base.as_ref(), Expr::Var(v, _) if v.as_str() == param_name || strict_subterms.contains(&v.name_hint))
                || is_strict_subterm_expr(base, param_name, strict_subterms)
        }
        _ => false,
    }
}

fn check_structural_calls(
    expr: &Expr,
    scc_params: &BTreeMap<&str, usize>,
    param_name: &str,
    strict_subterms: &mut BTreeSet<String>,
    saw_call: &mut bool,
) -> bool {
    match expr {
        Expr::Call { callee, args, .. } => {
            if let Some(&target_idx) = scc_params.get(callee.as_str()) {
                *saw_call = true;
                let Some(arg) = args.get(target_idx) else {
                    return false;
                };
                if !is_strict_subterm_expr(arg, param_name, strict_subterms) {
                    return false;
                }
            }
            args.iter()
                .all(|a| check_structural_calls(a, scc_params, param_name, strict_subterms, saw_call))
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            if !check_structural_calls(scrutinee, scc_params, param_name, strict_subterms, saw_call)
            {
                return false;
            }
            let matching_target = matches!(
                scrutinee.as_ref(),
                Expr::Var(v, _) if v.as_str() == param_name || strict_subterms.contains(&v.name_hint)
            ) || is_strict_subterm_expr(scrutinee, param_name, strict_subterms);
            for (pat, body) in arms {
                let mut arm_sub = strict_subterms.clone();
                if matching_target && pat_destructures_strict(pat) {
                    collect_strict_subterm_vars(pat, &mut arm_sub);
                }
                if !check_structural_calls(body, scc_params, param_name, &mut arm_sub, saw_call) {
                    return false;
                }
            }
            true
        }
        Expr::Let {
            pat, value, body, ..
        } => {
            if !check_structural_calls(value, scc_params, param_name, strict_subterms, saw_call) {
                return false;
            }
            let mut body_sub = strict_subterms.clone();
            let val_is_target = matches!(
                value.as_ref(),
                Expr::Var(v, _) if v.as_str() == param_name || strict_subterms.contains(&v.name_hint)
            );
            if (val_is_target && pat_destructures_strict(pat))
                || is_strict_subterm_expr(value, param_name, strict_subterms)
            {
                collect_strict_subterm_vars(pat, &mut body_sub);
            }
            check_structural_calls(body, scc_params, param_name, &mut body_sub, saw_call)
        }
        Expr::ListFold {
            list,
            init,
            elem_var,
            body,
            ..
        } => {
            if !check_structural_calls(list, scc_params, param_name, strict_subterms, saw_call)
                || !check_structural_calls(init, scc_params, param_name, strict_subterms, saw_call)
            {
                return false;
            }
            let mut body_sub = strict_subterms.clone();
            if matches!(
                list.as_ref(),
                Expr::Var(v, _) if v.as_str() == param_name || strict_subterms.contains(&v.name_hint)
            ) || is_strict_subterm_expr(list, param_name, strict_subterms)
            {
                body_sub.insert(elem_var.name_hint.clone());
            }
            check_structural_calls(body, scc_params, param_name, &mut body_sub, saw_call)
        }
        _ => {
            let mut ok = true;
            super::core_ir::for_each_child(expr, &mut |child| {
                if ok {
                    ok = check_structural_calls(
                        child,
                        scc_params,
                        param_name,
                        strict_subterms,
                        saw_call,
                    );
                }
            });
            ok
        }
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
    for m in &mut core.modules {
        let owns = |ns: Ns, name: &str| {
            core.decl_modules
                .get(ns, name)
                .map_or(m.id == "main", |owner| owner == &m.id)
        };
        let import_digests: Vec<(&str, &str)> = m
            .imports
            .iter()
            .map(|imp| (imp.as_str(), digests.get(imp).map_or("", String::as_str)))
            .collect();
        let owned_defs: Vec<(crate::lang::core_ir::DeclKey, kayo_kore::ContentDigest)> = table
            .defs
            .iter()
            .filter(|((ns, name), _)| owns(*ns, name))
            .map(|(key, def)| (key.clone(), def.transitive))
            .collect();
        let hex = crate::lang::core_hash::canon_module_digest(&m.id, &import_digests, &owned_defs)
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
