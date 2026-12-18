#![forbid(unsafe_code)]
//! Shared static analyses over [`CoreProgram`]: transitive function effects, 4-tier SCC recursion
//! classification, and per-module content digests for modular incremental Lean 4 codegen.

use crate::lang::core_ir::DeclNamespace as Ns;
use crate::lang::core_ir::{BinOp, Expr, FieldPat, FnDecl, Pat, TypeExpr, UnOp};
use crate::lang::core_ir::{BuiltinOp as B, IntWidth as W};
use crate::lang::core_ir::{CoreProgram, FnEffects, RecursionClass};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};

/// Populate `fn_effects`, `fn_recursion`, and per-module BLAKE3 digests on `core`.
pub fn analyze_core_program(core: &mut CoreProgram) {
    let hook_names: BTreeSet<&str> = core.hooks.iter().map(|h| h.name.as_str()).collect();
    let fn_names: BTreeSet<&str> = core.fns.iter().map(|f| f.name.as_str()).collect();
    let fn_map: BTreeMap<&str, &FnDecl> = core.fns.iter().map(|f| (f.name.as_str(), f)).collect();
    let enum_names: BTreeSet<&str> = core.enums.iter().map(|e| e.name.as_str()).collect();

    let call_graph = build_call_graph(core, &fn_names);
    core.fn_effects = compute_fn_effects(core, &hook_names, &call_graph);
    core.fn_recursion = classify_fn_recursion(core, &fn_map, &enum_names, &call_graph);
    compute_module_digests(core);
}

pub(crate) fn world2_order(core: &CoreProgram) -> Result<Vec<String>, super::LangError> {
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

fn build_call_graph(
    core: &CoreProgram,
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
    core: &CoreProgram,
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
    core: &CoreProgram,
    fn_map: &BTreeMap<&str, &FnDecl>,
    enum_names: &BTreeSet<&str>,
    call_graph: &BTreeMap<String, BTreeSet<String>>,
) -> BTreeMap<String, RecursionClass> {
    let nodes: Vec<String> = core.fns.iter().map(|f| f.name.clone()).collect();
    let sccs = tarjan_scc(&nodes, call_graph);
    let mut out = BTreeMap::new();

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
            } else if let Some((idx, pname)) = find_structural_param(f, enum_names) {
                RecursionClass::Structural {
                    param_index: idx,
                    param_name: pname,
                }
            } else {
                RecursionClass::Divergent
            };
            out.insert(name.clone(), cls);
        } else {
            for name in scc {
                let Some(&f) = fn_map.get(name.as_str()) else {
                    continue;
                };
                let cls = if f.is_partial {
                    RecursionClass::DeclaredPartial
                } else if f.decreases.is_some() {
                    RecursionClass::Measure
                } else {
                    RecursionClass::Divergent
                };
                out.insert(name, cls);
            }
        }
    }
    out
}

fn is_structural_type(ty: &TypeExpr, enum_names: &BTreeSet<&str>) -> bool {
    match ty {
        TypeExpr::List(_) | TypeExpr::Option(_) | TypeExpr::Result(_, _) => true,
        TypeExpr::Named(n, _) => enum_names.contains(n.as_str()),
        _ => false,
    }
}

fn find_structural_param(f: &FnDecl, enum_names: &BTreeSet<&str>) -> Option<(usize, String)> {
    for (idx, param) in f.params.iter().enumerate() {
        if !is_structural_type(&param.ty, enum_names) {
            continue;
        }
        let mut subterms: BTreeSet<String> = BTreeSet::new();
        let mut saw_call = false;
        let ok = check_structural_calls(
            &f.body,
            &f.name,
            idx,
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
        Pat::CtorStruct { fields, .. } if !fields.is_empty()
    ) || matches!(
        pat,
        Pat::ListCons { .. } | Pat::ListSingle(_) | Pat::Some(_) | Pat::Ok(_) | Pat::Err(_)
    )
}

#[expect(
    clippy::too_many_lines,
    reason = "exhaustive Expr AST traversal for structural recursion verification"
)]
fn check_structural_calls(
    expr: &Expr,
    fn_name: &str,
    param_idx: usize,
    param_name: &str,
    strict_subterms: &mut BTreeSet<String>,
    saw_call: &mut bool,
) -> bool {
    match expr {
        Expr::Unit(_)
        | Expr::Int(_, _)
        | Expr::BigInt(_, _)
        | Expr::Bool(_, _)
        | Expr::Str(_, _)
        | Expr::Const(..)
        | Expr::Var(_, _)
        | Expr::None(_)
        | Expr::QualCall { args: None, .. } => true,
        Expr::Call { callee, args, .. } => {
            if callee == fn_name {
                *saw_call = true;
                let Some(arg) = args.get(param_idx) else {
                    return false;
                };
                if !matches!(arg, Expr::Var(v, _) if strict_subterms.contains(&v.name_hint)) {
                    return false;
                }
            }
            args.iter().all(|a| {
                check_structural_calls(a, fn_name, param_idx, param_name, strict_subterms, saw_call)
            })
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            if !check_structural_calls(
                scrutinee,
                fn_name,
                param_idx,
                param_name,
                strict_subterms,
                saw_call,
            ) {
                return false;
            }
            let matching_target = matches!(
                scrutinee.as_ref(),
                Expr::Var(v, _) if v.as_str() == param_name || strict_subterms.contains(&v.name_hint)
            );
            for (pat, body) in arms {
                let mut arm_sub = strict_subterms.clone();
                if matching_target && pat_destructures_strict(pat) {
                    collect_strict_subterm_vars(pat, &mut arm_sub);
                }
                if !check_structural_calls(
                    body,
                    fn_name,
                    param_idx,
                    param_name,
                    &mut arm_sub,
                    saw_call,
                ) {
                    return false;
                }
            }
            true
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => {
            check_structural_calls(
                cond,
                fn_name,
                param_idx,
                param_name,
                strict_subterms,
                saw_call,
            ) && check_structural_calls(
                then_br,
                fn_name,
                param_idx,
                param_name,
                strict_subterms,
                saw_call,
            ) && check_structural_calls(
                else_br,
                fn_name,
                param_idx,
                param_name,
                strict_subterms,
                saw_call,
            )
        }
        Expr::Let {
            pat, value, body, ..
        } => {
            if !check_structural_calls(
                value,
                fn_name,
                param_idx,
                param_name,
                strict_subterms,
                saw_call,
            ) {
                return false;
            }
            let mut body_sub = strict_subterms.clone();
            if matches!(value.as_ref(), Expr::Var(v, _) if v.as_str() == param_name || strict_subterms.contains(&v.name_hint))
                && pat_destructures_strict(pat)
            {
                collect_strict_subterm_vars(pat, &mut body_sub);
            }
            check_structural_calls(
                body,
                fn_name,
                param_idx,
                param_name,
                &mut body_sub,
                saw_call,
            )
        }
        Expr::Tuple(a, b, _)
        | Expr::ListCons {
            head: a, tail: b, ..
        } => {
            check_structural_calls(a, fn_name, param_idx, param_name, strict_subterms, saw_call)
                && check_structural_calls(
                    b,
                    fn_name,
                    param_idx,
                    param_name,
                    strict_subterms,
                    saw_call,
                )
        }
        Expr::Binary { lhs, rhs, .. } => {
            check_structural_calls(
                lhs,
                fn_name,
                param_idx,
                param_name,
                strict_subterms,
                saw_call,
            ) && check_structural_calls(
                rhs,
                fn_name,
                param_idx,
                param_name,
                strict_subterms,
                saw_call,
            )
        }
        Expr::Some(e, _)
        | Expr::Ok(e, _)
        | Expr::Err(e, _)
        | Expr::Coerce { value: e, .. }
        | Expr::Try(e, _, _)
        | Expr::Field { base: e, .. }
        | Expr::Unary { expr: e, .. }
        | Expr::IsPat { expr: e, .. }
        | Expr::Quantifier { pred: e, .. } => {
            check_structural_calls(e, fn_name, param_idx, param_name, strict_subterms, saw_call)
        }
        Expr::List(es, _) | Expr::QualCall { args: Some(es), .. } => es.iter().all(|a| {
            check_structural_calls(a, fn_name, param_idx, param_name, strict_subterms, saw_call)
        }),
        Expr::CtorStruct { fields, .. } | Expr::MachineInit { fields, .. } => {
            fields.iter().all(|(_, v)| {
                check_structural_calls(v, fn_name, param_idx, param_name, strict_subterms, saw_call)
            })
        }
        Expr::StructLit { base, fields, .. } => {
            base.as_ref().is_none_or(|b| {
                check_structural_calls(b, fn_name, param_idx, param_name, strict_subterms, saw_call)
            }) && fields.iter().all(|(_, v)| {
                check_structural_calls(v, fn_name, param_idx, param_name, strict_subterms, saw_call)
            })
        }
        Expr::MethodCall { base, args, .. } => {
            check_structural_calls(
                base,
                fn_name,
                param_idx,
                param_name,
                strict_subterms,
                saw_call,
            ) && args.iter().all(|a| {
                check_structural_calls(a, fn_name, param_idx, param_name, strict_subterms, saw_call)
            })
        }
        Expr::Assert { cond, rest, .. } => {
            check_structural_calls(
                cond,
                fn_name,
                param_idx,
                param_name,
                strict_subterms,
                saw_call,
            ) && rest.as_ref().is_none_or(|r| {
                check_structural_calls(r, fn_name, param_idx, param_name, strict_subterms, saw_call)
            })
        }
        Expr::ListFold {
            list, init, body, ..
        } => {
            check_structural_calls(
                list,
                fn_name,
                param_idx,
                param_name,
                strict_subterms,
                saw_call,
            ) && check_structural_calls(
                init,
                fn_name,
                param_idx,
                param_name,
                strict_subterms,
                saw_call,
            ) && check_structural_calls(
                body,
                fn_name,
                param_idx,
                param_name,
                strict_subterms,
                saw_call,
            )
        }
        Expr::MachineRun {
            fields,
            handle_arms,
            ..
        } => {
            fields.iter().all(|(_, v)| {
                check_structural_calls(v, fn_name, param_idx, param_name, strict_subterms, saw_call)
            }) && handle_arms.iter().all(|arm| {
                check_structural_calls(
                    &arm.arg,
                    fn_name,
                    param_idx,
                    param_name,
                    strict_subterms,
                    saw_call,
                )
            })
        }
        Expr::TemporalMatch {
            trace,
            then_br,
            else_br,
            ..
        } => {
            check_structural_calls(
                trace,
                fn_name,
                param_idx,
                param_name,
                strict_subterms,
                saw_call,
            ) && check_structural_calls(
                then_br,
                fn_name,
                param_idx,
                param_name,
                strict_subterms,
                saw_call,
            ) && check_structural_calls(
                else_br,
                fn_name,
                param_idx,
                param_name,
                strict_subterms,
                saw_call,
            )
        }
    }
}

fn tarjan_scc(nodes: &[String], graph: &BTreeMap<String, BTreeSet<String>>) -> Vec<Vec<String>> {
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

fn compute_module_digests(core: &mut CoreProgram) {
    let mut digests: BTreeMap<String, String> = BTreeMap::new();
    for m in &mut core.modules {
        #[derive(Serialize)]
        struct ModView<'a> {
            id: &'a str,
            import_digests: Vec<(&'a str, &'a str)>,
            structs: Vec<&'a crate::lang::core_ir::StructDecl>,
            enums: Vec<&'a crate::lang::core_ir::EnumDecl>,
            consts: Vec<&'a crate::lang::core_ir::CoreConst>,
            fns: Vec<&'a FnDecl>,
            machines: Vec<&'a crate::lang::core_ir::CoreMachine>,
            grammars: Vec<&'a crate::lang::core_ir::CoreGrammar>,
            mappings: Vec<&'a crate::lang::core_ir::MappingDecl>,
            laws: Vec<&'a crate::lang::core_ir::LawDecl>,
        }
        let owns = |ns, name: &str| {
            core.decl_modules
                .get(ns, name)
                .map_or(m.id == "main", |owner| owner == &m.id)
        };
        let import_digests = m
            .imports
            .iter()
            .map(|imp| (imp.as_str(), digests.get(imp).map_or("", String::as_str)))
            .collect();
        let view = ModView {
            id: &m.id,
            import_digests,
            structs: core
                .structs
                .iter()
                .filter(|d| owns(Ns::Type, &d.name))
                .collect(),
            enums: core
                .enums
                .iter()
                .filter(|d| owns(Ns::Type, &d.name))
                .collect(),
            consts: core
                .consts
                .iter()
                .filter(|d| owns(Ns::Constant, &d.name))
                .collect(),
            fns: core
                .fns
                .iter()
                .filter(|d| owns(Ns::Value, &d.name))
                .collect(),
            machines: core
                .machines
                .iter()
                .filter(|d| owns(Ns::Machine, &d.name))
                .collect(),
            grammars: core
                .grammars
                .iter()
                .filter(|d| owns(Ns::Grammar, &d.name))
                .collect(),
            mappings: core
                .mappings
                .iter()
                .filter(|d| owns(Ns::Mapping, &d.name))
                .collect(),
            laws: core
                .laws
                .iter()
                .filter(|d| owns(Ns::Law, &d.name))
                .collect(),
        };
        let bytes = serde_json::to_vec(&view).unwrap_or_default();
        let hex = blake3::hash(&bytes).to_hex().to_string();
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
    fn analyzes_self_hosted_kayo_lang_modules_effects_and_recursion() {
        let entry = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../semantics/kayo-lang/spec/main.kayo");
        let prog = load_program_with_imports(&entry).expect("load kayo-lang/spec");
        let core = check_and_elaborate(&prog).expect("elaborate kayo-lang/spec");

        assert_eq!(core.modules.len(), 7, "expected 7 kayo-lang spec modules");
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
        assert!(
            core.fn_effects.values().all(|e| !e.uses_hooks),
            "kayo-lang/spec declares 0 hooks so no fn should transitively use hooks"
        );
    }
}
