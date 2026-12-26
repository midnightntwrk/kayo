#![forbid(unsafe_code)]
//! Shared static analyses over [`CoreProgram`]: transitive function effects, 4-tier SCC recursion
//! classification, and per-module content digests for modular incremental Lean 4 codegen.

use crate::lang::core_ir::DeclNamespace as Ns;
use crate::lang::core_ir::{BinOp, Expr, FieldPat, FnDecl, Pat, TypeExpr, UnOp};
use crate::lang::core_ir::{BitField, QueryClause, StatePat};
use crate::lang::core_ir::{CalleeTarget, GrammarItem, GrammarOp, MappingDir};
use crate::lang::core_ir::{BuiltinOp as B, IntWidth as W};
use crate::lang::core_ir::{CoreProgramData, FnEffects, FnOrigin, RecursionClass};
use crate::lang::core_ir::{LeanStructuralScc, VariantKind};
use std::collections::{BTreeMap, BTreeSet};

/// Populate `fn_effects`, `fn_recursion`, and per-module BLAKE3 digests on `core`.
pub fn analyze_core_program(core: &mut CoreProgramData) {
    let table = crate::lang::core_hash::compute_digest_table(core);
    analyze_core_program_with_table(core, &table);
}

pub(crate) struct EffectsAndRecursion {
    pub(crate) fn_effects: BTreeMap<String, FnEffects>,
    pub(crate) fn_recursion: BTreeMap<String, RecursionClass>,
    /// Grammars on an evaluation cycle that enters no function of the source, so that nothing on
    /// the cycle can declare a decrease or `partial`.
    pub(crate) cyclic_grammars: BTreeSet<String>,
}

pub(crate) fn compute_effects_and_recursion(core: &CoreProgramData) -> EffectsAndRecursion {
    let hook_names: BTreeSet<&str> = core.hooks.iter().map(|h| h.name.as_str()).collect();
    let fn_map: BTreeMap<&str, &FnDecl> = core.fns.iter().map(|f| (f.name.as_str(), f)).collect();
    let enum_names: BTreeSet<&str> = core.enums.iter().map(|e| e.name.as_str()).collect();

    let graph = build_eval_graph(core);
    let call_graph = core
        .fns
        .iter()
        .map(|f| {
            let callees = graph[&EvalNode::Fn(f.name.clone())].iter().filter_map(EvalNode::as_fn);
            (f.name.clone(), callees.map(str::to_owned).collect())
        })
        .collect();
    let fn_effects = compute_fn_effects(core, &hook_names, &call_graph);
    let (fn_recursion, cyclic_grammars) =
        classify_fn_recursion(core, &fn_map, &enum_names, &graph);
    EffectsAndRecursion { fn_effects, fn_recursion, cyclic_grammars }
}

pub(crate) fn analyze_core_program_with_table(
    core: &mut CoreProgramData,
    table: &crate::lang::core_hash::CoreDigestTable,
) {
    let analysis = compute_effects_and_recursion(core);
    core.fn_effects = analysis.fn_effects;
    core.fn_recursion = analysis.fn_recursion;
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

/// A declaration whose expressions the evaluator can enter from a World-1 expression.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum EvalNode {
    Fn(String),
    Const(String),
    /// Parsing or unparsing with a grammar: its guards, item expressions, mappings and scanner.
    Grammar(String),
    /// The scanner `machine` that lexes for a grammar.
    Scanner(String),
}

impl EvalNode {
    fn as_fn(&self) -> Option<&str> {
        match self {
            Self::Fn(name) => Some(name),
            Self::Const(_) | Self::Grammar(_) | Self::Scanner(_) => None,
        }
    }

    /// The declaration that evaluating `expr` itself, apart from its children, enters.
    ///
    /// Hook operations run guest code, which cannot call back. Machine construction, runs and
    /// steps, queries and laws are World-2, which every evaluator refuses inside a function.
    fn entered_by(expr: &Expr) -> Option<Self> {
        match expr {
            Expr::Const(name, _) => Some(Self::Const(name.clone())),
            Expr::Call { target, callee, .. } => match target {
                CalleeTarget::Fn(_) | CalleeTarget::Mapping { .. } => Some(Self::Fn(callee.clone())),
                CalleeTarget::Grammar { grammar, op } => match op {
                    GrammarOp::Parse
                    | GrammarOp::ParseStr
                    | GrammarOp::ParseBytes
                    | GrammarOp::ParseCst
                    | GrammarOp::ParseArena
                    | GrammarOp::Unparse
                    | GrammarOp::UnparseBytes => Some(Self::Grammar(grammar.clone())),
                    GrammarOp::Lex => Some(Self::Scanner(grammar.clone())),
                    GrammarOp::UnparseCst | GrammarOp::Highlight => None,
                },
                CalleeTarget::Query(_) | CalleeTarget::Law(_) | CalleeTarget::Builtin(_) => None,
            },
            _ => None,
        }
    }
}

/// Every expression that a call to `f` evaluates, in evaluation order.
fn evaluated_exprs(f: &FnDecl) -> impl Iterator<Item = &Expr> {
    f.requires.iter().chain(&f.decreases).chain([&f.body])
}

/// Which declarations evaluating each function, constant and grammar enters directly.
pub(crate) fn build_eval_graph(
    core: &CoreProgramData,
) -> BTreeMap<EvalNode, BTreeSet<EvalNode>> {
    fn enter(expr: &Expr, out: &mut BTreeSet<EvalNode>) {
        out.extend(EvalNode::entered_by(expr));
        super::core_ir::for_each_child(expr, &mut |child| enter(child, out));
    }

    let mut graph = BTreeMap::new();
    for f in &core.fns {
        let mut out = BTreeSet::new();
        evaluated_exprs(f).for_each(|e| enter(e, &mut out));
        graph.insert(EvalNode::Fn(f.name.clone()), out);
    }
    for c in &core.consts {
        let mut out = BTreeSet::new();
        enter(&c.value, &mut out);
        graph.insert(EvalNode::Const(c.name.clone()), out);
    }
    for g in &core.grammars {
        let mut out = BTreeSet::from([EvalNode::Scanner(g.name.clone())]);
        for rule in g.all_rules() {
            rule.for_each_expr(|e| enter(e, &mut out));
            for item in &rule.items {
                if let GrammarItem::TypedNonTerm { nonterm, .. } = item
                    && core.mappings.iter().any(|m| m.name == *nonterm)
                {
                    for dir in [MappingDir::Encode, MappingDir::Decode] {
                        out.insert(EvalNode::Fn(format!("{nonterm}{}", dir.suffix())));
                    }
                }
            }
        }
        graph.insert(EvalNode::Grammar(g.name.clone()), out);

        let mut out = BTreeSet::new();
        if let Some(m) = g
            .scanner_machine()
            .and_then(|name| core.machines.iter().find(|m| m.name == name))
        {
            out.insert(EvalNode::Fn(format!("{}_init", m.name)));
            for rule in m.rules.iter().filter(|r| r.is_autonomous()) {
                rule.for_each_expr(|e| enter(e, &mut out));
            }
        }
        graph.insert(EvalNode::Scanner(g.name.clone()), out);
    }
    let nodes: BTreeSet<EvalNode> = graph.keys().cloned().collect();
    for out in graph.values_mut() {
        out.retain(|n| nodes.contains(n));
    }
    graph
}

/// Constants that evaluating each constant reads, directly or through the declarations it enters.
pub(crate) fn const_dependencies(core: &CoreProgramData) -> BTreeMap<String, BTreeSet<String>> {
    if core.consts.is_empty() {
        return BTreeMap::new();
    }
    let graph = build_eval_graph(core);
    core.consts
        .iter()
        .map(|c| {
            let mut consts = BTreeSet::new();
            let mut seen = BTreeSet::new();
            let mut todo: Vec<&EvalNode> = graph[&EvalNode::Const(c.name.clone())].iter().collect();
            while let Some(node) = todo.pop() {
                if let EvalNode::Const(name) = node {
                    consts.insert(name.clone());
                } else if seen.insert(node) {
                    todo.extend(&graph[node]);
                }
            }
            (c.name.clone(), consts)
        })
        .collect()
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
        for expr in evaluated_exprs(f) {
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
        Expr::QualCall { target, .. } if let Some(code) = super::resolve::undef_refusal(target) => {
            refuse(&code);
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
    graph: &BTreeMap<EvalNode, BTreeSet<EvalNode>>,
) -> (BTreeMap<String, RecursionClass>, BTreeSet<String>) {
    let nodes: Vec<EvalNode> = graph.keys().cloned().collect();
    let mut inductive_names = enum_names.clone();
    inductive_names.extend(core.structs.iter().map(|s| s.name.as_str()));

    let mut out = BTreeMap::new();
    let mut cyclic_grammars = BTreeSet::new();
    for scc in tarjan_scc(&nodes, graph) {
        let recursive = scc.len() > 1 || graph[&scc[0]].contains(&scc[0]);
        let cycle = Cycle {
            graph,
            fns: scc
                .iter()
                .filter_map(EvalNode::as_fn)
                .map(|n| (n, fn_map[n]))
                .collect(),
            nodes: scc.iter().collect(),
        };
        let decreasing = if recursive {
            cycle.structural_params(&inductive_names)
        } else {
            BTreeMap::new()
        };
        if recursive && cycle.fns.values().all(|f| f.origin == FnOrigin::Synthesized) {
            cyclic_grammars.extend(scc.iter().filter_map(|node| match node {
                EvalNode::Grammar(name) | EvalNode::Scanner(name) => Some(name.clone()),
                EvalNode::Fn(_) | EvalNode::Const(_) => None,
            }));
        }
        for (&name, &f) in &cycle.fns {
            let class = if f.is_partial {
                RecursionClass::DeclaredPartial
            } else if !recursive {
                RecursionClass::NonRec
            } else if cycle.measure_is_checked(f) {
                RecursionClass::Measure
            } else if let Some(&param_index) = decreasing.get(name) {
                RecursionClass::Structural {
                    param_index,
                    param_name: f.params[param_index].name.clone(),
                }
            } else {
                RecursionClass::Divergent
            };
            out.insert(name.to_owned(), class);
        }
    }
    (out, cyclic_grammars)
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

/// The members of one strongly connected component of the evaluation graph.
struct Cycle<'a> {
    graph: &'a BTreeMap<EvalNode, BTreeSet<EvalNode>>,
    nodes: BTreeSet<&'a EvalNode>,
    fns: BTreeMap<&'a str, &'a FnDecl>,
}

impl Cycle<'_> {
    /// Whether every way back to `f` is a self-call in its body, where evaluation compares the
    /// `#[decreases]` measure with the caller's. The precondition and the measure are evaluated
    /// before a measure is recorded, and other declarations do not carry one.
    fn measure_is_checked(&self, f: &FnDecl) -> bool {
        fn calls(expr: &Expr, name: &str) -> bool {
            let mut found = EvalNode::entered_by(expr).is_some_and(|n| n.as_fn() == Some(name));
            super::core_ir::for_each_child(expr, &mut |child| found = found || calls(child, name));
            found
        }
        self.nodes.len() == 1
            && f.decreases.is_some()
            && !f.requires.iter().chain(&f.decreases).any(|e| calls(e, &f.name))
    }

    /// One inductive parameter per function such that every call inside the cycle passes a strict
    /// subterm of the caller's parameter as the callee's, or an empty map.
    fn structural_params(&self, inductive_names: &BTreeSet<&str>) -> BTreeMap<String, usize> {
        let mut candidates: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        for (&name, &f) in &self.fns {
            if f.is_partial || f.decreases.is_some() {
                return BTreeMap::new();
            }
            let idxs = f
                .params
                .iter()
                .enumerate()
                .filter(|(_, p)| is_structural_type(&p.ty, inductive_names))
                .map(|(i, _)| i)
                .collect();
            candidates.insert(name, idxs);
        }

        let Some((&root, root_idxs)) = candidates.first_key_value() else {
            return BTreeMap::new();
        };
        root_idxs
            .iter()
            .find_map(|&idx| {
                let mut chosen = candidates.clone();
                chosen.insert(root, vec![idx]);
                self.assignment(chosen)
            })
            .unwrap_or_default()
    }

    /// Prunes `candidates` to parameters from which each call decreases into a surviving one,
    /// and returns the first survivors if they decrease into each other.
    fn assignment(&self, mut candidates: BTreeMap<&str, Vec<usize>>) -> Option<BTreeMap<String, usize>> {
        loop {
            let snapshot = candidates.clone();
            for (&name, idxs) in &mut candidates {
                idxs.retain(|&idx| self.decreases_from(name, idx, &snapshot));
            }
            if candidates == snapshot {
                break;
            }
        }
        for idxs in candidates.values_mut() {
            idxs.truncate(1);
        }
        let decreases = |(&n, idxs): (&&str, &Vec<usize>)| {
            idxs.first().is_some_and(|&i| self.decreases_from(n, i, &candidates))
        };
        candidates
            .iter()
            .all(decreases)
            .then(|| candidates.iter().map(|(&n, idxs)| (n.to_owned(), idxs[0])).collect())
    }

    /// Whether each entry into the cycle from any expression of `name` is a call that passes a
    /// strict subterm of parameter `idx` in one of the callee's `targets`. An entry that the
    /// evaluation graph records and the walk does not reach is not a decrease.
    fn decreases_from(&self, name: &str, idx: usize, targets: &BTreeMap<&str, Vec<usize>>) -> bool {
        let f = self.fns[name];
        let param = f.params[idx].id;
        let mut entered = BTreeSet::new();
        let mut on_enter = |node: EvalNode, args: &[Expr], scope: &StrictSet| {
            if !self.nodes.contains(&node) {
                return true;
            }
            let decreases = node.as_fn().and_then(|n| targets.get(n)).is_some_and(|idxs| {
                idxs.iter().any(|&i| {
                    args.get(i).is_some_and(|a| is_strict_subterm_expr(a, param, scope))
                })
            });
            entered.insert(node);
            decreases
        };
        evaluated_exprs(f).all(|e| walk_structural(e, param, &StrictSet::new(), &mut on_enter))
            && self.graph[&EvalNode::Fn(name.to_owned())]
                .iter()
                .filter(|n| self.nodes.contains(n))
                .eq(&entered)
    }
}

/// Binder identities ([`VarId::id`](crate::lang::core_ir::VarId)) known to denote strict
/// subterms of the decreasing parameter. Termination decisions never read `name_hint`.
type StrictSet = BTreeSet<u32>;

/// Walk `expr`, threading the strict-subterm set through every binder, and consult `on_enter`
/// at each expression that enters a declaration with the set in scope there.
#[expect(clippy::too_many_lines, reason = "exhaustive Expr AST walk threading VarId-keyed strict-subterm sets")]
fn walk_structural<F>(expr: &Expr, param: u32, strict: &StrictSet, on_enter: &mut F) -> bool
where
    F: FnMut(EvalNode, &[Expr], &StrictSet) -> bool,
{
    if let Some(node) = EvalNode::entered_by(expr) {
        let args = match expr {
            Expr::Call { args, .. } => args.as_slice(),
            _ => &[],
        };
        if !on_enter(node, args, strict) {
            return false;
        }
    }
    match expr {
        Expr::Match {
            scrutinee, arms, ..
        } => {
            if !walk_structural(scrutinee, param, strict, on_enter) {
                return false;
            }
            let matching_target = is_target_var(scrutinee, param, strict)
                || is_strict_subterm_expr(scrutinee, param, strict);
            for (pat, body) in arms {
                let destructures = matching_target && pat_destructures_strict(pat);
                let Some(arm_sub) = pattern_scope(pat, param, strict, destructures) else {
                    return false;
                };
                if !walk_structural(body, param, &arm_sub, on_enter) {
                    return false;
                }
            }
            true
        }
        Expr::Let {
            pat, value, body, ..
        } => {
            if !walk_structural(value, param, strict, on_enter) {
                return false;
            }
            let destructures = (is_target_var(value, param, strict) && pat_destructures_strict(pat))
                || is_strict_subterm_expr(value, param, strict);
            let Some(body_sub) = pattern_scope(pat, param, strict, destructures) else {
                return false;
            };
            walk_structural(body, param, &body_sub, on_enter)
        }
        Expr::ListFold {
            list,
            init,
            acc_var,
            elem_var,
            body,
            ..
        } => {
            if !walk_structural(list, param, strict, on_enter)
                || !walk_structural(init, param, strict, on_enter)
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
            walk_structural(body, param, &body_sub, on_enter)
        }
        Expr::Quantifier { var, pred, .. } => {
            if var.id == param {
                return false;
            }
            let mut pred_sub = strict.clone();
            pred_sub.remove(&var.id);
            walk_structural(pred, param, &pred_sub, on_enter)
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
            if !walk_structural(trace, param, strict, on_enter) {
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
                if !walk_structural(x, param, &inner, on_enter) {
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
                if !walk_structural(x, param, strict, on_enter) {
                    return false;
                }
            }
            for arm in handle_arms {
                let mut arm_sub = strict.clone();
                if drop_state_binders(&arm.state_pat, param, &mut arm_sub) {
                    return false;
                }
                if !walk_structural(&arm.arg, param, &arm_sub, on_enter) {
                    return false;
                }
            }
            for hb in hook_binds {
                for a in hb.args.iter().chain(std::iter::once(&hb.result)) {
                    if !walk_structural(a, param, strict, on_enter) {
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
                    ok = walk_structural(child, param, strict, on_enter);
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

/// The multi-member function components of `core` that pass
/// [`classify_lean_structural_scc`], in dependency order.
pub(crate) fn classify_lean_structural_sccs(core: &CoreProgramData) -> Vec<LeanStructuralScc> {
    let graph = build_eval_graph(core);
    let nodes: Vec<EvalNode> = graph.keys().cloned().collect();
    let fn_map: BTreeMap<&str, &FnDecl> = core.fns.iter().map(|f| (f.name.as_str(), f)).collect();
    let families = DataFamilies::of(core);
    tarjan_scc(&nodes, &graph)
        .iter()
        .filter(|scc| scc.len() > 1)
        .filter_map(|scc| classify_lean_structural_scc(core, &fn_map, &families, scc).ok())
        .collect()
}

/// Why a recursive component is not emitted as Lean 4 structural recursion: the rule of
/// [`classify_lean_structural_scc`] that it breaks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BounceReason {
    /// The component holds a declaration that is not a function.
    NotAFunction,
    /// Rule 1: the member is not structurally recursive in the Core.
    NotStructural {
        /// The member.
        function: String,
    },
    /// A member of a `mutual` block has generic parameters or a precondition.
    GenericOrGuarded {
        /// The member.
        function: String,
    },
    /// Rule 2: the member is not `let`s followed by a `match` on its decreasing parameter.
    BodyShape {
        /// The member.
        function: String,
    },
    /// Rule 3: Lean does not eliminate the types of the decreasing parameters together.
    ParameterFamily {
        /// The least member.
        function: String,
    },
    /// Rule 4: a call is inside a construct that hides the elimination.
    HiddenCall {
        /// The member that holds the call.
        function: String,
        /// The called member.
        callee: String,
    },
    /// Rules 5 and 6: the decreasing argument of a call is not a binder below a constructor.
    NotBelow {
        /// The member that holds the call.
        function: String,
        /// The called member.
        callee: String,
    },
}

impl std::fmt::Display for BounceReason {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NotAFunction => write!(f, "the component holds a declaration that is not a fn"),
            Self::NotStructural { function } => {
                write!(f, "rule 1: `{function}` is not structurally recursive")
            }
            Self::GenericOrGuarded { function } => write!(
                f,
                "`{function}` has generic parameters or a precondition in a mutual component"
            ),
            Self::BodyShape { function } => write!(
                f,
                "rule 2: `{function}` is not `let`s followed by a `match` on its decreasing parameter"
            ),
            Self::ParameterFamily { function } => write!(
                f,
                "rule 3: the decreasing parameter of `{function}` is not of one recursive data family"
            ),
            Self::HiddenCall { function, callee } => write!(
                f,
                "rule 4: `{function}` calls `{callee}` inside a fold, quantifier, temporal match or machine run"
            ),
            Self::NotBelow { function, callee } => write!(
                f,
                "rules 5 and 6: `{function}` calls `{callee}` on a value that no pattern binds below a constructor"
            ),
        }
    }
}

/// Checks the functions `group`, one strongly connected component of the call graph in name
/// order, against the rules of [`classify_lean_structural_scc`].
///
/// # Errors
/// Returns the first rule that the component breaks.
pub fn lean_structural_shape_check(
    core: &CoreProgramData,
    group: &[&str],
) -> Result<LeanStructuralScc, BounceReason> {
    let fn_map = core.fns.iter().map(|f| (f.name.as_str(), f)).collect();
    let scc: Vec<EvalNode> = group.iter().map(|n| EvalNode::Fn((*n).to_owned())).collect();
    classify_lean_structural_scc(core, &fn_map, &DataFamilies::of(core), &scc)
}

/// Classifies one strongly connected component `scc` of the evaluation graph as Lean 4
/// structural recursion: one `mutual` block, or one definition for a single function.
///
/// Every member of a component of two or more must be a function without generic parameters and
/// without a precondition. The numbered rules are those of the Lean emitter:
///
/// 1. Every member is [`RecursionClass::Structural`], is not `partial` and has no `#[decreases]`.
/// 2. The body of every member is a sequence of irrefutable `let`s followed by a `match` on its
///    decreasing parameter, and no arm pattern binds a name that the `let`s bind or read.
/// 3. The decreasing parameters are all the same `List<T>`, or each is a type of one recursive
///    data family or a `List` or `Option` that a field of that family holds. The component is a
///    plain `List` component in the first case.
/// 4. No call into the component is inside a `List::fold`, a quantifier, a temporal `match` or a
///    machine run.
/// 5. Only a binder below a constructor in an arm pattern is a strict subterm: in that `match`,
///    or in a nested `match` on a variable that is one. A field access is not a strict subterm,
///    and neither is the variable of an equality pattern or of an `@` pattern. In a plain `List`
///    component a binder inside an element pattern is not a strict subterm either: only the
///    tail binder is.
/// 6. Every call into the component passes such a binder as the decreasing argument of the
///    callee, outside of a nested `match` or `let` that destructures the same binder.
///
/// A single function is emitted without hoisting its `match`, and Lean decreases on a `List`
/// parameter by size, so the rules differ for it:
///
/// - Rule 2 does not apply. A `match` on the decreasing parameter counts wherever it occurs,
///   unless it is inside another `match` on that parameter whose binders decrease a call.
/// - Rule 3 requires a `List`, or a type of a recursive data family with any arguments.
/// - Rule 4 permits a `List::fold`, whose own binders are not strict subterms.
/// - Rule 5 counts a `let` alias of a strict subterm, and no binder of a destructuring `let`.
///   For a `List` parameter it also counts the binders inside an element pattern and the variable
///   of an `@` pattern below a constructor.
/// - Rule 6 permits a call on the scrutinee of a nested `match` when no call in that `match`
///   decreases on its binders.
///
/// Rule 7, that no member calls a fuel-bounded function, is decided by the Lean backend, which
/// owns the fuel plan.
fn classify_lean_structural_scc(
    core: &CoreProgramData,
    fn_map: &BTreeMap<&str, &FnDecl>,
    families: &DataFamilies<'_>,
    scc: &[EvalNode],
) -> Result<LeanStructuralScc, BounceReason> {
    let single = scc.len() == 1;
    let mut members = BTreeMap::new();
    for node in scc {
        let f = *node
            .as_fn()
            .and_then(|n| fn_map.get(n))
            .ok_or(BounceReason::NotAFunction)?;
        let function = || f.name.clone();
        let Some(RecursionClass::Structural { param_index, .. }) = core.fn_recursion.get(&f.name)
        else {
            return Err(BounceReason::NotStructural { function: function() });
        };
        if f.is_partial || f.decreases.is_some() {
            return Err(BounceReason::NotStructural { function: function() });
        }
        if !single && (f.requires.is_some() || !f.generic_params.is_empty()) {
            return Err(BounceReason::GenericOrGuarded { function: function() });
        }
        members.insert(f.name.as_str(), (f, *param_index));
    }
    let Some((&first, _)) = members.first_key_value() else {
        return Err(BounceReason::NotAFunction);
    };
    let params: Vec<&TypeExpr> = members.values().map(|(f, i)| &f.params[*i].ty).collect();
    let binders = if single {
        families.single_parameter(params[0])
    } else {
        families.one_family(&params).map(|heads| BinderRules { heads, at: false })
    }
    .ok_or_else(|| BounceReason::ParameterFamily { function: first.to_owned() })?;
    let targets: BTreeMap<&str, usize> = members.iter().map(|(&n, &(_, i))| (n, i)).collect();
    for &(f, i) in members.values() {
        let rules = StructuralRules { function: &f.name, targets: &targets, binders, single };
        let param = f.params[i].id;
        if single {
            lean_structural_calls(&f.body, &Below::of_parameter(param), false, rules)?;
        } else {
            lean_structural_member(f, param, rules)?;
        }
    }
    Ok(LeanStructuralScc {
        members: targets.iter().map(|(&n, &i)| (n.to_owned(), i)).collect(),
    })
}

/// The shape that rule 2 of the Lean structural classification requires of a function body.
pub struct StructuralMatch<'a> {
    /// The irrefutable `let` expressions that lead the body, outermost first.
    pub lets: Vec<&'a Expr>,
    /// The arms of the `match` on the decreasing parameter that follows them.
    pub arms: &'a [(Pat, Expr)],
}

impl<'a> StructuralMatch<'a> {
    /// The shape of `body` for the decreasing parameter `param`, when it has one.
    #[must_use]
    pub fn of(body: &'a Expr, param: u32) -> Option<Self> {
        let mut lets = Vec::new();
        let mut e = body;
        loop {
            match e {
                Expr::Let { pat, body, .. } if pat_is_irrefutable_simple(pat) => {
                    lets.push(e);
                    e = body;
                }
                Expr::Match { scrutinee, arms, .. }
                    if matches!(scrutinee.as_ref(), Expr::Var(v, _) if v.id == param) =>
                {
                    return Some(Self { lets, arms });
                }
                _ => return None,
            }
        }
    }
}

/// What rules 4 to 6 of [`classify_lean_structural_scc`] need to know about a component.
#[derive(Clone, Copy)]
struct StructuralRules<'a> {
    /// The member under inspection.
    function: &'a str,
    /// The decreasing parameter index of every member.
    targets: &'a BTreeMap<&'a str, usize>,
    binders: BinderRules,
    /// Whether the component is a single function.
    single: bool,
}

/// Which binders of an arm pattern denote strict subterms, besides those of rule 5.
#[derive(Clone, Copy)]
struct BinderRules {
    /// The binders inside a `List` element pattern.
    heads: bool,
    /// The variable of an `@` pattern below a constructor.
    at: bool,
}

/// The variables that Lean eliminates at one position of a function body.
#[derive(Clone, Default)]
struct Below {
    /// Strict subterms of the decreasing parameter.
    strict: StrictSet,
    /// The decreasing parameter, where a `match` on it still yields strict subterms.
    parameter: Option<u32>,
    /// Variables whose own `match` holds this position.
    matched: StrictSet,
}

impl Below {
    fn of_parameter(param: u32) -> Self {
        Self { parameter: Some(param), ..Self::default() }
    }

    /// Whether a `match` on the variable `id` yields strict subterms.
    fn eliminates(&self, id: u32) -> bool {
        !self.matched.contains(&id) && (self.parameter == Some(id) || self.strict.contains(&id))
    }

    /// This position below a pattern on the variable `id`.
    fn destructured(&self, id: u32) -> Self {
        let mut out = self.clone();
        out.strict.remove(&id);
        out.parameter = out.parameter.filter(|&p| p != id);
        out
    }
}

/// Rules 2 and 4 to 6 of [`classify_lean_structural_scc`] for the member `f`, whose decreasing
/// parameter is `param`.
fn lean_structural_member(
    f: &FnDecl,
    param: u32,
    rules: StructuralRules<'_>,
) -> Result<(), BounceReason> {
    let shape = || BounceReason::BodyShape { function: f.name.clone() };
    let StructuralMatch { lets, arms } = StructuralMatch::of(&f.body, param).ok_or_else(shape)?;
    let mut outer = BTreeSet::new();
    for l in &lets {
        let Expr::Let { pat, value, .. } = l else {
            return Err(shape());
        };
        pat_names(pat, &mut outer);
        expr_names(value, &mut outer);
        lean_structural_calls(value, &Below::default(), false, rules)?;
    }
    for (pat, arm) in arms {
        let mut bound = BTreeSet::new();
        pat_names(pat, &mut bound);
        if !bound.is_disjoint(&outer) {
            return Err(shape());
        }
        let mut below = Below::default();
        arm_binders(pat, false, rules.binders, &mut below.strict);
        lean_structural_calls(arm, &below, false, rules)?;
    }
    Ok(())
}

/// Adds the names that `pat` binds or compares with to `out`.
fn pat_names(pat: &Pat, out: &mut BTreeSet<String>) {
    let add = |v: &crate::lang::core_ir::VarId, out: &mut BTreeSet<String>| {
        out.insert(v.name_hint.clone());
    };
    match pat {
        Pat::Bind(v) | Pat::EqVar(v) => add(v, out),
        Pat::At(v, p) => {
            add(v, out);
            pat_names(p, out);
        }
        Pat::Tuple(a, b) | Pat::Or(a, b) => {
            pat_names(a, out);
            pat_names(b, out);
        }
        Pat::Some(p) | Pat::Ok(p) | Pat::Err(p) | Pat::ListSingle(p) => pat_names(p, out),
        Pat::ListCons { head, tail } => {
            pat_names(head, out);
            pat_names(tail, out);
        }
        Pat::Ctor { args, .. } => args.iter().for_each(|a| pat_names(a, out)),
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
            for f in fields {
                match f {
                    FieldPat::Named(_, p) => pat_names(p, out),
                    FieldPat::Shorthand(v) => add(v, out),
                    FieldPat::Rest => {}
                }
            }
        }
        Pat::Bits(bfs) => {
            for bf in bfs {
                if let BitField::Var { name, .. } = bf {
                    add(name, out);
                }
            }
        }
        Pat::Wild
        | Pat::Int(_)
        | Pat::BigZ(_)
        | Pat::U256(_)
        | Pat::Float(_, _)
        | Pat::Bool(_)
        | Pat::Str(_)
        | Pat::None
        | Pat::ListEmpty => {}
    }
}

/// The names of the variables that `expr` reads or binds.
fn expr_names(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Var(v, _) => {
            out.insert(v.name_hint.clone());
        }
        Expr::Const(name, _) | Expr::ConstParam { name, .. } => {
            out.insert(name.clone());
        }
        Expr::Let { pat, .. } | Expr::IsPat { pat, .. } => pat_names(pat, out),
        Expr::Match { arms, .. } => arms.iter().for_each(|(pat, _)| pat_names(pat, out)),
        Expr::ListFold { acc_var, elem_var, .. } => {
            out.extend([acc_var.name_hint.clone(), elem_var.name_hint.clone()]);
        }
        Expr::Quantifier { var, list_id, .. } => {
            out.extend([var.name_hint.clone(), list_id.name_hint.clone()]);
        }
        Expr::TemporalMatch { s1, mid, s2, clauses, .. } => {
            out.extend([
                s1.name_hint.clone(),
                mid.name_hint.clone(),
                s2.name_hint.clone(),
            ]);
            for clause in clauses {
                match clause {
                    super::core_ir::QueryClause::Requires(_) => {}
                    super::core_ir::QueryClause::RequiresForall { var, list_id, .. } => {
                        out.extend([var.name_hint.clone(), list_id.name_hint.clone()]);
                    }
                    super::core_ir::QueryClause::Let(pat, _) => pat_names(pat, out),
                }
            }
        }
        _ => {}
    }
    super::core_ir::for_each_child(expr, &mut |child| expr_names(child, out));
}

/// The binders of the arm pattern `pat` that denote strict subterms of the matched value:
/// those below a constructor. `below` tells whether `pat` itself is below one.
fn arm_binders(pat: &Pat, below: bool, rules: BinderRules, out: &mut StrictSet) {
    match pat {
        Pat::Bind(v) => {
            if below {
                out.insert(v.id);
            }
        }
        Pat::At(v, inner) => {
            if below && rules.at {
                out.insert(v.id);
            }
            arm_binders(inner, below, rules, out);
        }
        Pat::Or(a, b) => {
            let mut sa = StrictSet::new();
            let mut sb = StrictSet::new();
            arm_binders(a, below, rules, &mut sa);
            arm_binders(b, below, rules, &mut sb);
            out.extend(sa.intersection(&sb).copied());
        }
        Pat::Tuple(a, b) => {
            arm_binders(a, true, rules, out);
            arm_binders(b, true, rules, out);
        }
        Pat::Some(p) | Pat::Ok(p) | Pat::Err(p) => arm_binders(p, true, rules, out),
        Pat::ListSingle(p) => {
            if rules.heads {
                arm_binders(p, true, rules, out);
            }
        }
        Pat::ListCons { head, tail } => {
            if rules.heads {
                arm_binders(head, true, rules, out);
            }
            arm_binders(tail, true, rules, out);
        }
        Pat::Ctor { args, .. } => args.iter().for_each(|a| arm_binders(a, true, rules, out)),
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
            for f in fields {
                match f {
                    FieldPat::Named(_, p) => arm_binders(p, true, rules, out),
                    FieldPat::Shorthand(v) => {
                        out.insert(v.id);
                    }
                    FieldPat::Rest => {}
                }
            }
        }
        Pat::Wild
        | Pat::EqVar(_)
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

/// Checks that every call into the component from `expr` passes a strict subterm of `below` as
/// the decreasing argument of the callee, and that none is at a `banned` position.
fn lean_structural_calls(
    expr: &Expr,
    below: &Below,
    banned: bool,
    rules: StructuralRules<'_>,
) -> Result<(), BounceReason> {
    if let Some(node) = EvalNode::entered_by(expr)
        && let Some((&callee, &index)) = node.as_fn().and_then(|n| rules.targets.get_key_value(n))
    {
        let (function, callee) = (rules.function.to_owned(), callee.to_owned());
        if banned {
            return Err(BounceReason::HiddenCall { function, callee });
        }
        let decreases = matches!(
            expr,
            Expr::Call { target: CalleeTarget::Fn(_), args, .. }
                if matches!(args.get(index), Some(Expr::Var(v, _)) if below.strict.contains(&v.id))
        );
        if !decreases {
            return Err(BounceReason::NotBelow { function, callee });
        }
    }
    match expr {
        Expr::Match { scrutinee, arms, .. } => {
            if let Expr::Var(v, _) = scrutinee.as_ref()
                && below.eliminates(v.id)
            {
                if rules.single {
                    let mut opaque = below.clone();
                    opaque.matched.insert(v.id);
                    if arms
                        .iter()
                        .all(|(_, arm)| lean_structural_calls(arm, &opaque, banned, rules).is_ok())
                    {
                        return Ok(());
                    }
                }
                let outer = below.destructured(v.id);
                return arms.iter().try_for_each(|(pat, arm)| {
                    let mut inner = outer.clone();
                    arm_binders(pat, false, rules.binders, &mut inner.strict);
                    lean_structural_calls(arm, &inner, banned, rules)
                });
            }
        }
        Expr::Let { pat, value, body, .. } => {
            if let Expr::Var(v, _) = value.as_ref()
                && below.eliminates(v.id)
            {
                let inner = match pat {
                    Pat::Bind(alias) if rules.single && below.strict.contains(&v.id) => {
                        let mut inner = below.clone();
                        inner.strict.insert(alias.id);
                        inner
                    }
                    Pat::Bind(_) | Pat::Wild => below.clone(),
                    _ if rules.single => below.clone(),
                    _ => below.destructured(v.id),
                };
                return lean_structural_calls(body, &inner, banned, rules);
            }
        }
        _ => {}
    }
    let banned = banned
        || matches!(
            expr,
            Expr::Quantifier { .. } | Expr::TemporalMatch { .. } | Expr::MachineRun { .. }
        )
        || (!rules.single && matches!(expr, Expr::ListFold { .. }));
    let mut result = Ok(());
    super::core_ir::for_each_child(expr, &mut |child| {
        if result.is_ok() {
            result = lean_structural_calls(child, below, banned, rules);
        }
    });
    result
}

/// The recursive families of data declarations: the strongly connected components of the
/// reference graph of `enum`s and `struct`s that hold a cycle.
struct DataFamilies<'a> {
    family: BTreeMap<&'a str, usize>,
    fields: Vec<Vec<&'a TypeExpr>>,
}

impl<'a> DataFamilies<'a> {
    fn of(core: &'a CoreProgramData) -> Self {
        let mut decl_fields: BTreeMap<&str, Vec<&TypeExpr>> = BTreeMap::new();
        for s in &core.structs {
            decl_fields.insert(&s.name, s.fields.iter().map(|f| &f.ty).collect());
        }
        for e in &core.enums {
            let fields = e.variants.iter().flat_map(|v| match &v.kind {
                VariantKind::Unit => Vec::new(),
                VariantKind::Tuple(ts) => ts.iter().collect(),
                VariantKind::Struct(fs) => fs.iter().map(|f| &f.ty).collect(),
            });
            decl_fields.insert(&e.name, fields.collect());
        }
        let graph: BTreeMap<&str, BTreeSet<&str>> = decl_fields
            .iter()
            .map(|(&name, fields)| {
                let mut refs = BTreeSet::new();
                for ty in fields {
                    for_each_subtype(ty, &mut |t| {
                        if let TypeExpr::Named(n, _) = t
                            && let Some((&decl, _)) = decl_fields.get_key_value(n.as_str())
                        {
                            refs.insert(decl);
                        }
                    });
                }
                (name, refs)
            })
            .collect();
        let nodes: Vec<&str> = graph.keys().copied().collect();
        let mut family = BTreeMap::new();
        let mut fields = Vec::new();
        for scc in tarjan_scc(&nodes, &graph) {
            if scc.len() > 1 || graph[scc[0]].contains(scc[0]) {
                family.extend(scc.iter().map(|&n| (n, fields.len())));
                fields.push(scc.iter().flat_map(|n| decl_fields[n].iter().copied()).collect());
            }
        }
        Self { family, fields }
    }

    /// Rule 3 of [`classify_lean_structural_scc`] for the decreasing parameter types `params`:
    /// `None` when they break it, and otherwise whether a binder inside a `List` element
    /// pattern is a strict subterm, which it is not in a plain `List` component.
    fn one_family(&self, params: &[&TypeExpr]) -> Option<bool> {
        let named = params.iter().find_map(|ty| match ty {
            TypeExpr::Named(n, _) => Some(self.family.get(n.as_str()).copied()),
            _ => None,
        });
        let Some(family) = named else {
            let plain = matches!(params[0], TypeExpr::List(_))
                && params.iter().all(|ty| *ty == params[0]);
            return plain.then_some(false);
        };
        let family = family?;
        let in_family = |ty: &TypeExpr| {
            matches!(ty, TypeExpr::Named(n, args)
                if args.is_empty() && self.family.get(n.as_str()) == Some(&family))
        };
        let held = params.iter().all(|&ty| match ty {
            TypeExpr::Named(..) => in_family(ty),
            TypeExpr::List(_) | TypeExpr::Option(_) => {
                let mut recursive = false;
                for_each_subtype(ty, &mut |t| recursive |= in_family(t));
                let mut held = false;
                for field in &self.fields[family] {
                    for_each_subtype(field, &mut |t| held |= t == ty);
                }
                recursive && held
            }
            _ => false,
        });
        held.then_some(true)
    }

    /// Rule 3 of [`classify_lean_structural_scc`] for the decreasing parameter type `ty` of a
    /// single function.
    fn single_parameter(&self, ty: &TypeExpr) -> Option<BinderRules> {
        match ty {
            TypeExpr::List(_) => Some(BinderRules { heads: true, at: true }),
            TypeExpr::Named(n, _) if self.family.contains_key(n.as_str()) => {
                Some(BinderRules { heads: true, at: false })
            }
            _ => None,
        }
    }
}

/// Calls `f` on `ty` and on every type inside it.
fn for_each_subtype<'a>(ty: &'a TypeExpr, f: &mut impl FnMut(&'a TypeExpr)) {
    f(ty);
    match ty {
        TypeExpr::Option(t)
        | TypeExpr::List(t)
        | TypeExpr::Trace(t)
        | TypeExpr::Set(t)
        | TypeExpr::Pool(t)
        | TypeExpr::MachineStates(t, _) => for_each_subtype(t, f),
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
            for_each_subtype(a, f);
            for_each_subtype(b, f);
        }
        TypeExpr::Named(_, args) => args.iter().for_each(|a| for_each_subtype(a, f)),
        _ => {}
    }
}

#[doc(hidden)]
#[must_use]
pub fn tarjan_scc<N: Ord + Clone>(
    nodes: &[N],
    graph: &BTreeMap<N, BTreeSet<N>>,
) -> Vec<Vec<N>> {
    struct State<'a, N> {
        index: usize,
        indices: BTreeMap<&'a N, usize>,
        lowlink: BTreeMap<&'a N, usize>,
        on_stack: BTreeSet<&'a N>,
        stack: Vec<&'a N>,
        sccs: Vec<Vec<N>>,
    }

    fn strongconnect<'a, N: Ord + Clone>(
        v: &'a N,
        graph: &'a BTreeMap<N, BTreeSet<N>>,
        st: &mut State<'a, N>,
    ) {
        st.indices.insert(v, st.index);
        st.lowlink.insert(v, st.index);
        st.index += 1;
        st.stack.push(v);
        st.on_stack.insert(v);

        if let Some(neighbors) = graph.get(v) {
            for ws in neighbors {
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
                scc.push(w.clone());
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
        if !st.indices.contains_key(n) {
            strongconnect(n, graph, &mut st);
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

/// Computes syntactic rule-pair overlap summaries purely on Core-IR (without invoking SMT lowering).
///
/// Marks a pair `(r, s)` disjoint when [`super::core_nodes::rules_provably_disjoint`] succeeds
/// (same else-twin family, distinct typestate `From`, or disjoint tape patterns) or when their
/// leading `WhereClause::Requires` guards syntactically contradict on shared tape/state bindings.
pub(crate) fn compute_syntactic_overlaps(
    data: &CoreProgramData,
) -> super::core_ir::OverlapSummary {
    let mut overlaps = super::core_ir::OverlapSummary::default();
    for m in &data.machines {
        for (i, r) in m.rules.iter().enumerate() {
            if r.input.is_some() || r.has_input_parens {
                continue;
            }
            for s in &m.rules[i + 1..] {
                if s.input.is_some() || s.has_input_parens {
                    continue;
                }
                if super::core_nodes::rules_provably_disjoint(r, s)
                    || guards_syntactically_contradict(r, s)
                {
                    overlaps.proven_disjoint += 1;
                } else {
                    overlaps
                        .unresolved
                        .push(format!("{}: {} <-> {}", m.name, r.name, s.name));
                }
            }
        }
    }
    overlaps
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum SynAtom {
    False,
    Not(Box<SynAtom>),
    Cmp(super::ast::BinOp, SynVal, SynVal),
    Raw(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum SynVal {
    Tape(String),
    Int(i128),
    Bool(bool),
    Str(String),
    Raw(String),
}

fn rule_var_bindings(r: &super::core_nodes::CoreRule) -> BTreeMap<super::core_nodes::VarId, String> {
    let mut map = BTreeMap::new();
    for d in &r.diffs {
        match &d.pat {
            super::core_nodes::CorePat::Bind(v) | super::core_nodes::CorePat::At(v, _) => {
                map.insert(v.clone(), format!("tape:{}", d.tape));
            }
            _ => {}
        }
    }
    if let Some(st) = &r.state_trans {
        match &st.from {
            super::core_nodes::StatePat::Unit(_) => {}
            super::core_nodes::StatePat::Tuple(_, ps) => {
                for (idx, p) in ps.iter().enumerate() {
                    if let super::core_nodes::CorePat::Bind(v)
                    | super::core_nodes::CorePat::At(v, _) = p
                    {
                        map.insert(v.clone(), format!("state#{idx}"));
                    }
                }
            }
            super::core_nodes::StatePat::Struct(_, fs) => {
                for fp in fs {
                    if let super::core_nodes::FieldPat::Named(k, p) = fp
                        && let super::core_nodes::CorePat::Bind(v)
                        | super::core_nodes::CorePat::At(v, _) = p
                    {
                        map.insert(v.clone(), format!("state.{k}"));
                    }
                }
            }
        }
    }
    map
}

fn syn_val(e: &Expr, env: &BTreeMap<super::core_nodes::VarId, String>) -> Option<SynVal> {
    match e {
        Expr::Var(v, _) => env.get(v).cloned().map(SynVal::Tape),
        Expr::Int(n, _) => Some(SynVal::Int(*n)),
        Expr::Bool(b, _) => Some(SynVal::Bool(*b)),
        Expr::Str(s, _) => Some(SynVal::Str(s.clone())),
        Expr::Const(c, _) => Some(SynVal::Raw(format!("const:{c}"))),
        Expr::Unary {
            op: super::ast::UnOp::Neg,
            expr,
            ..
        } => match expr.as_ref() {
            Expr::Int(n, _) => n.checked_neg().map(SynVal::Int),
            _ => None,
        },
        _ => None,
    }
}

fn collect_guard_atoms(
    e: &Expr,
    env: &BTreeMap<super::core_nodes::VarId, String>,
    out: &mut Vec<SynAtom>,
) {
    use super::ast::{BinOp, UnOp};
    match e {
        Expr::Bool(false, _) => out.push(SynAtom::False),
        Expr::Bool(true, _) => {}
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } => {
            collect_guard_atoms(lhs, env, out);
            collect_guard_atoms(rhs, env, out);
        }
        Expr::Unary {
            op: UnOp::Not,
            expr,
            ..
        } => {
            let mut inner = Vec::new();
            collect_guard_atoms(expr, env, &mut inner);
            if inner.len() == 1 {
                let atom = inner.remove(0);
                match atom {
                    SynAtom::Not(inner_atom) => out.push(*inner_atom),
                    SynAtom::Cmp(op, l, r) => {
                        let neg = match op {
                            BinOp::Eq => Some(BinOp::Ne),
                            BinOp::Ne => Some(BinOp::Eq),
                            BinOp::Lt => Some(BinOp::Ge),
                            BinOp::Le => Some(BinOp::Gt),
                            BinOp::Gt => Some(BinOp::Le),
                            BinOp::Ge => Some(BinOp::Lt),
                            _ => None,
                        };
                        if let Some(nop) = neg {
                            out.push(SynAtom::Cmp(nop, l, r));
                        } else {
                            out.push(SynAtom::Not(Box::new(SynAtom::Cmp(op, l, r))));
                        }
                    }
                    other => out.push(SynAtom::Not(Box::new(other))),
                }
            }
        }
        Expr::Binary { op, lhs, rhs, .. }
            if matches!(
                op,
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
            ) =>
        {
            if let (Some(l), Some(r)) = (syn_val(lhs, env), syn_val(rhs, env)) {
                out.push(SynAtom::Cmp(*op, l, r));
            }
        }
        Expr::Var(v, _) => {
            if let Some(name) = env.get(v) {
                out.push(SynAtom::Raw(name.clone()));
            }
        }
        _ => {}
    }
}

fn int_bounds(op: super::ast::BinOp, v: &SynVal, k: i128) -> Option<(&SynVal, Option<i128>, Option<i128>)> {
    use super::ast::BinOp;
    match op {
        BinOp::Eq => Some((v, Some(k), Some(k))),
        BinOp::Lt => k.checked_sub(1).map(|hi| (v, None, Some(hi))),
        BinOp::Le => Some((v, None, Some(k))),
        BinOp::Gt => k.checked_add(1).map(|lo| (v, Some(lo), None)),
        BinOp::Ge => Some((v, Some(k), None)),
        _ => None,
    }
}

fn flip_cmp(op: super::ast::BinOp) -> super::ast::BinOp {
    use super::ast::BinOp;
    match op {
        BinOp::Lt => BinOp::Gt,
        BinOp::Le => BinOp::Ge,
        BinOp::Gt => BinOp::Lt,
        BinOp::Ge => BinOp::Le,
        other => other,
    }
}

fn atom_interval(a: &SynAtom) -> Option<(&SynVal, Option<i128>, Option<i128>)> {
    let SynAtom::Cmp(op, l, r) = a else {
        return None;
    };
    if let SynVal::Int(k) = r {
        int_bounds(*op, l, *k)
    } else if let SynVal::Int(k) = l {
        int_bounds(flip_cmp(*op), r, *k)
    } else {
        None
    }
}

fn syn_atoms_contradict(a: &SynAtom, b: &SynAtom) -> bool {
    use super::ast::BinOp;
    if matches!(a, SynAtom::False) || matches!(b, SynAtom::False) {
        return true;
    }
    if matches!(a, SynAtom::Not(inner) if inner.as_ref() == b)
        || matches!(b, SynAtom::Not(inner) if inner.as_ref() == a)
    {
        return true;
    }
    if let (SynAtom::Cmp(op1, l1, r1), SynAtom::Cmp(op2, l2, r2)) = (a, b) {
        if ((l1 == l2 && r1 == r2) || (l1 == r2 && r1 == l2))
            && matches!((op1, op2), (BinOp::Eq, BinOp::Ne) | (BinOp::Ne, BinOp::Eq))
        {
            return true;
        }
        if *op1 == BinOp::Eq && *op2 == BinOp::Eq {
            fn norm<'a>(l: &'a SynVal, r: &'a SynVal) -> Option<(&'a SynVal, &'a SynVal)> {
                match (l, r) {
                    (SynVal::Tape(_), SynVal::Int(_) | SynVal::Bool(_) | SynVal::Str(_)) => {
                        Some((l, r))
                    }
                    (SynVal::Int(_) | SynVal::Bool(_) | SynVal::Str(_), SynVal::Tape(_)) => {
                        Some((r, l))
                    }
                    _ => None,
                }
            }
            if let (Some((t1, c1)), Some((t2, c2))) = (norm(l1, r1), norm(l2, r2))
                && t1 == t2
                && c1 != c2
            {
                return true;
            }
        }
    }
    if let (Some((v1, lo1, hi1)), Some((v2, lo2, hi2))) = (atom_interval(a), atom_interval(b))
        && v1 == v2
    {
        let lo = match (lo1, lo2) {
            (Some(x), Some(y)) => Some(x.max(y)),
            (x, y) => x.or(y),
        };
        let hi = match (hi1, hi2) {
            (Some(x), Some(y)) => Some(x.min(y)),
            (x, y) => x.or(y),
        };
        if let (Some(lo), Some(hi)) = (lo, hi)
            && lo > hi
        {
            return true;
        }
    }
    false
}

fn guards_syntactically_contradict(
    r: &super::core_nodes::CoreRule,
    s: &super::core_nodes::CoreRule,
) -> bool {
    let mut atoms = Vec::new();
    for rule in [r, s] {
        let env = rule_var_bindings(rule);
        for wc in &rule.where_clauses {
            match wc {
                super::core_nodes::WhereClause::Requires(e) => {
                    collect_guard_atoms(e, &env, &mut atoms);
                }
                super::core_nodes::WhereClause::Let(..)
                | super::core_nodes::WhereClause::Emit(..) => break,
            }
        }
    }
    if atoms.iter().any(|a| matches!(a, SynAtom::False)) {
        return true;
    }
    for (i, a) in atoms.iter().enumerate() {
        for b in &atoms[i + 1..] {
            if syn_atoms_contradict(a, b) {
                return true;
            }
        }
    }
    false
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
                "elaborate",
                "eval",
                "eval_base",
                "helpers",
                "kayo_lang_ir::core_ast",
                "kayo_regex::ast",
                "kayo_regex::regex",
                "limits",
                "lower_to_core",
                "main",
                "syntax",
                "tyforms",
                "usefulness",
                "verify"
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
    fn cycle_through_partial_refused() {
        for fns in [
            "fn a(t: Tree) -> Int { p(t) } partial fn p(t: Tree) -> Int { a(t) }",
            "fn a(t: Tree) -> Int { match t { Tree::Leaf => 0, Tree::Node(l, _) => p(l) } }
             partial fn p(t: Tree) -> Int { a(Tree::Node(t, t)) }",
            "fn a(t: Tree) -> Int { b(t) } fn b(t: Tree) -> Int { p(t) } partial fn p(t: Tree) -> Int { a(t) }",
        ] {
            assert_refused(&format!("{TREE}{fns}"));
        }
    }

    const TREE: &str = "enum Tree { Leaf, Node(Tree, Tree) }\n";

    #[test]
    fn every_parameter_assignment_is_tried() {
        let swapped = |g_args: &str| {
            format!(
                "{TREE}
                 fn f(a: Tree, b: Tree) -> Int {{ match a {{ Tree::Leaf => 0, Tree::Node(x, _) => match b {{ Tree::Leaf => 0, Tree::Node(y, _) => g(y, x) }} }} }}
                 fn g(a: Tree, b: Tree) -> Int {{ match a {{ Tree::Leaf => 0, Tree::Node(x, _) => match b {{ Tree::Leaf => 0, Tree::Node(y, _) => f({g_args}) }} }} }}"
            )
        };
        let core = crate::lang::elaborate_spec(&swapped("y, x")).expect("f on `a`, g on `b`");
        let index = |name: &str| match &core.fn_recursion[name] {
            RecursionClass::Structural { param_index, .. } => *param_index,
            other => panic!("{name}: {other:?}"),
        };
        assert_ne!(index("f"), index("g"));
        assert_refused(&swapped("b, a"));
        assert_refused(&swapped("a, b"));
    }

    #[test]
    fn contracts_are_on_the_cycle() {
        for fns in [
            "fn f(t: Tree) -> Int requires f(t) == 0 { match t { Tree::Leaf => 0, Tree::Node(l, _) => f(l) } }",
            "fn f(t: Tree) -> Int requires g(t) == 0 { match t { Tree::Leaf => 0, Tree::Node(l, _) => g(l) } }
             fn g(t: Tree) -> Int { match t { Tree::Leaf => 0, Tree::Node(l, _) => f(l) } }",
            "#[decreases(n)] fn f(n: U64) -> U64 requires f(n) == 0 { if n == 0 { 0 } else { f(n - 1) } }",
            "#[decreases(f(n))] fn f(n: U64) -> U64 { if n == 0 { 0 } else { f(n - 1) } }",
            "#[decreases(f(n))] fn f(n: U64) -> U64 { n }",
        ] {
            assert_refused(&format!("{TREE}{fns}"));
        }
        let core = crate::lang::elaborate_spec(&format!(
            "{TREE}
             fn size(t: Tree) -> U64 {{ match t {{ Tree::Leaf => 0, Tree::Node(l, r) => 1 + size(l) + size(r) }} }}
             fn small(t: Tree) -> Bool requires size(t) < 9 {{ true }}
             #[decreases(size(t))] fn spine(t: Tree) -> Tree requires small(t) {{ match t {{ Tree::Leaf => t, Tree::Node(l, _) => spine(l) }} }}
             fn full(t: Tree) -> Bool requires match t {{ Tree::Leaf => true, Tree::Node(l, _) => full(l) }} {{ true }}"
        ))
        .expect("contracts that decrease or leave the cycle");
        assert_eq!(core.fn_recursion["spine"], RecursionClass::Measure);
        assert!(matches!(core.fn_recursion["full"], RecursionClass::Structural { .. }));
    }

    #[test]
    fn grammars_and_scanners_are_on_the_cycle() {
        const GUARDED: &str = "enum E { Num(Int) }
             grammar G : Str <-> E { token Num : Int = \"[0-9]+\"; Num(n) <-> E::Num(n) where { requires f(n) == 0; }; }\n";
        for fns in [
            "fn f(n: Int) -> Int { match G_parse_str(\"1\") { Option::Some(_) => 0, Option::None => n } }",
            "#[decreases(n)] fn f(n: Int) -> Int { match G_parse_str(\"1\") { Option::Some(_) => 0, Option::None => n } }",
            "fn f(n: Int) -> Int { match G_unparse(E::Num(n)) == \"1\" { true => 0, false => n } }",
        ] {
            assert_refused(&format!("{GUARDED}{fns}"));
        }
        for fns in [
            "partial fn f(n: Int) -> Int { match G_parse_str(\"1\") { Option::Some(_) => 0, Option::None => n } }",
            "fn f(n: Int) -> Int { n }
             fn parses(s: Str) -> Bool { match G_parse_str(s) { Option::Some(_) => true, Option::None => false } }",
            "fn f(n: Int) -> Int { if List::len(G_lex(\"1\")) == 1 { 0 } else { n } }",
        ] {
            crate::lang::elaborate_spec(&format!("{GUARDED}{fns}")).expect(fns);
        }

        let scanned = |guard: &str, user: &str| {
            format!(
                "enum Tok {{ A }} enum Ast {{ A }}
                 machine Scan {{
                     tapes {{ src: Str, pos: U64, tokens: List<Tok>, }}
                     states {{ Run, terminal Eof }}
                     rule stop: Run -> Eof {{ tokens: ts => List::push(ts, Tok::A), }} where {{ requires {guard}; }}
                 }}
                 grammar G : Scan <-> Ast {{ Tok::A <-> Ast::A; }}
                 fn f(n: Int) -> Int {{ {user} }}"
            )
        };
        let lexes = "if List::len(G_lex(\"1\")) == 1 { 0 } else { n }";
        crate::lang::elaborate_spec(&scanned("f(0) == 0", "n")).expect("acyclic scanner");
        crate::lang::elaborate_spec(&scanned("true", lexes)).expect("acyclic lexer call");
        assert_refused(&scanned("f(0) == 0", lexes));
    }

    #[test]
    fn constants_are_on_the_cycle() {
        for (src, code) in [
            ("const C: U64 = f(1);\n#[decreases(C)] fn f(n: U64) -> U64 { if n == 0 { 0 } else { f(n - 1) } }", "cyclic-const"),
            ("const C: U64 = f(1);\nfn f(n: U64) -> U64 { if n == 0 { 0 } else { C } }", "cyclic-const"),
        ] {
            let err = crate::lang::elaborate_spec(src).expect_err(src);
            assert_eq!(err.refusal_code(), Some(code), "{src}");
        }
        crate::lang::elaborate_spec("const C: U64 = f(1);\nfn f(n: U64) -> U64 { n }\nfn g(n: U64) -> U64 { f(n) + C }")
            .expect("acyclic constant");
    }

    #[test]
    fn total_functions_may_call_partial_ones_outside_a_cycle() {
        let core = crate::lang::elaborate_spec(
            "enum Tree { Leaf, Node(Tree, Tree) }
             partial fn p(t: Tree) -> Int { q(t) }
             partial fn q(t: Tree) -> Int { p(t) }
             fn a(t: Tree) -> Int { p(t) }
             fn even(t: Tree) -> Bool { match t { Tree::Leaf => a(t) == 0, Tree::Node(l, _) => odd(l) } }
             fn odd(t: Tree) -> Bool { match t { Tree::Leaf => false, Tree::Node(_, r) => even(r) } }",
        )
        .expect("partial callees outside the cycle");
        assert_eq!(core.fn_recursion["a"], RecursionClass::NonRec);
        assert_eq!(core.fn_recursion["p"], RecursionClass::DeclaredPartial);
        assert!(matches!(core.fn_recursion["even"], RecursionClass::Structural { .. }));
    }

    #[test]
    fn lean_structural_components_pass_the_six_core_rules() {
        let members = |fns: &str| -> Vec<Vec<String>> {
            let src = format!(
                "enum Tree {{ Leaf, Node(Tree, Tree), Kids(List<Tree>) }}
                 partial fn spin(n: Int) -> Int {{ if n <= 0 {{ 0 }} else {{ spin(n - 1) }} }}
                 {fns}"
            );
            let core = crate::lang::elaborate_spec(&src).expect("elaborate");
            let sccs = core.lean_structural_sccs().iter();
            sccs.map(|scc| scc.members.iter().map(|(n, _)| n.clone()).collect()).collect()
        };
        let g = "fn g(ts: List<Tree>, k: Int) -> Int { match ts { [] => k, [h, t @ ..] => f(k, h) + g(t, k) } }";
        for (f, accepted) in [
            ("fn f(k: Int, t: Tree) -> Int { match t { Tree::Kids(ts) => g(ts, k), _ => spin(k) } }", true),
            ("fn f(k: Int, t: Tree) -> Int { let j = k; match t { Tree::Kids(ts) => g(ts, j), _ => 0 } }", true),
            ("fn f(k: Int, t: Tree) -> Int { let ts = k; match t { Tree::Kids(ts) => g(ts, k), _ => 0 } }", false),
            ("fn f(k: Int, t: Tree) -> Int { if k == 0 { 0 } else { match t { Tree::Kids(ts) => g(ts, k), _ => 0 } } }", false),
            ("fn f(k: Int, t: Tree) -> Int { match t { Tree::Kids(ts) => List::fold(ts, 0, |acc, x| acc + f(k, x)) + g(ts, k), _ => 0 } }", false),
            ("fn f(k: Int, t: Tree) -> Int requires k >= 0 { match t { Tree::Kids(ts) => g(ts, k), _ => 0 } }", false),
        ] {
            let expected: Vec<Vec<String>> = if accepted {
                vec![vec!["f".to_owned(), "g".to_owned()]]
            } else {
                Vec::new()
            };
            assert_eq!(members(&format!("{f}\n{g}")), expected, "{f}");
        }
        assert_eq!(
            members("fn solo(t: Tree) -> Int { match t { Tree::Node(l, _) => solo(l), _ => 0 } }"),
            Vec::<Vec<String>>::new()
        );
    }

    #[test]
    fn enum_shadow_refused() {
        assert_refused(
            "enum Peano { Z, S(Peano) }
             fn h(n: Peano) -> U8 { let n = Peano::S(n); match n { Peano::Z => 0, Peano::S(m) => h(m) } }",
        );
    }

    #[test]
    fn hoisted_let_name_collision_covers_const_quantifier_and_temporal_match() {
        let members = |src: &str| -> Vec<Vec<String>> {
            let core = crate::lang::elaborate_spec(src).expect("elaborate");
            core.lean_structural_sccs()
                .iter()
                .map(|scc| scc.members.iter().map(|(n, _)| n.clone()).collect())
                .collect()
        };

        let const_collide = "enum Tree { Leaf, Kids(List<Tree>) }
            const ts: Int = 1;
            fn f(t: Tree) -> Int { let y = ts; match t { Tree::Kids(ts) => g(ts) + y, _ => 0 } }
            fn g(xs: List<Tree>) -> Int { match xs { [] => 0, [h, tl @ ..] => f(h) + g(tl) } }";
        assert!(members(const_collide).is_empty(), "const name collides with arm binder");

        let quant_collide = "enum Tree { Leaf, Kids(List<Tree>) }
            fn f(ts: List<Int>, t: Tree) -> Int {
                let ok = (forall e in ts. e >= 0);
                match t { Tree::Kids(ts) => if ok { g(ts) } else { 0 }, _ => 0 }
            }
            fn g(xs: List<Tree>) -> Int { match xs { [] => 0, [h, tl @ ..] => f([], h) + g(tl) } }";
        assert!(members(quant_collide).is_empty(), "quantifier list_id collides with arm binder");

        for binder in ["s1", "mid", "s2", "loc", "elem"] {
            let temporal_collide = format!(
                "enum Tree {{ Leaf, Kids(List<Tree>) }}
                 machine M {{ tapes {{ n: Int }} rule tick() {{ n: v => v + 1 }} }}
                 fn f(tr: Trace<M>, t: Tree) -> Int {{
                     let hit = match (tr) {{
                         [.., s1, mid @ .., s2, ..] where {{
                             let loc = 0;
                             requires forall elem in mid. elem.tapes.n >= loc;
                         }} => true,
                         _ => false,
                     }};
                     match t {{ Tree::Kids({binder}) => if hit {{ g(tr, {binder}) }} else {{ 0 }}, _ => 0 }}
                 }}
                 fn g(tr: Trace<M>, xs: List<Tree>) -> Int {{
                     match xs {{ [] => 0, [h, tl @ ..] => f(tr, h) + g(tr, tl) }}
                 }}"
            );
            assert!(
                members(&temporal_collide).is_empty(),
                "temporal match binder `{binder}` collides with arm binder"
            );
        }

        let mut names = std::collections::BTreeSet::new();
        super::expr_names(
            &crate::lang::core_ir::CoreExpr::ConstParam {
                name: "N".to_owned(),
                ty: crate::lang::core_ir::CoreTy::Int(crate::lang::core_ir::IntWidth::Int),
            },
            &mut names,
        );
        assert!(names.contains("N"));
    }
}
