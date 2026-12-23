#![forbid(unsafe_code)]
//! Single-pass static validator and elaborator from surface [`Program`] to sealed [`CoreProgram`].

use super::stage::{
    StageGrammar as CoreGrammar, StageGrammarRule as CoreGrammarRule, StageMachine as CoreMachine,
    StageNonTerm as CoreNonTerm,
};
use crate::lang::ast::DeclNamespace as Ns;
use crate::lang::ast::{
    AttrItem, BinOp, BitField, ElseItem, EnumDecl, Expr, FieldPat, FnDecl, FormatDirective,
    FormatTarget,
    GrammarDeclBlock, GrammarItemDecl, GrammarRhs, LawBody, LawDecl, MachineDecl, MachineItem,
    MappingArm, MappingDecl, Param, Pat, Program, QueryClause, RuleDecl, StateExpr, StatePat,
    StructDecl, TapeDecl, TokenDecl, TokenGroupEntry, TopItem, TypeExpr, WhereClause,
};
use crate::lang::compose::{
    SubmachineContext, check_fn_linearity, check_test_linearity, elaborate_hierarchical_machine,
    rewrite_submachine_inits,
};
use crate::lang::core_ir::{
    CoreFormatDirective, CoreFormatSpec, CoreModule, CoreProgram, CoreTape, CoreTokenSpec,
    GrammarSourceKind, IntWidth,
};
use crate::lang::span::{LangError, Span};
use crate::lang::u256::KayoU256;
use std::collections::{BTreeMap, BTreeSet};

struct PrePass {
    source_fns: BTreeSet<String>,
    world2_names: BTreeSet<String>,
    decl_hooks: BTreeSet<String>,
    machine_names: BTreeSet<String>,
    mapping_names: BTreeSet<String>,
    scanner_machines: BTreeMap<String, MachineDecl>,
    enum_variants: BTreeMap<String, BTreeSet<String>>,
    /// `(effect, op)` pairs annotated `#[functional]`.
    functional_ops: BTreeSet<(String, String)>,
    /// `fn`s whose body or precondition (transitively) is not functional.
    non_functional_fns: BTreeSet<String>,
    /// Rule names that some machine declares with a (transitively) non-functional body.
    non_functional_rules: BTreeSet<String>,
}

fn collect_prepass(program: &Program) -> PrePass {
    let mut pre = PrePass {
        source_fns: BTreeSet::new(),
        world2_names: BTreeSet::new(),
        decl_hooks: BTreeSet::new(),
        machine_names: BTreeSet::new(),
        mapping_names: BTreeSet::new(),
        scanner_machines: BTreeMap::new(),
        enum_variants: BTreeMap::new(),
        functional_ops: BTreeSet::new(),
        non_functional_fns: BTreeSet::new(),
        non_functional_rules: BTreeSet::new(),
    };
    for item in &program.items {
        match item {
            TopItem::Fn(f) => {
                pre.source_fns.insert(f.name.clone());
            }
            TopItem::Law(l) => {
                pre.world2_names.insert(l.name.clone());
            }
            TopItem::Query(q) => {
                pre.world2_names.insert(q.name.clone());
            }
            TopItem::Effect(h) => {
                pre.decl_hooks.insert(h.name.clone());
                for f in h.fns.iter().filter(|f| f.functional) {
                    pre.functional_ops.insert((h.name.clone(), f.name.clone()));
                }
            }
            TopItem::Machine(m) => {
                pre.machine_names.insert(m.name.clone());
                pre.scanner_machines.insert(m.name.clone(), m.clone());
            }
            TopItem::Mapping(m) => {
                pre.mapping_names.insert(m.name.clone());
            }
            TopItem::Enum(e) => {
                let vs = e.variants.iter().map(|v| v.name.clone()).collect();
                pre.enum_variants.insert(e.name.clone(), vs);
            }
            _ => {}
        }
    }
    let fns: Vec<&FnDecl> = program
        .items
        .iter()
        .filter_map(|item| match item {
            TopItem::Fn(f) => Some(f.as_ref()),
            _ => None,
        })
        .collect();
    let rules: Vec<&RuleDecl> = program
        .items
        .iter()
        .flat_map(|item| match item {
            TopItem::Machine(m) => m.items.as_slice(),
            _ => &[],
        })
        .filter_map(|mi| match mi {
            MachineItem::Rule(r) => Some(&**r),
            _ => None,
        })
        .collect();
    loop {
        let fresh: Vec<String> = fns
            .iter()
            .filter(|f| {
                if pre.non_functional_fns.contains(&f.name) {
                    return false;
                }
                !expr_is_functional(&f.body, &pre)
                    || f.requires
                        .as_ref()
                        .is_some_and(|r| !expr_is_functional(r, &pre))
            })
            .map(|f| f.name.clone())
            .collect();
        let fresh_rules: Vec<String> = rules
            .iter()
            .filter(|r| {
                !pre.non_functional_rules.contains(&r.name) && !rule_is_functional(r, &pre)
            })
            .map(|r| r.name.clone())
            .collect();
        if fresh.is_empty() && fresh_rules.is_empty() {
            break;
        }
        pre.non_functional_fns.extend(fresh);
        pre.non_functional_rules.extend(fresh_rules);
    }
    pre
}

fn state_expr_is_functional(st: &StateExpr, pre: &PrePass) -> bool {
    match st {
        StateExpr::Unit(_) => true,
        StateExpr::Tuple(_, xs) => xs.iter().all(|x| expr_is_functional(x, pre)),
        StateExpr::Struct(_, fs) => fs.iter().all(|(_, x)| expr_is_functional(x, pre)),
        StateExpr::If {
            cond,
            then_st,
            else_st,
        } => {
            expr_is_functional(cond, pre)
                && state_expr_is_functional(then_st, pre)
                && state_expr_is_functional(else_st, pre)
        }
        StateExpr::Match { scrutinee, arms } => {
            expr_is_functional(scrutinee, pre)
                && arms.iter().all(|(_, s)| state_expr_is_functional(s, pre))
        }
    }
}

/// `true` when every expression a rule evaluates (clauses, else arms, tape updates, return
/// value and target state) is functional.
fn rule_is_functional(rule: &RuleDecl, pre: &PrePass) -> bool {
    let clauses = rule.where_clauses.iter().all(|wc| match wc {
        WhereClause::Let(_, e, _) | WhereClause::Requires(e, _) | WhereClause::Emit(e, _) => {
            expr_is_functional(e, pre)
        }
        WhereClause::RequiresElse(e, arm, _) | WhereClause::LetElse(_, e, arm, _) => {
            expr_is_functional(e, pre)
                && arm.items.iter().all(|item| match item {
                    ElseItem::Let(_, x, _) | ElseItem::Emit(x, _) | ElseItem::Update(_, x, _) => {
                        expr_is_functional(x, pre)
                    }
                    ElseItem::Goto(st, _) => state_expr_is_functional(st, pre),
                })
        }
    });
    clauses
        && rule
            .diffs
            .iter()
            .filter_map(|d| d.after.as_ref())
            .chain(&rule.ret_expr)
            .all(|e| expr_is_functional(e, pre))
        && rule
            .state_trans
            .as_ref()
            .is_none_or(|st| state_expr_is_functional(&st.to, pre))
}

/// Validate and elaborate a parsed [`Program`] into a sealed [`CoreProgram`].
///
/// # Errors
///
/// Returns [`LangError::Refusal`] with the exact canonical refusal code on any static
/// violation.
pub fn check_and_elaborate(program: &Program) -> Result<CoreProgram, LangError> {
    check_and_elaborate_with_options(program, true)
}

#[expect(
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "top-level single-pass elaborator dispatch"
)]
pub(crate) fn check_and_elaborate_with_options(
    program: &Program,
    build_smt_plan: bool,
) -> Result<CoreProgram, LangError> {
    let max_ast_depth = kayo_budget::HostBudgetLimits::default().ast_depth;
    super::ast::check_ast_depth(program, max_ast_depth)?;
    let desugared = super::desugar::desugar_program(program)?;
    let program = &desugared;
    super::ast::check_ast_depth(program, max_ast_depth)?;
    super::boundary::check_program(program)?;
    let pre = collect_prepass(program);
    let (typed, unresolved) = super::typecheck::check_recovering(program)?;
    let decls = &typed.decls;
    let struct_linearity = &typed.resources;
    super::compose::check_pool_members(program, struct_linearity)?;
    let check_law_resources = |law: &LawDecl| match &law.body {
        LawBody::ForallVal { params, body } => {
            check_fn_linearity(params, body, struct_linearity, decls)
        }
        LawBody::Expr(body) | LawBody::Steps { body, .. } | LawBody::Runs { body, .. } => {
            check_fn_linearity(&[], body, struct_linearity, decls)
        }
    };

    let mut structs: Vec<StructDecl> = Vec::new();
    let mut enums: Vec<EnumDecl> = Vec::new();

    let mut hooks = Vec::new();
    let mut fns: Vec<FnDecl> = Vec::new();
    let mut mappings: Vec<MappingDecl> = Vec::new();
    let mut grammars: Vec<CoreGrammar> = Vec::new();
    let mut machines: Vec<CoreMachine> = Vec::new();
    let mut machine_map: BTreeMap<String, CoreMachine> = BTreeMap::new();
    let mut source_machines: BTreeMap<String, CoreMachine> = BTreeMap::new();
    let mut effect_map: BTreeMap<String, crate::lang::ast::HookDecl> = BTreeMap::new();
    let mut synthesized_machines: BTreeSet<String> = BTreeSet::new();
    let mut synthesized_pools: BTreeSet<String> = BTreeSet::new();
    let mut synthesized_handlers: BTreeSet<String> = BTreeSet::new();

    let mut laws: Vec<LawDecl> = Vec::new();
    let mut queries = Vec::new();
    let mut tape_groups: BTreeMap<String, Vec<CoreTape>> = BTreeMap::new();
    let mut token_groups: BTreeMap<String, Vec<CoreTokenSpec>> = BTreeMap::new();
    let mut decl_modules = program.decl_modules.clone();

    let need_stage_clones = !pre.machine_names.is_empty() || !pre.mapping_names.is_empty();
    let mut deferred_fns: Vec<&FnDecl> = Vec::new();
    let user_fns: Vec<&FnDecl> = program
        .items
        .iter()
        .filter_map(|item| match item {
            TopItem::Fn(f) => Some(f.as_ref()),
            _ => None,
        })
        .collect();
    check_mutual_recursion_measures(&user_fns)?;
    let effect_names: BTreeSet<&str> = program
        .items
        .iter()
        .filter_map(|item| match item {
            TopItem::Effect(h) => Some(h.name.as_str()),
            _ => None,
        })
        .collect();
    let fn_effects = if pre.machine_names.is_empty() {
        BTreeMap::new()
    } else {
        super::compose::fn_effect_summaries(user_fns.iter().copied(), &effect_names)
    };

    for item in &program.items {
        let mut fresh_counter = 0;
        match item {
            TopItem::Import { .. } => {}
            TopItem::Struct(s) => {
                if need_stage_clones {
                    structs.push(s.clone());
                }
            }
            TopItem::Enum(e) => {
                let mut seen = BTreeSet::new();
                for variant in &e.variants {
                    if !seen.insert(&variant.name) {
                        return Err(LangError::refusal(
                            "duplicate-enum-variant",
                            variant.span,
                            format!("duplicate variant `{}` in enum `{}`", variant.name, e.name),
                        ));
                    }
                }
                if need_stage_clones {
                    enums.push(e.clone());
                }
            }
            TopItem::Effect(h) => {
                h.laws.iter().try_for_each(check_law_resources)?;
                if need_stage_clones {
                    effect_map.insert(h.name.clone(), h.clone());
                    hooks.push(h.clone());
                }
            }
            TopItem::Const { value, span, .. } => {
                check_world1_expr(value, &pre.world2_names, &pre.decl_hooks, None, *span)?;
                check_fn_linearity(&[], value, struct_linearity, decls)?;
            }
            TopItem::Fn(f) => {
                if need_stage_clones {
                    check_world1_expr(&f.body, &pre.world2_names, &pre.decl_hooks, None, f.span)?;
                    if let Some(req) = &f.requires {
                        check_world1_expr(req, &pre.world2_names, &pre.decl_hooks, None, f.span)?;
                    }
                    super::compose::check_body_linearity(
                        &f.params,
                        f.decreases.iter().chain(&f.requires),
                        &f.body,
                        struct_linearity,
                        decls,
                    )?;
                    fns.push(f.as_ref().clone());
                } else {
                    deferred_fns.push(f.as_ref());
                }
            }
            TopItem::TapesGroup { name, decls, .. } => {
                tape_groups.insert(name.clone(), expand_tape_decls(decls, &tape_groups)?);
            }
            TopItem::TokensGroup { name, entries, .. } => {
                let mut specs = Vec::new();
                for entry in entries {
                    match entry {
                        TokenGroupEntry::Spread { group, span } => {
                            let Some(base) = token_groups.get(group) else {
                                return Err(LangError::refusal(
                                    "unknown-tokens-group",
                                    *span,
                                    format!("unknown tokens group `..{group}` in tokens `{name}`"),
                                ));
                            };
                            for spec in base {
                                if !specs.contains(spec) {
                                    specs.push(spec.clone());
                                }
                            }
                        }
                        TokenGroupEntry::Token(td) => {
                            crate::lang::grammar_lr::validate_portable_token_regex(&td.pattern)
                                .map_err(|detail| {
                                    LangError::parse(
                                        td.span,
                                        format!(
                                            "tokens `{name}` token `{}` regex failed to compile: {detail}",
                                            td.name
                                        ),
                                    )
                                })?;
                            let spec = token_decl_to_spec(td);
                            if !specs.contains(&spec) {
                                specs.push(spec);
                            }
                        }
                    }
                }
                token_groups.insert(name.clone(), specs);
            }
            TopItem::Mapping(m) => {
                validate_mapping(m, &pre.enum_variants)?;
                let (dec_fn, enc_fn) = synthesize_mapping_fns(m);
                if let Some(owner) = decl_modules.get(Ns::Mapping, &m.name).cloned() {
                    decl_modules.insert((Ns::Value, dec_fn.name.clone()), owner.clone());
                    decl_modules.insert((Ns::Value, enc_fn.name.clone()), owner);
                }
                fns.push(dec_fn);
                fns.push(enc_fn);
                mappings.push(m.clone());
            }
            TopItem::Grammar(g) => {
                grammars.push(seal_grammar(g, &token_groups, &tape_groups, &pre)?);
            }
            TopItem::Machine(m) => {
                let owner = decl_modules.get(Ns::Machine, &m.name).cloned();
                let prev_structs = structs.len();
                let prev_enums = enums.len();
                let prev_fns = fns.len();
                let mut sealed = seal_machine(m, &tape_groups, &source_machines, &pre)?;
                super::compose::check_machine_linearity(&sealed, m, struct_linearity, decls)?;
                source_machines.insert(sealed.name.clone(), sealed.clone());
                let parent_hooks: BTreeSet<String> = sealed.hooks.iter().cloned().collect();
                let mut sctx = SubmachineContext {
                    structs: &mut structs,
                    enums: &mut enums,
                    fns: &mut fns,
                    machines: &machine_map,
                    effects: &effect_map,
                    parent_hooks: &parent_hooks,
                    fn_effects: &fn_effects,
                    synthesized_machines: &mut synthesized_machines,
                    synthesized_pools: &mut synthesized_pools,
                    synthesized_handlers: &mut synthesized_handlers,
                    fresh_counter: &mut fresh_counter,
                    types: typed.types(),
                };
                elaborate_hierarchical_machine(&mut sealed, m.span, &mut sctx)?;
                if let Some(owner) = owner {
                    for s in &structs[prev_structs..] {
                        decl_modules.insert((Ns::Type, s.name.clone()), owner.clone());
                    }
                    for e in &enums[prev_enums..] {
                        decl_modules.insert((Ns::Type, e.name.clone()), owner.clone());
                    }
                    for f in &fns[prev_fns..] {
                        decl_modules.insert((Ns::Value, f.name.clone()), owner.clone());
                    }
                }

                machine_map.insert(sealed.name.clone(), sealed.clone());
                machines.push(sealed);
            }
            TopItem::Law(l) => {
                validate_law(l, &machine_map)?;
                check_law_resources(l)?;
                if need_stage_clones {
                    laws.push(l.clone());
                }
            }
            TopItem::Query(q) => {
                check_fn_linearity(&q.params, &q.body, struct_linearity, decls)?;
                if need_stage_clones {
                    let mut q_clean = q.clone();
                    let rewritten = rewrite_submachine_inits(&q.body, &machine_map, typed.types());
                    q_clean.body = rewritten;
                    queries.push(q_clean);
                }
            }
        }
    }

    if !deferred_fns.is_empty() {
        let check_one = |f: &FnDecl| -> Result<(), LangError> {
            check_world1_expr(&f.body, &pre.world2_names, &pre.decl_hooks, None, f.span)?;
            if let Some(req) = &f.requires {
                check_world1_expr(req, &pre.world2_names, &pre.decl_hooks, None, f.span)?;
            }
            super::compose::check_body_linearity(
                &f.params,
                f.decreases.iter().chain(&f.requires),
                &f.body,
                struct_linearity,
                decls,
            )
        };
        let results = kayo_par::map_chunks(&deferred_fns, 64, 4, |chunk| {
            for f in chunk {
                check_one(f)?;
            }
            Ok::<(), LangError>(())
        });
        for res in results {
            res?;
        }
    }

    let signatures = if need_stage_clones {
        super::usefulness::stage_sigs(&enums, &machines)
    } else {
        pre.enum_variants
            .iter()
            .map(|(name, vs)| (name.clone(), vs.iter().cloned().collect()))
            .collect()
    };
    typed.check_coverage(&signatures)?;

    let mut tests = Vec::new();
    for t in &program.tests {
        check_test_linearity(&t.hook_binds, &t.body, struct_linearity, decls)?;
        if need_stage_clones {
            let mut t_clean = t.clone();
            let rewritten = rewrite_submachine_inits(&t.body, &machine_map, typed.types());
            t_clean.body = rewritten;
            tests.push(t_clean);
        }
    }

    if let Some(error) = unresolved {
        return Err(error);
    }
    let modules = if program.modules.is_empty() {
        vec![CoreModule {
            id: "main".to_owned(),
            rel_path: "main.kayo".to_owned(),
            imports: Vec::new(),
            digest: String::new(),
        }]
    } else {
        program
            .modules
            .iter()
            .map(|m| CoreModule {
                id: m.id.clone(),
                rel_path: m.rel_path.clone(),
                imports: m.imports.clone(),
                digest: String::new(),
            })
            .collect()
    };

    let grammars_have_exprs = grammars.iter().any(|g| {
        g.nonterms.iter().any(|nt| {
            nt.rules.iter().any(|r| {
                r.guard.is_some()
                    || r.items.iter().any(|it| {
                        matches!(
                            it,
                            crate::lang::ast::GrammarItem::ByteRead {
                                len_expr: Some(_),
                                ..
                            }
                        ) || matches!(
                            it,
                            crate::lang::ast::GrammarItem::TypedNonTerm { args, .. }
                                if !args.is_empty()
                        )
                    })
            })
        })
    });
    let can_reuse_first_typecheck = machines.is_empty()
        && synthesized_machines.is_empty()
        && synthesized_pools.is_empty()
        && synthesized_handlers.is_empty()
        && mappings.is_empty()
        && !grammars_have_exprs;

    let draft = if can_reuse_first_typecheck {
        super::typecheck::check_sealed_grammars(&typed, &grammars)?;
        super::lower::lower_to_core(
            &typed,
            &signatures,
            &grammars,
            &mappings,
            &pre.source_fns,
            tape_groups,
            modules,
        )?
    } else {
        if !need_stage_clones {
            // Tier C grammar with expressions but no machines/mappings: populate stage items lazily.
            for item in &program.items {
                match item {
                    TopItem::Struct(s) => structs.push(s.clone()),
                    TopItem::Enum(e) => enums.push(e.clone()),
                    TopItem::Effect(h) => hooks.push(h.clone()),
                    TopItem::Fn(f) => fns.push(f.as_ref().clone()),
                    TopItem::Law(l) => laws.push(l.clone()),
                    TopItem::Query(q) => queries.push(q.clone()),
                    _ => {}
                }
            }
            tests.extend(program.tests.iter().cloned());
        }
        let mut items: Vec<_> = program
            .items
            .iter()
            .filter(|i| {
                matches!(
                    i,
                    TopItem::Const { .. }
                        | TopItem::Grammar(_)
                        | TopItem::TokensGroup { .. }
                        | TopItem::TapesGroup { .. }
                )
            })
            .cloned()
            .collect();
        items.extend(structs.into_iter().map(TopItem::Struct));
        items.extend(enums.into_iter().map(TopItem::Enum));
        items.extend(hooks.into_iter().map(TopItem::Effect));
        items.extend(fns.into_iter().map(|f| TopItem::Fn(Box::new(f))));
        items.extend(machines.into_iter().map(CoreMachine::into_item));
        items.extend(laws.into_iter().map(TopItem::Law));
        items.extend(queries.into_iter().map(TopItem::Query));
        let mut stage = Program {
            items,
            tests,
            modules: Vec::new(),
            decl_modules,
            pub_decls: program.pub_decls.clone(),
        };
        // Stamp fresh unique NodeIds well above existing parsed IDs so cloned/composed subtrees
        // inside `stage` never alias each other or `grammars` in `check_with_grammars`.
        crate::lang::ast::assign_node_ids_from(&mut stage, 0x4000_0000);
        let (checked, error) = super::typecheck::check_with_grammars(
            &stage,
            &grammars,
            typed.decls.refinement.incompatible_names(),
        )?;
        if let Some(e) = error {
            return Err(e);
        }
        super::lower::lower_to_core(
            &checked,
            &signatures,
            &grammars,
            &mappings,
            &pre.source_fns,
            tape_groups,
            modules,
        )?
    };
    let core = CoreProgram::seal_with_options(draft, build_smt_plan)?;
    super::variant_cover::enforce_opted_in(program, &core)?;
    Ok(core)
}

pub(crate) fn expand_tape_decls(
    decls: &[TapeDecl],
    groups: &BTreeMap<String, Vec<CoreTape>>,
) -> Result<Vec<CoreTape>, LangError> {
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut out = Vec::new();
    for d in decls {
        match d {
            TapeDecl::Field {
                name,
                readonly,
                ty,
                span,
            } => {
                if !seen.insert(name.clone()) {
                    return Err(LangError::refusal(
                        "duplicate-tape",
                        *span,
                        format!("duplicate tape `{name}`"),
                    ));
                }
                out.push(CoreTape {
                    name: name.clone(),
                    readonly: *readonly,
                    ty: ty.clone(),
                });
            }
            TapeDecl::Spread { group, span } => {
                let Some(group_tapes) = groups.get(group) else {
                    return Err(LangError::refusal(
                        "unknown-tapes-group",
                        *span,
                        format!("unknown tapes group `..{group}`"),
                    ));
                };
                for t in group_tapes {
                    if !seen.insert(t.name.clone()) {
                        return Err(LangError::refusal(
                            "duplicate-tape",
                            *span,
                            format!("duplicate tape `{}` from spread `..{group}`", t.name),
                        ));
                    }
                    out.push(t.clone());
                }
            }
        }
    }
    Ok(out)
}

/// Strongly connected components of the user-`fn` call graph, in reverse topological order.
fn fn_call_sccs<'f>(fns: &[&'f FnDecl]) -> Vec<Vec<&'f FnDecl>> {
    struct Tarjan<'f, 'g> {
        fns: &'g [&'f FnDecl],
        edges: Vec<Vec<usize>>,
        index: Vec<Option<usize>>,
        low: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        next: usize,
        out: Vec<Vec<&'f FnDecl>>,
    }
    impl Tarjan<'_, '_> {
        fn visit(&mut self, v: usize) {
            self.index[v] = Some(self.next);
            self.low[v] = self.next;
            self.next += 1;
            self.stack.push(v);
            self.on_stack[v] = true;
            for k in 0..self.edges[v].len() {
                let w = self.edges[v][k];
                match self.index[w] {
                    None => {
                        self.visit(w);
                        self.low[v] = self.low[v].min(self.low[w]);
                    }
                    Some(iw) if self.on_stack[w] => self.low[v] = self.low[v].min(iw),
                    Some(_) => {}
                }
            }
            if Some(self.low[v]) == self.index[v] {
                let mut scc = Vec::new();
                while let Some(w) = self.stack.pop() {
                    self.on_stack[w] = false;
                    scc.push(self.fns[w]);
                    if w == v {
                        break;
                    }
                }
                self.out.push(scc);
            }
        }
    }
    let ids: BTreeMap<&str, usize> = fns
        .iter()
        .enumerate()
        .map(|(i, f)| (f.name.as_str(), i))
        .collect();
    let edges = fns
        .iter()
        .map(|f| {
            let mut callees = BTreeSet::new();
            for e in f.requires.iter().chain(&f.decreases).chain([&f.body]) {
                collect_fn_callees(e, &ids, &mut callees);
            }
            callees.into_iter().collect()
        })
        .collect();
    let n = fns.len();
    let mut t = Tarjan {
        fns,
        edges,
        index: vec![None; n],
        low: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        next: 0,
        out: Vec::new(),
    };
    for v in 0..n {
        if t.index[v].is_none() {
            t.visit(v);
        }
    }
    t.out
}

fn collect_fn_callees(e: &Expr, ids: &BTreeMap<&str, usize>, out: &mut BTreeSet<usize>) {
    if let Expr::Call { callee, .. } = e
        && let Some(&i) = ids.get(callee.as_str())
    {
        out.insert(i);
    }
    crate::lang::ast::for_each_expr_child(e, &mut |c| collect_fn_callees(c, ids, out));
}

/// A `#[decreases]` measure is checked only on a function's calls to itself, so a measure on a
/// function that is mutually recursive with another would go unverified across the cycle.
fn check_mutual_recursion_measures(fns: &[&FnDecl]) -> Result<(), LangError> {
    for scc in fn_call_sccs(fns) {
        if scc.len() < 2 {
            continue;
        }
        if let Some(f) = scc.iter().find(|f| !f.is_partial && f.decreases.is_some()) {
            let mut names: Vec<&str> = scc.iter().map(|g| g.name.as_str()).collect();
            names.sort_unstable();
            return Err(LangError::refusal(
                "mutual-recursion-measure",
                f.span,
                format!(
                    "`#[decreases]` on `{}` cannot be verified across the mutually recursive functions {}; recurse structurally or mark them `partial fn`",
                    f.name,
                    names.join(", ")
                ),
            ));
        }
    }
    Ok(())
}

fn token_decl_to_spec(d: &TokenDecl) -> CoreTokenSpec {
    let is_skip_attr = d.attrs.iter().any(|a| matches!(a, AttrItem::Skip));
    let highlight = d.attrs.iter().find_map(|a| match a {
        AttrItem::Highlight(s) => Some(s.clone()),
        AttrItem::Skip => None,
    });
    match &d.ty {
        Some(ty) => {
            let scope = highlight.unwrap_or_else(|| default_type_scope(ty).to_owned());
            CoreTokenSpec {
                name: d.name.clone(),
                ty: ty.clone(),
                pattern: d.pattern.clone(),
                scope,
                is_skip: is_skip_attr,
            }
        }
        None => CoreTokenSpec {
            name: d.name.clone(),
            ty: TypeExpr::Unit,
            pattern: d.pattern.clone(),
            scope: highlight.unwrap_or_else(|| "whitespace".to_owned()),
            is_skip: true,
        },
    }
}

const fn default_type_scope(ty: &TypeExpr) -> &'static str {
    match ty {
        TypeExpr::Int
        | TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::I64
        | TypeExpr::U256 => "number",
        _ => "ident",
    }
}

fn seal_grammar_rules(
    grammar_name: &str,
    raw_rules: Vec<(Vec<crate::lang::ast::GrammarItem>, GrammarRhs, Option<Expr>)>,
    prec_blocks: Vec<(Vec<crate::lang::ast::PrecLevel>, Span)>,
) -> Result<Vec<CoreGrammarRule>, LangError> {
    let mut declared_ctors: BTreeSet<(String, String)> = BTreeSet::new();
    for (_, rhs, _) in &raw_rules {
        match rhs {
            GrammarRhs::Ctor {
                enum_name, variant, ..
            }
            | GrammarRhs::UnitCtor { enum_name, variant } => {
                declared_ctors.insert((enum_name.clone(), variant.clone()));
            }
            GrammarRhs::BracketVar(_) => {}
        }
    }

    let mut prec_map: BTreeMap<(String, String), (usize, crate::lang::ast::Assoc)> =
        BTreeMap::new();
    let mut next_lvl = 1usize;
    for (levels, _) in prec_blocks {
        for lvl in levels {
            for (en, vn) in lvl.ctors {
                if !declared_ctors.contains(&(en.clone(), vn.clone())) {
                    return Err(LangError::refusal(
                        "unknown-precedence-ctor",
                        lvl.span,
                        format!(
                            "constructor `{en}::{vn}` in `precedence` has no rule in grammar `{grammar_name}`",
                        ),
                    ));
                }
                prec_map.insert((en, vn), (next_lvl, lvl.assoc));
            }
            next_lvl += 1;
        }
    }

    let mut resolved: Vec<CoreGrammarRule> = raw_rules
        .into_iter()
        .map(|(items, rhs, guard)| {
            let (level, assoc) = match &rhs {
                GrammarRhs::Ctor {
                    enum_name, variant, ..
                }
                | GrammarRhs::UnitCtor { enum_name, variant } => prec_map
                    .get(&(enum_name.clone(), variant.clone()))
                    .copied()
                    .unwrap_or((0, crate::lang::ast::Assoc::Right)),
                GrammarRhs::BracketVar(_) => (0, crate::lang::ast::Assoc::Right),
            };
            CoreGrammarRule {
                level,
                assoc,
                items,
                rhs,
                guard,
            }
        })
        .collect();
    resolved.sort_by_key(|a| std::cmp::Reverse(a.level));
    Ok(resolved)
}

fn validate_tier_b_scanner(
    m: &MachineDecl,
    grammar_name: &str,
    tape_groups: &BTreeMap<String, Vec<CoreTape>>,
    span: Span,
) -> Result<(), LangError> {
    if m.emits.is_some() {
        return Err(LangError::refusal(
            "invalid-scanner-machine",
            span,
            format!(
                "Tier B scanner machine `{}` for grammar `{grammar_name}` must be pure World-1 (cannot declare `emits`)",
                m.name
            ),
        ));
    }
    let mut has_src_str = false;
    let mut has_tokens_list = false;
    let mut has_non_term_start = false;
    let mut has_term_eof = false;
    for item in &m.items {
        match item {
            MachineItem::Tapes(decls, _) => {
                for t in expand_tape_decls(decls, tape_groups)? {
                    if t.name == "src" && matches!(t.ty, TypeExpr::Str) {
                        has_src_str = true;
                    }
                    if t.name == "tokens" && matches!(t.ty, TypeExpr::List(_)) {
                        has_tokens_list = true;
                    }
                }
            }
            MachineItem::States(vs, _) => {
                for v in vs {
                    if v.name == "Eof" && v.is_terminal {
                        has_term_eof = true;
                    } else if !v.is_terminal {
                        has_non_term_start = true;
                    }
                }
            }
            _ => {}
        }
    }
    if !(has_src_str && has_tokens_list && has_non_term_start && has_term_eof) {
        return Err(LangError::refusal(
            "invalid-scanner-machine",
            span,
            format!(
                "Tier B scanner machine `{}` for grammar `{grammar_name}` must declare `tapes {{ src: Str, ..., tokens: List<Tok> }}` and a `states {{ ..., terminal Eof }}` block (pure World-1, no `emits`)",
                m.name
            ),
        ));
    }
    Ok(())
}

#[expect(
    clippy::too_many_lines,
    reason = "seals single- and multi-nonterminal grammars with full static validation"
)]
fn seal_grammar(
    g: &GrammarDeclBlock,
    token_groups: &BTreeMap<String, Vec<CoreTokenSpec>>,
    tape_groups: &BTreeMap<String, Vec<CoreTape>>,
    pre: &PrePass,
) -> Result<CoreGrammar, LangError> {
    type NtBlockRef<'a> = (&'a str, &'a [Param], &'a str, &'a [GrammarItemDecl], Span);
    let mut tokens = Vec::new();
    let source_kind = match g.source.as_str() {
        "Str" => GrammarSourceKind::Str,
        "Bytes" => GrammarSourceKind::Bytes,
        other => {
            if let Some(specs) = token_groups.get(other) {
                tokens.extend(specs.iter().cloned());
                GrammarSourceKind::TokensGroup(other.to_owned())
            } else if let Some(mdecl) = pre.scanner_machines.get(other) {
                validate_tier_b_scanner(mdecl, &g.name, tape_groups, g.span)?;
                GrammarSourceKind::ScannerMachine(other.to_owned())
            } else {
                return Err(LangError::refusal(
                    "unknown-tokens-group",
                    g.span,
                    format!(
                        "unknown source `{other}` in grammar `{}` (expected `Str`, `Bytes`, a `tokens` group, or a scanner `machine`)",
                        g.name
                    ),
                ));
            }
        }
    };
    let mut top_rules: Vec<(Vec<crate::lang::ast::GrammarItem>, GrammarRhs, Option<Expr>)> =
        Vec::new();
    let mut top_precs = Vec::new();
    let mut format_blocks: Vec<(Vec<FormatDirective>, Span)> = Vec::new();
    let mut nt_blocks: Vec<NtBlockRef<'_>> = Vec::new();

    for item in &g.items {
        match item {
            GrammarItemDecl::InlineToken(td) => tokens.push(token_decl_to_spec(td)),
            GrammarItemDecl::Rule {
                items, rhs, guard, ..
            } => {
                top_rules.push((items.clone(), rhs.clone(), guard.as_deref().cloned()));
            }
            GrammarItemDecl::Precedence { levels, span } => {
                top_precs.push((levels.clone(), *span));
            }
            GrammarItemDecl::Format { directives, span } => {
                format_blocks.push((directives.clone(), *span));
            }
            GrammarItemDecl::NonTermBlock {
                name,
                params,
                ast_ty,
                items,
                span,
            } => {
                nt_blocks.push((
                    name.as_str(),
                    params.as_slice(),
                    ast_ty.as_str(),
                    items.as_slice(),
                    *span,
                ));
            }
        }
    }

    if !nt_blocks.is_empty() && (!top_rules.is_empty() || !top_precs.is_empty()) {
        return Err(LangError::refusal(
            "mixed-grammar-style",
            g.span,
            format!(
                "grammar `{}` mixes top-level rules with named nonterminal blocks",
                g.name
            ),
        ));
    }

    let (rules, nonterms) = if nt_blocks.is_empty() {
        // A flat grammar has one implicit nonterminal. Resolve references by
        // its AST type before lowering repetitions into synthetic productions.
        if g.name != g.ast_ty
            && !tokens.iter().any(|t| t.name == g.ast_ty)
            && !pre.mapping_names.contains(&g.ast_ty)
        {
            for (items, _, _) in &mut top_rules {
                for item in items {
                    if let crate::lang::ast::GrammarItem::TypedNonTerm { nonterm, .. } = item
                        && *nonterm == g.ast_ty
                    {
                        nonterm.clone_from(&g.name);
                    }
                }
            }
        }
        let resolved = seal_grammar_rules(&g.name, top_rules, top_precs)?;
        let nt = CoreNonTerm {
            name: g.name.clone(),
            params: Vec::new(),
            ast_ty: g.ast_ty.clone(),
            rules: resolved.clone(),
        };
        (resolved, vec![nt])
    } else {
        let mut seen_nts = BTreeSet::new();
        let mut nonterms = Vec::with_capacity(nt_blocks.len());
        let mut flat_rules = Vec::new();
        for (idx, (nt_name, params, ast_ty, items, span)) in nt_blocks.into_iter().enumerate() {
            if !seen_nts.insert(nt_name.to_owned()) {
                return Err(LangError::refusal(
                    "duplicate-nonterminal",
                    span,
                    format!("duplicate nonterminal `{nt_name}` in grammar `{}`", g.name),
                ));
            }
            if idx == 0 && ast_ty != g.ast_ty {
                return Err(LangError::refusal(
                    "grammar-start-type-mismatch",
                    span,
                    format!(
                        "start nonterminal `{nt_name}` produces `{ast_ty}`, expected `{}`",
                        g.ast_ty
                    ),
                ));
            }
            let mut raw_rules = Vec::new();
            let mut prec_blocks = Vec::new();
            for it in items {
                match it {
                    GrammarItemDecl::Rule {
                        items, rhs, guard, ..
                    } => {
                        raw_rules.push((items.clone(), rhs.clone(), guard.as_deref().cloned()));
                    }
                    GrammarItemDecl::Precedence { levels, span } => {
                        prec_blocks.push((levels.clone(), *span));
                    }
                    _ => {}
                }
            }
            let resolved = seal_grammar_rules(&g.name, raw_rules, prec_blocks)?;
            flat_rules.extend(resolved.iter().cloned());
            nonterms.push(CoreNonTerm {
                name: nt_name.to_owned(),
                params: params.to_vec(),
                ast_ty: ast_ty.to_owned(),
                rules: resolved,
            });
        }
        // Validate every TypedNonTerm references a declared nonterminal, token, or mapping.
        let tok_names: BTreeSet<&str> = tokens.iter().map(|t| t.name.as_str()).collect();
        for nt in &nonterms {
            for r in &nt.rules {
                for it in &r.items {
                    if let crate::lang::ast::GrammarItem::TypedNonTerm { nonterm, .. } = it
                        && !seen_nts.contains(nonterm.as_str())
                        && !tok_names.contains(nonterm.as_str())
                        && !pre.mapping_names.contains(nonterm.as_str())
                    {
                        return Err(LangError::refusal(
                            "unknown-nonterminal",
                            g.span,
                            format!(
                                "unknown nonterminal, token, or mapping `{nonterm}` referenced in `{}`::`{}`",
                                g.name, nt.name
                            ),
                        ));
                    }
                }
            }
        }
        (flat_rules, nonterms)
    };

    for tok in &tokens {
        crate::lang::grammar_lr::validate_token_regex_hybrid(&tok.pattern).map_err(|detail| {
            LangError::parse(
                g.span,
                format!(
                    "grammar `{}` token `{}` regex failed to compile: {detail}",
                    g.name, tok.name
                ),
            )
        })?;
    }
    let format = if format_blocks.is_empty() {
        None
    } else {
        let mut all_dirs = Vec::new();
        for (dirs, fspan) in format_blocks {
            validate_format_directives(&g.name, &nonterms, &dirs, fspan)?;
            all_dirs.extend(dirs.iter().map(CoreFormatDirective::from_ast));
        }
        Some(CoreFormatSpec {
            directives: all_dirs,
        })
    };
    Ok(CoreGrammar {
        name: g.name.clone(),
        source_kind,
        ast_ty: g.ast_ty.clone(),
        tokens,
        rules,
        nonterms,
        format,
    })
}

#[expect(
    clippy::too_many_lines,
    reason = "validates all declarative format targets against sealed grammar nonterminals and constructors"
)]
fn validate_format_directives(
    grammar_name: &str,
    nonterms: &[CoreNonTerm],
    directives: &[FormatDirective],
    span: Span,
) -> Result<(), LangError> {
    let nt_names: BTreeSet<&str> = nonterms.iter().map(|nt| nt.name.as_str()).collect();
    let mut ctor_fields: BTreeMap<(String, String), BTreeSet<String>> = BTreeMap::new();
    for nt in nonterms {
        for r in &nt.rules {
            let (en, vn) = match &r.rhs {
                GrammarRhs::Ctor {
                    enum_name, variant, ..
                }
                | GrammarRhs::UnitCtor { enum_name, variant } => (enum_name, variant),
                GrammarRhs::BracketVar(_) => continue,
            };
            let fields = ctor_fields
                .entry((en.clone(), vn.clone()))
                .or_default();
            for item in &r.items {
                match item {
                    crate::lang::ast::GrammarItem::TokCap { var, .. }
                    | crate::lang::ast::GrammarItem::NonTerm(var)
                    | crate::lang::ast::GrammarItem::TypedNonTerm { var, .. }
                    | crate::lang::ast::GrammarItem::ByteRead { var, .. } => {
                        fields.insert(var.clone());
                    }
                    crate::lang::ast::GrammarItem::TokVariant { vars, .. } => {
                        for v in vars {
                            fields.insert(v.clone());
                        }
                    }
                    crate::lang::ast::GrammarItem::Lit(_) => {}
                }
            }
        }
    }

    let check_target = |t: &FormatTarget, sp: Span| -> Result<(), LangError> {
        match t {
            FormatTarget::NonTerm(nt) => {
                if !nt_names.contains(nt.as_str()) {
                    return Err(LangError::refusal(
                        "invalid-format-target",
                        sp,
                        format!("unknown nonterminal `{nt}` in `format` block of grammar `{grammar_name}`"),
                    ));
                }
            }
            FormatTarget::Ctor { enum_name, variant } => {
                if !ctor_fields.contains_key(&(enum_name.clone(), variant.clone())) {
                    return Err(LangError::refusal(
                        "invalid-format-target",
                        sp,
                        format!(
                            "unknown constructor `{enum_name}::{variant}` in `format` block of grammar `{grammar_name}`"
                        ),
                    ));
                }
            }
            FormatTarget::CtorField {
                enum_name,
                variant,
                field,
            } => {
                let Some(fields) = ctor_fields.get(&(enum_name.clone(), variant.clone())) else {
                    return Err(LangError::refusal(
                        "invalid-format-target",
                        sp,
                        format!(
                            "unknown constructor `{enum_name}::{variant}` in `format` block of grammar `{grammar_name}`"
                        ),
                    ));
                };
                if !fields.contains(field) {
                    return Err(LangError::refusal(
                        "invalid-format-target",
                        sp,
                        format!(
                            "unknown binding `{field}` on `{enum_name}::{variant}` in `format` block of grammar `{grammar_name}`"
                        ),
                    ));
                }
            }
        }
        Ok(())
    };

    for dir in directives {
        match dir {
            FormatDirective::Tight(ts)
            | FormatDirective::Line(ts)
            | FormatDirective::SoftLine(ts)
            | FormatDirective::BlankLine(ts)
            | FormatDirective::Chain(ts)
            | FormatDirective::Group(ts)
            | FormatDirective::Block(ts)
            | FormatDirective::Inline(ts)
            | FormatDirective::Indent(ts)
            | FormatDirective::Steerable { targets: ts, .. }
            | FormatDirective::Verbatim(ts) => {
                for t in ts {
                    check_target(t, span)?;
                }
            }
            FormatDirective::Scoped {
                scopes,
                directives: inner,
                span: ssp,
            } => {
                for t in scopes {
                    check_target(t, *ssp)?;
                }
                validate_format_directives(grammar_name, nonterms, inner, *ssp)?;
            }
            FormatDirective::TightBefore(_)
            | FormatDirective::TightAfter(_)
            | FormatDirective::TightAround(_)
            | FormatDirective::SpaceBefore(_)
            | FormatDirective::SpaceAfter(_)
            | FormatDirective::TightInside { .. }
            | FormatDirective::SpaceInside { .. } => {}
        }
    }
    Ok(())
}

fn validate_mapping(
    m: &MappingDecl,
    enum_variants: &BTreeMap<String, BTreeSet<String>>,
) -> Result<(), LangError> {
    let expected_bits = IntWidth::from_type(&m.src_ty).bit_width();
    for arm in &m.arms {
        if let (Some(target_bits), Pat::Bits(bfs, sp)) = (expected_bits, &arm.lhs) {
            let sum = bit_fields_width(bfs);
            if sum != target_bits {
                return Err(LangError::refusal(
                    "bits-width-mismatch",
                    *sp,
                    format!(
                        "`bits![...]` widths sum to {sum}, expected {target_bits} for `{:?}`",
                        m.src_ty
                    ),
                ));
            }
        }
        // Both sides of every bidirectional arm must bind the exact same variable set.
        let mut lhs_names = Vec::new();
        let mut rhs_names = Vec::new();
        super::usefulness::collect_binders(&arm.lhs, &mut lhs_names, &mut false, &|_| Ok(()))?;
        super::usefulness::collect_binders(&arm.rhs, &mut rhs_names, &mut false, &|_| Ok(()))?;
        let lhs_set: BTreeSet<String> = lhs_names.into_iter().collect();
        let rhs_set: BTreeSet<String> = rhs_names.into_iter().collect();
        if lhs_set != rhs_set {
            return Err(LangError::refusal(
                "or-pat-binder-mismatch",
                m.span,
                format!(
                    "mapping `{}` arm binds different variables on LHS ({:?}) vs RHS ({:?})",
                    m.name, lhs_set, rhs_set
                ),
            ));
        }
    }
    // Single refutability oracle (`usefulness.rs`) for RHS exhaustiveness.
    let sigs: super::usefulness::EnumSigs = enum_variants
        .iter()
        .map(|(k, vs)| (k.clone(), vs.iter().cloned().collect()))
        .collect();
    let dst_ty = match &m.dst_ty {
        TypeExpr::Bool => Some(super::typed_ir::Ty::Bool),
        TypeExpr::Option(_) => Some(super::typed_ir::Ty::Option(Box::new(
            super::typed_ir::Ty::Unit,
        ))),
        TypeExpr::Result(_, _) => Some(super::typed_ir::Ty::Result(
            Box::new(super::typed_ir::Ty::Unit),
            Box::new(super::typed_ir::Ty::Unit),
        )),
        TypeExpr::Named(ename, args)
            if args.is_empty() && enum_variants.contains_key(ename) =>
        {
            Some(super::typed_ir::Ty::Enum(ename.clone(), Vec::new()))
        }
        _ => None,
    };
    if let Some(subject) = dst_ty {
        let rhs_pats: Vec<&Pat> = m.arms.iter().map(|arm| &arm.rhs).collect();
        let cov = super::usefulness::analyze_typed_pats(&rhs_pats, &sigs, Some(&subject));
        if !cov.exhaustive {
            return Err(LangError::refusal(
                "non-exhaustive-mapping",
                m.span,
                format!(
                    "mapping `{}` does not cover `{}`",
                    m.name,
                    cov.witness.unwrap_or_else(|| "_".to_owned())
                ),
            ));
        }
    }
    Ok(())
}

fn synthesize_mapping_fns(m: &MappingDecl) -> (FnDecl, FnDecl) {
    let sp = m.span;
    let mut decode_arms: Vec<(Pat, Expr)> = m
        .arms
        .iter()
        .map(|arm: &MappingArm| {
            (
                arm.lhs.clone(),
                Expr::Some(Box::new(pat_to_expr(&arm.rhs, sp)), sp),
            )
        })
        .collect();
    decode_arms.push((Pat::Wild(sp), Expr::None(sp)));

    let decode_fn = FnDecl {
        name: format!("{}_decode", m.name),
        type_params: Vec::new(),
        is_partial: false,
        decreases: None,
        requires: None,
        params: vec![Param {
            name: "raw".to_owned(),
            ty: m.src_ty.clone(),
            span: sp,
        }],
        ret_ty: TypeExpr::Option(Box::new(m.dst_ty.clone())),
        body: Expr::Match {
            scrutinee: Box::new(Expr::Var("raw".to_owned(), sp)),
            arms: decode_arms,
            span: sp,
        },
        span: sp,
    };

    let encode_arms: Vec<(Pat, Expr)> = m
        .arms
        .iter()
        .map(|arm| (arm.rhs.clone(), src_pat_to_expr(&arm.lhs, &m.src_ty, sp)))
        .collect();

    let encode_fn = FnDecl {
        name: format!("{}_encode", m.name),
        type_params: Vec::new(),
        is_partial: false,
        decreases: None,
        requires: None,
        params: vec![Param {
            name: "val".to_owned(),
            ty: m.dst_ty.clone(),
            span: sp,
        }],
        ret_ty: m.src_ty.clone(),
        body: Expr::Match {
            scrutinee: Box::new(Expr::Var("val".to_owned(), sp)),
            arms: encode_arms,
            span: sp,
        },
        span: sp,
    };

    (decode_fn, encode_fn)
}

fn pat_to_expr(pat: &Pat, sp: Span) -> Expr {
    match pat {
        Pat::Int(n, _) => Expr::Int(*n, sp),
        Pat::Bool(b, _) => Expr::Bool(*b, sp),
        Pat::Str(s, _) => Expr::Str(s.clone(), sp),
        Pat::Var(x, _) => Expr::Var(x.clone(), sp),
        Pat::Some(p, _) => Expr::Some(Box::new(pat_to_expr(p, sp)), sp),
        Pat::None(_) => Expr::None(sp),
        Pat::Ok(p, _) => Expr::Ok(Box::new(pat_to_expr(p, sp)), sp),
        Pat::Err(p, _) => Expr::Err(Box::new(pat_to_expr(p, sp)), sp),
        Pat::Tuple(a, b, flat, _) => Expr::Tuple(
            Box::new(pat_to_expr(a, sp)),
            Box::new(pat_to_expr(b, sp)),
            *flat,
            sp,
        ),
        Pat::Ctor {
            enum_name,
            variant,
            args,
            ..
        } => {
            if args.is_empty() {
                Expr::QualCall {
                    ns: enum_name.clone(),
                    op: variant.clone(),
                    args: None,
                    span: sp,
                }
            } else {
                Expr::QualCall {
                    ns: enum_name.clone(),
                    op: variant.clone(),
                    args: Some(args.iter().map(|a| pat_to_expr(a, sp)).collect()),
                    span: sp,
                }
            }
        }
        Pat::CtorStruct {
            enum_name,
            variant,
            fields,
            ..
        } => Expr::CtorStruct {
            enum_name: enum_name.clone(),
            variant: variant.clone(),
            fields: field_pats_to_inits(fields, sp),
            span: sp,
        },
        Pat::Struct {
            name: Some(sname),
            fields,
            ..
        } => Expr::StructLit {
            name: sname.clone(),
            base: None,
            fields: field_pats_to_inits(fields, sp),
            span: sp,
        },
        Pat::Bits(bfs, _) => {
            let total = bit_fields_width(bfs);
            encode_bit_fields(bfs, total, &IntWidth::for_bit_width(total).to_type_expr(), sp)
        }
        _ => Expr::Int(0, sp),
    }
}

fn bit_fields_width(bfs: &[BitField]) -> u32 {
    bfs.iter().fold(0u32, |acc, b| match b {
        BitField::Lit { width, .. } | BitField::Var { width, .. } => acc.saturating_add(*width),
    })
}

/// Encode-direction expression for a mapping arm's source-side pattern of type `src_ty`.
fn src_pat_to_expr(pat: &Pat, src_ty: &TypeExpr, sp: Span) -> Expr {
    match (pat, IntWidth::from_type(src_ty)) {
        (
            Pat::Bits(bfs, _),
            w @ (IntWidth::U8 | IntWidth::U16 | IntWidth::U32 | IntWidth::U64 | IntWidth::U256),
        ) => encode_bit_fields(bfs, w.bit_width().unwrap_or(0), src_ty, sp),
        _ => pat_to_expr(pat, sp),
    }
}

fn field_pats_to_inits(fps: &[FieldPat], sp: Span) -> Vec<(String, Expr)> {
    let mut out = Vec::new();
    for fp in fps {
        match fp {
            FieldPat::Named(f, p) => out.push((f.clone(), pat_to_expr(p, sp))),
            FieldPat::Shorthand(f) => out.push((f.clone(), Expr::Var(f.clone(), sp))),
            FieldPat::Rest => {}
        }
    }
    out
}

const fn width_namespace(w: IntWidth) -> (&'static str, &'static str) {
    match w {
        IntWidth::U8 => ("U8", "to_u8"),
        IntWidth::U16 => ("U16", "to_u16"),
        IntWidth::U32 => ("U32", "to_u32"),
        IntWidth::U64 => ("U64", "to_u64"),
        IntWidth::I64 => ("I64", "to_i64"),
        IntWidth::U256 => ("U256", "to_u256"),
        IntWidth::Int => ("Int", "to_int"),
    }
}

fn convert_width(e: Expr, src: IntWidth, dst: IntWidth, sp: Span) -> Option<Expr> {
    if src == dst {
        return Some(e);
    }
    let (ns, _) = width_namespace(src);
    let (_, op) = width_namespace(dst);
    IntWidth::conversion(ns, op).map(|_| Expr::QualCall {
        ns: ns.to_owned(),
        op: op.to_owned(),
        args: Some(vec![e]),
        span: sp,
    })
}

fn widen_bits_var(var: Expr, src: IntWidth, dst: IntWidth, sp: Span) -> Expr {
    convert_width(var.clone(), src, dst, sp)
        .or_else(|| {
            convert_width(var.clone(), src, IntWidth::U64, sp)
                .and_then(|e| convert_width(e, IntWidth::U64, dst, sp))
        })
        .unwrap_or(var)
}

fn encode_bit_fields(bfs: &[BitField], rem: u32, ty: &TypeExpr, sp: Span) -> Expr {
    let literal = |n: KayoU256| Expr::Let {
        pat: Pat::Var("__bits".into(), sp),
        ty: Some(Box::new(ty.clone())),
        value: Box::new(n.to_i128().map_or_else(
            || Expr::BigInt(n.to_dec_string(), sp),
            |v| Expr::Int(v, sp),
        )),
        body: Box::new(Expr::Var("__bits".into(), sp)),
        span: sp,
    };

    let Some((first, rest)) = bfs.split_first() else {
        return literal(KayoU256::ZERO);
    };
    let (val_expr, w) = match first {
        BitField::Lit { value, width, .. } => (literal(KayoU256::from_i128_mod(*value)), *width),
        BitField::Var { name, width, .. } => (
            widen_bits_var(
                Expr::Var(name.clone(), sp),
                IntWidth::for_bit_width(*width),
                IntWidth::from_type(ty),
                sp,
            ),
            *width,
        ),
    };
    let mask = KayoU256::ONE.shl(w).wrapping_sub(KayoU256::ONE);
    let shift = rem.saturating_sub(w);
    let masked = Expr::Binary {
        op: BinOp::BitAnd,
        lhs: Box::new(val_expr),
        rhs: Box::new(literal(mask)),
        span: sp,
    };
    let shifted = Expr::Binary {
        op: BinOp::Shl,
        lhs: Box::new(masked),
        rhs: Box::new(literal(KayoU256::from_u64(u64::from(shift)))),
        span: sp,
    };
    let rest = encode_bit_fields(rest, shift, ty, sp);
    Expr::Binary {
        op: BinOp::BitOr,
        lhs: Box::new(shifted),
        rhs: Box::new(rest),
        span: sp,
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "seals inherited tapes, states, rules, and else-arm validations in one pass"
)]
fn seal_machine(
    m: &MachineDecl,
    tape_groups: &BTreeMap<String, Vec<CoreTape>>,
    existing_machines: &BTreeMap<String, CoreMachine>,
    pre: &PrePass,
) -> Result<CoreMachine, LangError> {
    let (mut hooks, mut emits, mut tapes, mut states, mut rules) =
        if let Some(base_name) = &m.refines {
            let Some(base) = existing_machines.get(base_name) else {
                return Err(LangError::refusal(
                    "unknown-refines-base",
                    m.span,
                    format!("machine `{}` refines unknown base `{base_name}`", m.name),
                ));
            };
            (
                base.hooks.clone(),
                base.emits.clone(),
                base.tapes.clone(),
                base.states.clone(),
                base.rules.clone(),
            )
        } else {
            (Vec::new(), None, Vec::new(), Vec::new(), Vec::new())
        };

    for h in &m.hooks {
        if !hooks.contains(h) {
            hooks.push(h.clone());
        }
    }
    if m.emits.is_some() {
        emits.clone_from(&m.emits);
    }

    let mut seen_tapes: BTreeSet<String> = tapes.iter().map(|t| t.name.clone()).collect();
    let mut had_states_block = !states.is_empty();
    let same_state_owner = had_states_block
        || !m
            .items
            .iter()
            .any(|item| matches!(item, MachineItem::States(..)));

    for item in &m.items {
        match item {
            MachineItem::Tapes(decls, _) => {
                for t in expand_tape_decls(decls, tape_groups)? {
                    if !seen_tapes.insert(t.name.clone()) {
                        return Err(LangError::refusal(
                            "duplicate-tape",
                            m.span,
                            format!("duplicate tape `{}` in machine `{}`", t.name, m.name),
                        ));
                    }
                    tapes.push(t);
                }
            }
            MachineItem::States(vs, sp) => {
                if had_states_block {
                    return Err(LangError::refusal(
                        "duplicate-states-block",
                        *sp,
                        format!("machine `{}` declares multiple `states` blocks", m.name),
                    ));
                }
                had_states_block = true;
                states.clone_from(vs);
            }
            MachineItem::Rule(r) => apply_machine_rule(&mut rules, r, same_state_owner)?,
            MachineItem::RemoveRule(rname, sp) => {
                if let Some(pos) = rules.iter().position(|x| x.name == *rname) {
                    rules.remove(pos);
                } else {
                    return Err(LangError::refusal(
                        "invalid-remove",
                        *sp,
                        format!("`remove rule {rname}` has no base rule to remove"),
                    ));
                }
            }
        }
    }

    let tape_map: BTreeMap<String, &CoreTape> = tapes.iter().map(|t| (t.name.clone(), t)).collect();
    let state_names: BTreeSet<String> = states.iter().map(|s| s.name.clone()).collect();
    let terminal_states: BTreeSet<String> = states
        .iter()
        .filter(|s| s.is_terminal)
        .map(|s| s.name.clone())
        .collect();
    let allowed_hooks: BTreeSet<String> = hooks.iter().cloned().collect();
    let rule_names: BTreeSet<String> = rules.iter().map(|r| r.name.clone()).collect();

    for rule in &rules {
        validate_sealed_rule(
            &m.name,
            rule,
            &tape_map,
            &state_names,
            &terminal_states,
            &allowed_hooks,
            emits.is_some(),
            pre,
            &rule_names,
        )?;
    }
    let mut twin_owners: BTreeMap<String, &str> = BTreeMap::new();
    for rule in &rules {
        for (k, wc) in rule.where_clauses.iter().enumerate() {
            if let Some(arm) = wc.else_arm() {
                let twin = arm
                    .name
                    .clone()
                    .unwrap_or_else(|| format!("{}__else{k}", rule.name));
                if let Some(other) = twin_owners.insert(twin.clone(), &rule.name) {
                    return Err(LangError::refusal(
                        "duplicate-rule",
                        arm.span,
                        format!(
                            "else twin `{twin}` of rule `{}` collides with a twin of rule `{other}`",
                            rule.name
                        ),
                    ));
                }
            }
        }
    }

    Ok(CoreMachine {
        name: m.name.clone(),
        hooks,
        refines: m.refines.clone(),
        emits,
        tapes,
        states,
        rules,
    })
}

/// Refuse an `override rule` whose signature differs from the base rule's: inputs, return type,
/// guardedness, and (only when both rules range over the same state enum) `From -> To`.
fn check_override_signature(
    base: &RuleDecl,
    r: &RuleDecl,
    same_state_owner: bool,
) -> Result<(), LangError> {
    let inputs = |x: &RuleDecl| -> Vec<TypeExpr> {
        x.input
            .iter()
            .chain(&x.extra_inputs)
            .map(|(_, t)| t.clone())
            .collect()
    };
    let ret = |x: &RuleDecl| x.ret_ty.clone().unwrap_or(TypeExpr::Unit);
    let targets = |x: &RuleDecl| {
        let mut out = BTreeSet::new();
        if let Some(st) = &x.state_trans {
            crate::lang::compose::state_expr_targets(&st.to, &mut out);
        }
        out
    };
    let guarded = crate::lang::compose::rule_is_guarded;
    let what = if base.has_input_parens != r.has_input_parens || inputs(base) != inputs(r) {
        Some("input parameters")
    } else if ret(base) != ret(r) {
        Some("return type")
    } else if guarded(base) != guarded(r) {
        Some("guardedness")
    } else if same_state_owner
        && (base.state_trans.as_ref().map(|st| state_pat_name(&st.from))
            != r.state_trans.as_ref().map(|st| state_pat_name(&st.from))
            || !targets(r).is_subset(&targets(base)))
    {
        Some("state transition")
    } else {
        None
    };
    match what {
        Some(what) => Err(LangError::refusal(
            "override-signature-mismatch",
            r.span,
            format!(
                "`override rule {}` changes the base rule's {what}",
                r.name
            ),
        )),
        None => Ok(()),
    }
}

fn apply_machine_rule(
    rules: &mut Vec<RuleDecl>,
    r: &RuleDecl,
    same_state_owner: bool,
) -> Result<(), LangError> {
    if r.is_override {
        if let Some(pos) = rules.iter().position(|x| x.name == r.name) {
            check_override_signature(&rules[pos], r, same_state_owner)?;
            rules[pos] = r.clone();
            Ok(())
        } else {
            Err(LangError::refusal(
                "invalid-override",
                r.span,
                format!("`override rule {}` has no base rule to override", r.name),
            ))
        }
    } else if rules.iter().any(|x| x.name == r.name) {
        Err(LangError::refusal(
            "shadowed-rule",
            r.span,
            format!("duplicate rule `{}` (use `override rule`)", r.name),
        ))
    } else {
        rules.push(r.clone());
        Ok(())
    }
}

#[expect(clippy::too_many_arguments, reason = "rule validation context")]
#[expect(
    clippy::too_many_lines,
    reason = "validates sealed machine rule diffs, states, params, and where clauses"
)]
fn validate_sealed_rule(
    machine_name: &str,
    rule: &RuleDecl,
    tape_map: &BTreeMap<String, &CoreTape>,
    state_names: &BTreeSet<String>,
    terminal_states: &BTreeSet<String>,
    allowed_hooks: &BTreeSet<String>,
    has_emits: bool,
    pre: &PrePass,
    rule_names: &BTreeSet<String>,
) -> Result<(), LangError> {
    match (&rule.state_trans, state_names.is_empty()) {
        (None, false) => {
            return Err(LangError::refusal(
                "missing-state-transition",
                rule.span,
                format!(
                    "rule `{}` in stateful machine `{machine_name}` must declare `: From -> To`",
                    rule.name
                ),
            ));
        }
        (Some(st), true) => {
            return Err(LangError::refusal(
                "state-transition-on-stateless-machine",
                st.span,
                format!(
                    "rule `{}` declares state transition on stateless machine `{machine_name}`",
                    rule.name
                ),
            ));
        }
        (Some(st), false) => {
            let from_name = state_pat_name(&st.from);
            if !state_names.contains(from_name) {
                return Err(LangError::refusal(
                    "unknown-machine-state",
                    st.span,
                    format!(
                        "rule `{}` references undeclared state `{from_name}`",
                        rule.name
                    ),
                ));
            }
            if terminal_states.contains(from_name) {
                return Err(LangError::refusal(
                    "transition-from-terminal-state",
                    st.span,
                    format!(
                        "rule `{}` cannot transition out of `terminal` state `{from_name}`",
                        rule.name
                    ),
                ));
            }
            validate_state_expr(&st.to, &rule.name, st.span, state_names, allowed_hooks, pre)?;
        }
        (None, true) => {}
    }

    for (pname, _) in rule.input.iter().chain(rule.extra_inputs.iter()) {
        if tape_map.contains_key(pname) {
            return Err(LangError::refusal(
                "shadowed-tape",
                rule.span,
                format!(
                    "rule `{}` parameter `{pname}` shadows tape `{pname}`",
                    rule.name
                ),
            ));
        }
    }

    let mut diff_tapes = BTreeSet::new();
    for diff in &rule.diffs {
        if !diff_tapes.insert(&diff.tape) {
            return Err(LangError::refusal(
                "duplicate-tape-diff",
                diff.span,
                format!("duplicate diff for tape {}", diff.tape),
            ));
        }
        let Some(tinfo) = tape_map.get(&diff.tape) else {
            return Err(LangError::refusal(
                "unknown-tape",
                diff.span,
                format!("unknown tape `{}` in rule `{}`", diff.tape, rule.name),
            ));
        };
        if let Some(after) = &diff.after {
            if tinfo.readonly {
                return Err(LangError::refusal(
                    "readonly-tape-mutation",
                    diff.span,
                    format!("cannot mutate `readonly` tape `{}`", diff.tape),
                ));
            }
            check_rule_expr(after, allowed_hooks, diff.span, pre)?;
        }
    }

    for wc in &rule.where_clauses {
        match wc {
            WhereClause::Emit(e, sp) => {
                if !has_emits {
                    return Err(LangError::refusal(
                        "emit-without-event-tape",
                        *sp,
                        format!(
                            "`emit` used in rule `{}` of machine `{machine_name}` without `emits`",
                            rule.name
                        ),
                    ));
                }
                check_rule_expr(e, allowed_hooks, *sp, pre)?;
            }
            WhereClause::Requires(e, sp) | WhereClause::Let(_, e, sp) => {
                check_rule_expr(e, allowed_hooks, *sp, pre)?;
            }
            WhereClause::RequiresElse(e, arm, sp) | WhereClause::LetElse(_, e, arm, sp) => {
                check_rule_expr(e, allowed_hooks, *sp, pre)?;
                for item in &arm.items {
                    match item {
                        ElseItem::Let(_, x, isp)
                        | ElseItem::Emit(x, isp)
                        | ElseItem::Update(_, x, isp) => {
                            check_rule_expr(x, allowed_hooks, *isp, pre)?;
                        }
                        ElseItem::Goto(st, isp) => {
                            validate_state_expr(
                                st,
                                &rule.name,
                                *isp,
                                state_names,
                                allowed_hooks,
                                pre,
                            )?;
                        }
                    }
                }
            }
        }
    }
    validate_else_clauses(machine_name, rule, rule_names, tape_map, has_emits, pre)?;
    let mut prefix_emits = 0usize;
    for wc in &rule.where_clauses {
        if let Some(arm) = wc.else_arm() {
            let twin_emits = prefix_emits
                + arm
                    .items
                    .iter()
                    .filter(|item| matches!(item, ElseItem::Emit(..)))
                    .count();
            if twin_emits > 1 {
                return Err(LangError::refusal(
                    "multiple-emits-per-rule",
                    arm.span,
                    format!(
                        "else arm of rule `{}` emits more than one event per step",
                        rule.name
                    ),
                ));
            }
        }
        if let WhereClause::Emit(_, sp) = wc {
            prefix_emits += 1;
            if prefix_emits > 1 {
                return Err(LangError::refusal(
                    "multiple-emits-per-rule",
                    *sp,
                    format!(
                        "rule `{}` emits more than one event per step",
                        rule.name
                    ),
                ));
            }
        }
    }
    if let Some(ret_expr) = &rule.ret_expr {
        if rule.ret_ty.is_none() {
            return Err(LangError::refusal(
                "rule-return-without-type",
                ret_expr.span(),
                format!(
                    "bare trailing expression in `where` block of rule `{}` requires an explicit `-> RetTy`",
                    rule.name
                ),
            ));
        }
        check_rule_expr(ret_expr, allowed_hooks, rule.span, pre)?;
    }
    Ok(())
}

fn validate_state_expr(
    se: &StateExpr,
    rule_name: &str,
    sp: Span,
    state_names: &BTreeSet<String>,
    allowed_hooks: &BTreeSet<String>,
    pre: &PrePass,
) -> Result<(), LangError> {
    match se {
        StateExpr::Unit(name) => {
            if !state_names.contains(name) {
                return Err(LangError::refusal(
                    "unknown-machine-state",
                    sp,
                    format!("rule `{rule_name}` references undeclared target state `{name}`"),
                ));
            }
            Ok(())
        }
        StateExpr::Tuple(name, args) => {
            if !state_names.contains(name) {
                return Err(LangError::refusal(
                    "unknown-machine-state",
                    sp,
                    format!("rule `{rule_name}` references undeclared target state `{name}`"),
                ));
            }
            for a in args {
                check_rule_expr(a, allowed_hooks, sp, pre)?;
            }
            Ok(())
        }
        StateExpr::Struct(name, fields) => {
            if !state_names.contains(name) {
                return Err(LangError::refusal(
                    "unknown-machine-state",
                    sp,
                    format!("rule `{rule_name}` references undeclared target state `{name}`"),
                ));
            }
            for (_, v) in fields {
                check_rule_expr(v, allowed_hooks, sp, pre)?;
            }
            Ok(())
        }
        StateExpr::If {
            cond,
            then_st,
            else_st,
        } => {
            check_rule_expr(cond, allowed_hooks, sp, pre)?;
            validate_state_expr(then_st, rule_name, sp, state_names, allowed_hooks, pre)?;
            validate_state_expr(else_st, rule_name, sp, state_names, allowed_hooks, pre)
        }
        StateExpr::Match { scrutinee, arms } => {
            check_rule_expr(scrutinee, allowed_hooks, sp, pre)?;
            for (_, st) in arms {
                validate_state_expr(st, rule_name, sp, state_names, allowed_hooks, pre)?;
            }
            Ok(())
        }
    }
}

fn check_rule_expr(
    e: &Expr,
    allowed_hooks: &BTreeSet<String>,
    sp: Span,
    pre: &PrePass,
) -> Result<(), LangError> {
    check_world1_expr(
        e,
        &pre.world2_names,
        &pre.decl_hooks,
        Some(allowed_hooks),
        sp,
    )
}

fn validate_law(l: &LawDecl, machines: &BTreeMap<String, CoreMachine>) -> Result<(), LangError> {
    match &l.body {
        LawBody::Expr(_) | LawBody::ForallVal { .. } => Ok(()),
        LawBody::Steps { machine, kind, .. } => {
            if !machines.contains_key(machine) {
                return Err(LangError::refusal(
                    "unknown-law-machine",
                    l.span,
                    format!("law `{}` references unknown machine `{machine}`", l.name),
                ));
            }
            if kind != "steps" {
                return Err(LangError::refusal(
                    "invalid-law-domain",
                    l.span,
                    format!("expected `{machine}::steps`, found `{machine}::{kind}`"),
                ));
            }
            Ok(())
        }
        LawBody::Runs { machine, kind, .. } => {
            if !machines.contains_key(machine) {
                return Err(LangError::refusal(
                    "unknown-law-machine",
                    l.span,
                    format!("law `{}` references unknown machine `{machine}`", l.name),
                ));
            }
            if kind != "runs" && kind != "traces" {
                return Err(LangError::refusal(
                    "invalid-law-domain",
                    l.span,
                    format!(
                        "expected `{machine}::runs` or `{machine}::traces`, found `{machine}::{kind}`"
                    ),
                ));
            }
            Ok(())
        }
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "enforces World-1 isolation across all Expr variants"
)]
fn check_world1_expr(
    expr: &Expr,
    world2_names: &BTreeSet<String>,
    decl_hooks: &BTreeSet<String>,
    allowed_hooks: Option<&BTreeSet<String>>,
    _fallback_span: Span,
) -> Result<(), LangError> {
    let check =
        |e: &Expr, sp: Span| check_world1_expr(e, world2_names, decl_hooks, allowed_hooks, sp);
    match expr {
        Expr::Pipe { lhs, rhs, span } => {
            check(lhs, *span)?;
            check(rhs, *span)
        }
        Expr::TupleList(es, span) => es.iter().try_for_each(|e| check(e, *span)),
        Expr::MachineRun { span, .. } => Err(LangError::refusal(
            "machine-run-in-world1",
            *span,
            "Machine::run is forbidden inside World-1 functions and rules",
        )),
        Expr::MachineInit {
            fields,
            hook_binds,
            span,
            ..
        } => {
            if allowed_hooks.is_none() {
                return Err(LangError::refusal(
                    "machine-run-in-world1",
                    *span,
                    "Machine::init is forbidden inside World-1 functions and constants",
                ));
            }
            fields.iter().try_for_each(|(_, v)| check(v, *span))?;
            hook_binds.iter().try_for_each(|hb| {
                hb.args.iter().try_for_each(|a| check(a, hb.span))?;
                check(&hb.result, hb.span)
            })
        }
        Expr::Call { callee, args, span } => {
            if world2_names.contains(callee) {
                return Err(LangError::refusal(
                    "query-in-where",
                    *span,
                    format!("World-2 callable `{callee}` cannot be called in World 1"),
                ));
            }
            args.iter().try_for_each(|a| check(a, *span))
        }
        Expr::QualCall { ns, args, span, .. } => {
            if let Some(allowed) = allowed_hooks
                && decl_hooks.contains(ns)
                && !allowed.contains(ns)
            {
                return Err(LangError::refusal(
                    "undeclared-hook",
                    *span,
                    format!("hook `{ns}` is not declared in machine `[Hooks]` header"),
                ));
            }
            if let Some(arg_list) = args {
                arg_list.iter().try_for_each(|a| check(a, *span))?;
            }
            Ok(())
        }
        Expr::Tuple(a, b, _, sp)
        | Expr::Binary {
            lhs: a,
            rhs: b,
            span: sp,
            ..
        }
        | Expr::ListCons {
            head: a,
            tail: b,
            span: sp,
        }
        | Expr::Let {
            value: a,
            body: b,
            span: sp,
            ..
        } => {
            check(a, *sp)?;
            check(b, *sp)
        }
        Expr::Forall { pred, span, .. }
        | Expr::Exists { pred, span, .. }
        | Expr::Some(pred, span)
        | Expr::Ok(pred, span)
        | Expr::Err(pred, span)
        | Expr::Field {
            base: pred, span, ..
        }
        | Expr::Try(pred, span)
        | Expr::Unary {
            expr: pred, span, ..
        }
        | Expr::IsPat {
            expr: pred, span, ..
        } => check(pred, *span),
        Expr::MethodCall {
            base, args, span, ..
        } => {
            check(base, *span)?;
            args.iter().try_for_each(|a| check(a, *span))
        }
        Expr::ListFold {
            list: a,
            init: b,
            body: c,
            span,
            ..
        }
        | Expr::If {
            cond: a,
            then_br: b,
            else_br: c,
            span,
        } => {
            check(a, *span)?;
            check(b, *span)?;
            check(c, *span)
        }
        Expr::TemporalMatch {
            trace,
            clauses,
            then_br,
            else_br,
            span,
            ..
        } => {
            check(trace, *span)?;
            for c in clauses {
                match c {
                    QueryClause::Let(_, v, csp) => check(v, *csp)?,
                    QueryClause::Requires(e, csp) => check(e, *csp)?,
                    QueryClause::RequiresForall {
                        pred, span: csp, ..
                    } => check(pred, *csp)?,
                }
            }
            check(then_br, *span)?;
            check(else_br, *span)
        }
        Expr::CtorStruct { fields, span, .. } => {
            fields.iter().try_for_each(|(_, v)| check(v, *span))
        }
        Expr::StructLit {
            base, fields, span, ..
        } => {
            if let Some(b) = base {
                check(b, *span)?;
            }
            fields.iter().try_for_each(|(_, v)| check(v, *span))
        }
        Expr::List(es, sp) => es.iter().try_for_each(|e| check(e, *sp)),
        Expr::Assert { cond, rest, span } => {
            check(cond, *span)?;
            if let Some(r) = rest {
                check(r, *span)?;
            }
            Ok(())
        }
        Expr::Match {
            scrutinee,
            arms,
            span,
        } => {
            check(scrutinee, *span)?;
            arms.iter().try_for_each(|(_, b)| check(b, *span))
        }
        Expr::Discard(inner, sp) => check(inner, *sp),
        Expr::Lambda { body, span, .. } => check(body, *span),
        Expr::HandleEffect {
            expr: inner,
            handlers,
            span,
        } => {
            check(inner, *span)?;
            handlers.iter().try_for_each(|(_, h)| check(h, *span))
        }
        Expr::Unconstrained(..)
        | Expr::Unit(_)
        | Expr::Int(_, _)
        | Expr::BigInt(_, _)
        | Expr::Float(_, _)
        | Expr::Bool(_, _)
        | Expr::Str(_, _)
        | Expr::Var(_, _)
        | Expr::None(_) => Ok(()),
    }
}

/// `true` when `hit` holds at `expr` or at one of its subexpressions.
fn expr_any(expr: &Expr, hit: &dyn Fn(&Expr) -> bool) -> bool {
    super::ast::expr_any(expr, hit)
}

/// `true` when `expr` denotes a function of its free variables: no `unconstrained` value, no
/// effect operation lacking `#[functional]`, and no call of a non-functional `fn`.
fn expr_is_functional(expr: &Expr, pre: &PrePass) -> bool {
    !expr_any(expr, &|e| match e {
        Expr::Unconstrained(..) | Expr::MachineRun { .. } => true,
        Expr::QualCall { ns, op, .. } => {
            pre.decl_hooks.contains(ns) && !pre.functional_ops.contains(&(ns.clone(), op.clone()))
        }
        Expr::Call { callee, .. } => pre.non_functional_fns.contains(callee),
        Expr::MethodCall { method, .. } => {
            pre.non_functional_rules.contains(method)
                || (matches!(method.as_str(), "run" | "resume")
                    && !pre.non_functional_rules.is_empty())
        }
        _ => false,
    })
}

/// `true` when `e` contains a `?` anywhere.
fn expr_contains_try(e: &Expr) -> bool {
    expr_any(e, &|x| matches!(x, Expr::Try(..)))
}

/// `true` when a payload, condition or scrutinee of `st` contains a `?`.
fn state_expr_contains_try(st: &StateExpr) -> bool {
    match st {
        StateExpr::Unit(_) => false,
        StateExpr::Tuple(_, xs) => xs.iter().any(expr_contains_try),
        StateExpr::Struct(_, fs) => fs.iter().any(|(_, x)| expr_contains_try(x)),
        StateExpr::If {
            cond,
            then_st,
            else_st,
        } => {
            expr_contains_try(cond)
                || state_expr_contains_try(then_st)
                || state_expr_contains_try(else_st)
        }
        StateExpr::Match { scrutinee, arms } => {
            expr_contains_try(scrutinee) || arms.iter().any(|(_, s)| state_expr_contains_try(s))
        }
    }
}

/// `true` when the top-level shape of `e` is `x?`.
const fn is_top_level_try(e: &Expr) -> bool {
    matches!(e, Expr::Try(..))
}

/// `true` when `p` matches every value of its type (no literal, constructor, or list shape).
fn pat_is_irrefutable_shape(p: &Pat) -> bool {
    match p {
        Pat::Wild(_) | Pat::Var(_, _) => true,
        Pat::Tuple(a, b, _, _) => pat_is_irrefutable_shape(a) && pat_is_irrefutable_shape(b),
        Pat::TupleList(ps, _) => ps.iter().all(pat_is_irrefutable_shape),
        Pat::At(_, inner, _) => pat_is_irrefutable_shape(inner),
        Pat::Struct { fields, .. } => fields.iter().all(|fp| match fp {
            FieldPat::Named(_, sub) => pat_is_irrefutable_shape(sub),
            FieldPat::Shorthand(_) | FieldPat::Rest => true,
        }),
        _ => false,
    }
}

/// Static checks for rule-local `requires … else` / `let … else` clauses (EF-10, §1.4).
#[expect(
    clippy::too_many_lines,
    reason = "one refusal per else-arm well-formedness condition"
)]
fn validate_else_clauses(
    machine_name: &str,
    rule: &RuleDecl,
    rule_names: &BTreeSet<String>,
    tape_map: &BTreeMap<String, &CoreTape>,
    has_emits: bool,
    pre: &PrePass,
) -> Result<(), LangError> {
    if rule.name.contains("__else") {
        return Err(LangError::refusal(
            "reserved-rule-suffix",
            rule.span,
            format!(
                "rule name `{}` uses the reserved `__else` suffix of generated else twins",
                rule.name
            ),
        ));
    }
    let mut twin_names = BTreeSet::new();
    let mut prefix_functional = true;
    for (k, wc) in rule.where_clauses.iter().enumerate() {
        let (cond, pat, arm, sp) = match wc {
            WhereClause::Requires(e, _) | WhereClause::Let(_, e, _) | WhereClause::Emit(e, _) => {
                prefix_functional &= expr_is_functional(e, pre);
                continue;
            }
            WhereClause::RequiresElse(e, arm, sp) => (e, None, arm, *sp),
            WhereClause::LetElse(p, e, arm, sp) => (e, Some(p), arm, *sp),
        };
        if rule.has_input_parens || rule.input.is_some() || !rule.extra_inputs.is_empty() {
            return Err(LangError::refusal(
                "else-on-input-rule",
                sp,
                format!(
                    "rule `{}` takes inputs; callable rules are invoked by name and never reach an else twin",
                    rule.name
                ),
            ));
        }
        if !prefix_functional || !expr_is_functional(cond, pre) {
            return Err(LangError::refusal(
                "else-condition-not-functional",
                sp,
                format!(
                    "the condition of else clause {k} in rule `{}` (or an earlier clause) is not functional; mark effect operations `#[functional]` or remove `unconstrained`",
                    rule.name
                ),
            ));
        }
        if let Some(p) = pat
            && pat_is_irrefutable_shape(p)
            && !is_top_level_try(cond)
        {
            return Err(LangError::refusal(
                "else-on-irrefutable-let",
                sp,
                format!(
                    "`let … else` in rule `{}` has an irrefutable pattern and no top-level `?`, so its else arm can never fire",
                    rule.name
                ),
            ));
        }
        let mut updated = BTreeSet::new();
        let mut has_goto = false;
        for item in &arm.items {
            match item {
                ElseItem::Let(p, e, isp) => {
                    if !pat_is_irrefutable_shape(p) || expr_contains_try(e) {
                        return Err(LangError::refusal(
                            "else-arm-not-total",
                            *isp,
                            "an else arm must always fire; its `let` must be irrefutable and `?`-free",
                        ));
                    }
                }
                ElseItem::Emit(e, isp) => {
                    if !has_emits {
                        return Err(LangError::refusal(
                            "emit-without-event-tape",
                            *isp,
                            format!(
                                "`emit` used in an else arm of rule `{}` of machine `{machine_name}` without `emits`",
                                rule.name
                            ),
                        ));
                    }
                    if expr_contains_try(e) {
                        return Err(LangError::refusal(
                            "else-arm-not-total",
                            *isp,
                            "an else arm must always fire; its `emit` must be `?`-free",
                        ));
                    }
                }
                ElseItem::Update(tape, e, isp) => {
                    let Some(tinfo) = tape_map.get(tape) else {
                        return Err(LangError::refusal(
                            "else-arm-unknown-tape",
                            *isp,
                            format!("else arm of rule `{}` updates unknown tape `{tape}`", rule.name),
                        ));
                    };
                    if tinfo.readonly {
                        return Err(LangError::refusal(
                            "readonly-tape-mutation",
                            *isp,
                            format!("cannot mutate `readonly` tape `{tape}`"),
                        ));
                    }
                    if !updated.insert(tape.clone()) {
                        return Err(LangError::refusal(
                            "else-arm-duplicate-update",
                            *isp,
                            format!(
                                "else arm of rule `{}` updates tape `{tape}` twice",
                                rule.name
                            ),
                        ));
                    }
                    if expr_contains_try(e) {
                        return Err(LangError::refusal(
                            "else-arm-not-total",
                            *isp,
                            "an else arm must always fire; its tape updates must be `?`-free",
                        ));
                    }
                }
                ElseItem::Goto(st, isp) => {
                    if has_goto {
                        return Err(LangError::refusal(
                            "else-arm-not-total",
                            *isp,
                            format!(
                                "else arm of rule `{}` names more than one target state",
                                rule.name
                            ),
                        ));
                    }
                    if state_expr_contains_try(st) {
                        return Err(LangError::refusal(
                            "else-arm-not-total",
                            *isp,
                            "an else arm must always fire; its target state must be `?`-free",
                        ));
                    }
                    has_goto = true;
                }
            }
        }
        if rule.state_trans.is_some() && !has_goto {
            return Err(LangError::refusal(
                "else-arm-missing-state-target",
                arm.span,
                format!(
                    "else arm of rule `{}` in a stateful machine must name its target state with `-> State;`",
                    rule.name
                ),
            ));
        }
        let twin = arm
            .name
            .clone()
            .unwrap_or_else(|| format!("{}__else{k}", rule.name));
        if twin == rule.name || rule_names.contains(&twin) || !twin_names.insert(twin.clone()) {
            return Err(LangError::refusal(
                "duplicate-rule",
                arm.span,
                format!(
                    "else twin `{twin}` of rule `{}` collides with another rule of machine `{machine_name}`",
                    rule.name
                ),
            ));
        }
    }
    Ok(())
}

/// Extract state name from a [`StatePat`].
#[must_use]
pub fn state_pat_name(sp: &StatePat) -> &str {
    match sp {
        StatePat::Unit(s) | StatePat::Tuple(s, _) | StatePat::Struct(s, _) => s,
    }
}

/// Extract state name from a [`StateExpr`].
#[must_use]
pub fn state_expr_name(se: &StateExpr) -> &str {
    match se {
        StateExpr::Unit(s) | StateExpr::Tuple(s, _) | StateExpr::Struct(s, _) => s,
        StateExpr::If { then_st, .. } => state_expr_name(then_st),
        StateExpr::Match { arms, .. } => arms.first().map_or("", |(_, st)| state_expr_name(st)),
    }
}

#[cfg(test)]
mod world1_tests {
    use super::check_world1_expr;
    use crate::lang::ast::{Expr, TopItem};
    use crate::lang::span::Span;
    use std::collections::BTreeSet;

    fn fn_body(src: &str) -> Expr {
        crate::lang::parser::parse_program(src)
            .expect("parse")
            .items
            .into_iter()
            .find_map(|item| match item {
                TopItem::Fn(f) => Some(f.body),
                _ => None,
            })
            .expect("fn item")
    }

    /// World-1 refusal code for the first `fn` body in `src`, with World-2 callable `q` and
    /// declared hook `Io`. `in_rule` checks the body as a rule that declares no hooks.
    fn refusal(src: &str, in_rule: bool) -> Option<&'static str> {
        let world2 = BTreeSet::from(["q".to_owned()]);
        let hooks = BTreeSet::from(["Io".to_owned()]);
        let allowed = BTreeSet::new();
        check_world1_expr(
            &fn_body(src),
            &world2,
            &hooks,
            in_rule.then_some(&allowed),
            Span::default(),
        )
        .err()
        .and_then(|e| e.refusal_code())
    }

    fn temporal(clause: &str) -> String {
        format!(
            "fn f(tr: Trace<M>) -> Bool {{
                match (tr) {{
                    [.., s1, mid @ .., s2, ..] where {{ {clause} }} => true,
                    _ => false,
                }}
            }}"
        )
    }

    #[test]
    fn temporal_clauses_are_world1_checked() {
        for clause in [
            "requires q(s1);",
            "let x = q(s1); requires x;",
            "requires forall m in mid. q(m);",
        ] {
            assert_eq!(
                refusal(&temporal(clause), false),
                Some("query-in-where"),
                "{clause}"
            );
        }
        assert_eq!(
            refusal(&temporal("requires Io::read() == 0;"), true),
            Some("undeclared-hook")
        );
        assert_eq!(refusal(&temporal("requires s1 == s2;"), false), None);
    }

    #[test]
    fn machine_init_hook_binds_are_world1_checked() {
        assert_eq!(
            refusal(
                "fn f() -> Int { let t = Job::init({ n: 0 }) with { Io::read() => q(1) }; 0 }",
                true
            ),
            Some("query-in-where")
        );
        assert_eq!(
            refusal(
                "fn f() -> Int { let t = Job::init({ n: 0 }) with { Io::read(q(1)) => 1 }; 0 }",
                true
            ),
            Some("query-in-where")
        );
        assert_eq!(
            refusal(
                "fn f() -> Int { let t = Job::init({ n: 0 }) with { Io::read() => 1 }; 0 }",
                true
            ),
            None
        );
    }
}

#[cfg(test)]
mod elaboration_tests {
    use crate::lang::elaborate_spec;

    fn code(src: &str) -> Option<&'static str> {
        elaborate_spec(src).err().and_then(|e| e.refusal_code())
    }

    const BASE: &str = "machine B { tapes { done: Bool } rule finish { done: false => true, } }\n";

    const STATED: &str = "machine S {
        tapes { n: Int }
        states { A, Mid, terminal C }
        rule go: A -> Mid { n: k => k + 1, }
    }\n";

    #[test]
    fn override_must_keep_the_base_signature() {
        assert_eq!(
            code(&format!(
                "{BASE}machine D refines B {{ override rule finish {{ done: false => true, }} }}"
            )),
            None
        );
        assert_eq!(
            code(&format!(
                "{BASE}machine D refines B {{ override rule finish(x: Int) {{ done: false => true, }} }}"
            )),
            Some("override-signature-mismatch")
        );
        assert_eq!(
            code(&format!(
                "{STATED}machine T refines S {{ override rule go: A -> C {{ n: k => k + 2, }} }}"
            )),
            Some("override-signature-mismatch")
        );
        assert_eq!(
            code(&format!(
                "{STATED}machine T refines S {{ override rule go: A -> Mid {{ n: k => k + 2, }} }}"
            )),
            None
        );
    }

    #[test]
    fn refinement_chain_elaborates_each_machine_once() {
        let chain = format!(
            "{BASE}machine D refines B {{ override rule finish {{ done: false => true, }} }}
             machine C refines D {{ override rule finish {{ done: false => true, }} }}
             test go {{ let c = C::run({{ done: false }}); c.last.tapes.done }}"
        );
        if let Err(e) = elaborate_spec(&chain) {
            panic!("a two-level refinement chain must elaborate: {e}");
        }
    }

    #[test]
    fn parent_rule_cannot_read_a_submachine_tape() {
        let src = |read: &str| {
            format!(
                "machine Inner {{ tapes {{ a: U8 }} rule bump() {{ a: v => v + 1, }} }}
                 machine Outer {{ tapes {{ inner: Inner, seen: U8 }}
                     rule peek() {{ inner: i => i.bump(), seen: s => {read}, }} }}"
            )
        };
        assert_eq!(code(&src("i.a")), Some("private-submachine-tape"));
        assert_eq!(code(&src("s")), None);
    }

    #[test]
    fn guardedness_has_one_oracle() {
        let rules = |src: &str| -> Vec<(bool, bool)> {
            crate::lang::parser::parse_program(src)
                .expect("parse")
                .items
                .into_iter()
                .filter_map(|item| match item {
                    crate::lang::ast::TopItem::Machine(m) => Some(m.items),
                    _ => None,
                })
                .flatten()
                .filter_map(|item| match item {
                    crate::lang::ast::MachineItem::Rule(r) => Some((
                        crate::lang::compose::rule_is_guarded(&r),
                        crate::lang::compose::rule_may_skip(&r),
                    )),
                    _ => None,
                })
                .collect()
        };
        assert_eq!(
            rules(
                "machine M { tapes { n: Int }
                     rule total() { n: k => k + 1, }
                     rule guarded() { n: k => k + 1, } where { requires k > 0; }
                     rule refutable() { n: 0 => 1, }
                     rule tried(o: Option<Int>) { n: k => k + o?, } }"
            ),
            [(false, false), (true, true), (true, true), (true, true)]
        );
    }

    #[test]
    fn at_most_one_emit_per_rule() {
        let src = |emits: &str| {
            format!(
                "enum Ev {{ Tick }}
                 machine M emits Ev {{ tapes {{ done: Bool }}
                     rule finish {{ done: false => true, }} where {{ {emits} }} }}"
            )
        };
        assert_eq!(
            code(&src("emit Ev::Tick; emit Ev::Tick;")),
            Some("multiple-emits-per-rule")
        );
        assert_ne!(code(&src("emit Ev::Tick;")), Some("multiple-emits-per-rule"));
    }

    #[test]
    fn mutual_recursion_cannot_borrow_self_measures() {
        let pair = |kw: &str, attr: &str| {
            format!(
                "{attr} {kw} even(n: U64) -> Bool {{ if n == 0 {{ true }} else {{ odd(n - 1) }} }}
                 {attr} {kw} odd(n: U64) -> Bool {{ if n == 0 {{ false }} else {{ even(n - 1) }} }}"
            )
        };
        assert_eq!(
            code(&pair("fn", "#[decreases(n)]")),
            Some("mutual-recursion-measure")
        );
        assert_ne!(
            code(&pair("partial fn", "")),
            Some("mutual-recursion-measure")
        );
    }

    #[test]
    fn handle_arm_must_name_a_declared_state() {
        let src = |state: &str| {
            format!(
                "machine W {{
                     tapes {{ a: U8 }}
                     states {{ Run, Wait, terminal Done }}
                     rule ask: Run -> Wait {{ a: av => av, }}
                     rule feed(x: U8): Wait -> Done {{ a: av => av + x, }}
                 }}
                 test t {{ let r = W::run({{ a: 1 }}) handle {{ {state} => feed(7), }}; r.last.tapes.a }}"
            )
        };
        assert_eq!(code(&src("Missing")), Some("unknown-machine-state"));
        assert_eq!(code(&src("Wait")), None);
    }

    const MEM: &str = "effect Mem { fn read(addr: U16) -> U8; }
        machine Ram { tapes { cells: List<U8> }
            rule read(addr: U16) -> U8 { cells: r, } where { List::get_or(r, U16::to_u64(addr), 0) } }\n";

    fn board(cpu_where: &str) -> String {
        format!(
            "machine Cpu [Mem] {{ tapes {{ a: U8 }} rule step() {{ a: av => v, }} where {{ {cpu_where} }} }}
             machine Board {{ tapes {{ cpu: Cpu, ram: Ram }}
                 rule cycle() {{ cpu: c => c1, ram: m => m1, }}
                 where {{ let (c1, m1) = handle c.step() with Mem => m; }} }}"
        )
    }

    #[test]
    fn handled_effect_cannot_escape_through_a_function() {
        assert_eq!(code(&format!("{MEM}{}", board("let v = Mem::read(0);"))), None);
        assert_eq!(
            code(&format!(
                "{MEM}fn fetch(p: U16) -> U8 {{ Mem::read(p) }}\n{}",
                board("let v = fetch(0);")
            )),
            Some("effect-escapes-handler")
        );
    }

    #[test]
    fn effect_handler_must_be_stateless() {
        let stateful = "effect Mem { fn read(addr: U16) -> U8; }
            machine Ram { tapes { cells: List<U8> } states { On, terminal Off }
                rule read(addr: U16) -> U8 : On -> On { cells: r, } where { List::get_or(r, U16::to_u64(addr), 0) } }\n";
        assert_eq!(
            code(&format!("{stateful}{}", board("let v = Mem::read(0);"))),
            Some("stateful-effect-handler")
        );
    }

    #[test]
    fn pool_spawn_cannot_insert_a_terminal_member() {
        let src = |spawned: &str| {
            format!(
                "machine Shot {{ tapes {{ ttl: U64 }} states {{ Flying, terminal Gone }}
                     rule pop: Flying -> Gone {{ ttl: t => t, }} }}
                 machine Arena {{ tapes {{ shots: Pool<Shot> }}
                     rule fire() {{ shots: p => Pool::spawn(p, {spawned}), }} }}"
            )
        };
        assert_eq!(
            code(&src("Shot::init({ ttl: 3 }).pop()")),
            Some("pool-spawn-terminal")
        );
        assert_ne!(code(&src("Shot::init({ ttl: 3 })")), Some("pool-spawn-terminal"));
    }

    #[test]
    fn diamond_token_spreads_are_deduplicated() {
        let src = r#"tokens Base { #[skip] Ws = "[ \t]+", Num: Int = "[0-9]+", }
            tokens Left { ..Base, }
            tokens Right { ..Base, }
            tokens Both { ..Left, ..Right, }
            enum E { Lit(Int) }
            grammar G : Both <-> E { E { Num(n) <-> E::Lit(n); } }"#;
        if let Err(e) = elaborate_spec(src) {
            panic!("a token reached twice through spreads is one token: {e}");
        }
    }

    #[test]
    fn grammar_productions_are_typed_against_their_constructor() {
        let src = |second: &str| {
            format!(
                r#"tokens Lex {{ #[skip] Ws = "[ \t]+", Num: Int = "[0-9]+", Id: Str = "[a-z]+", }}
                   enum E {{ Lit(Int), Pair(Int, Str) }}
                   grammar G : Lex <-> E {{ E {{
                       Num(n) <-> E::Lit(n);
                       "(" Num(a) "," {second}(b) ")" <-> E::Pair(a, b);
                   }} }}"#
            )
        };
        assert_eq!(code(&src("Num")), Some("type-mismatch"));
        assert_eq!(code(&src("Id")), None);
    }

    #[test]
    fn try_needs_a_propagation_target() {
        assert_eq!(
            code("fn f(xs: List<Option<Int>>) -> List<Int> { List::map(xs, |o| o?) }"),
            Some("try-without-target")
        );
        assert_eq!(
            code("fn f(o: Option<Int>) -> Option<Int> { Option::Some(o? + 1) }"),
            None
        );
    }
}
