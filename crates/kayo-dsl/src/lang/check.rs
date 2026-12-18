#![forbid(unsafe_code)]
//! Single-pass static validator and elaborator from surface [`Program`] to sealed [`CoreProgram`].

use crate::lang::ast::DeclNamespace as Ns;
use crate::lang::ast::{
    AttrItem, BinOp, BitField, EnumDecl, Expr, FieldPat, FnDecl, GrammarDeclBlock, GrammarItemDecl,
    GrammarRhs, LawBody, LawDecl, MachineDecl, MachineItem, MappingArm, MappingDecl, Param, Pat,
    Program, RuleDecl, StateExpr, StatePat, StructDecl, TapeDecl, TokenDecl, TokenGroupEntry,
    TopItem, TypeExpr, WhereClause,
};
use crate::lang::compose::{
    SubmachineContext, check_fn_linearity, data_linearities, desugar_expr,
    elaborate_hierarchical_machine, rewrite_with_decls,
};
use crate::lang::core_ir::{
    CoreConst, CoreGrammar, CoreGrammarRule, CoreMachine, CoreModule, CoreNonTerm, CoreProgram,
    CoreTape, CoreTokenSpec, GrammarSourceKind, IntWidth, OverlapSummary,
};
use crate::lang::span::{LangError, Span};
use std::collections::{BTreeMap, BTreeSet};

struct PrePass {
    query_names: BTreeSet<String>,
    decl_hooks: BTreeSet<String>,
    machine_names: BTreeSet<String>,
    mapping_names: BTreeSet<String>,
    scanner_machines: BTreeMap<String, MachineDecl>,
    enum_variants: BTreeMap<String, BTreeSet<String>>,
    fn_ret_types: BTreeMap<String, TypeExpr>,
}

fn collect_prepass(program: &Program) -> PrePass {
    let mut pre = PrePass {
        query_names: BTreeSet::new(),
        decl_hooks: BTreeSet::new(),
        machine_names: BTreeSet::new(),
        mapping_names: BTreeSet::new(),
        scanner_machines: BTreeMap::new(),
        enum_variants: BTreeMap::new(),
        fn_ret_types: BTreeMap::new(),
    };
    for item in &program.items {
        match item {
            TopItem::Query(q) => {
                pre.query_names.insert(q.name.clone());
            }
            TopItem::Effect(h) => {
                pre.decl_hooks.insert(h.name.clone());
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
            TopItem::Fn(f) => {
                pre.fn_ret_types.insert(f.name.clone(), f.ret_ty.clone());
            }
            _ => {}
        }
    }
    pre
}

/// Validate and elaborate a parsed [`Program`] into a sealed [`CoreProgram`].
///
/// # Errors
///
/// Returns [`LangError::Refusal`] with the exact canonical Stage-0 refusal code on any static
/// violation.
#[expect(clippy::too_many_lines, clippy::large_stack_frames, reason = "top-level single-pass elaborator dispatch")]
pub fn check_and_elaborate(program: &Program) -> Result<CoreProgram, LangError> {
    let pre = collect_prepass(program);
    let declared_structs: Vec<StructDecl> = program
        .items
        .iter()
        .filter_map(|it| match it {
            TopItem::Struct(s) => Some(s.clone()),
            _ => None,
        })
        .collect();
    let decls = super::usefulness::PatternDecls::new(program);
    let struct_linearity = data_linearities(&declared_structs, &decls);
    let check_law_resources = |law: &LawDecl| match &law.body {
        LawBody::ForallVal { params, body } => {
            check_fn_linearity(params, body, &struct_linearity, &decls)
        }
        LawBody::Expr(body) | LawBody::Steps { body, .. } | LawBody::Runs { body, .. } => {
            check_fn_linearity(&[], body, &struct_linearity, &decls)
        }
    };

    let mut structs: Vec<StructDecl> = Vec::new();
    let mut enums: Vec<EnumDecl> = Vec::new();
    let mut consts: Vec<CoreConst> = Vec::new();
    let mut hooks = Vec::new();
    let mut fns: Vec<FnDecl> = Vec::new();
    let mut mappings: Vec<MappingDecl> = Vec::new();
    let mut grammars: Vec<CoreGrammar> = Vec::new();
    let mut machines: Vec<CoreMachine> = Vec::new();
    let mut machine_map: BTreeMap<String, CoreMachine> = BTreeMap::new();
    let mut effect_map: BTreeMap<String, crate::lang::ast::HookDecl> = BTreeMap::new();
    let mut synthesized_machines: BTreeSet<String> = BTreeSet::new();
    let mut synthesized_pools: BTreeSet<String> = BTreeSet::new();
    let mut synthesized_handlers: BTreeSet<String> = BTreeSet::new();
    let mut fresh_counter: usize = 0;
    let mut laws: Vec<LawDecl> = Vec::new();
    let mut queries = Vec::new();
    let mut tape_groups: BTreeMap<String, Vec<CoreTape>> = BTreeMap::new();
    let mut token_groups: BTreeMap<String, Vec<CoreTokenSpec>> = BTreeMap::new();
    let mut decl_modules = program.decl_modules.clone();

    for item in &program.items {
        match item {
            TopItem::Import { .. } => {}
            TopItem::Struct(s) => structs.push(s.clone()),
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
                enums.push(e.clone());
            }
            TopItem::Effect(h) => {
                h.laws.iter().try_for_each(check_law_resources)?;
                effect_map.insert(h.name.clone(), h.clone());
                hooks.push(h.clone());
            }
            TopItem::Const {
                name,
                ty,
                value,
                span,
            } => {
                check_world1_expr(value, &pre.query_names, &pre.decl_hooks, None, *span)?;
                check_fn_linearity(&[], value, &struct_linearity, &decls)?;
                consts.push(CoreConst {
                    name: name.clone(),
                    ty: ty.clone(),
                    value: desugar_expr(value, &mut fresh_counter),
                });
            }
            TopItem::Fn(f) => {
                check_world1_expr(&f.body, &pre.query_names, &pre.decl_hooks, None, f.span)?;
                if let Some(req) = &f.requires {
                    check_world1_expr(req, &pre.query_names, &pre.decl_hooks, None, f.span)?;
                }
                super::compose::check_body_linearity(
                    &f.params,
                    f.decreases.iter().chain(&f.requires),
                    &f.body,
                    &struct_linearity,
                    &decls,
                )?;
                let mut f_clean = f.as_ref().clone();
                f_clean.body = desugar_expr(&f_clean.body, &mut fresh_counter);
                if let Some(req) = f_clean.requires {
                    f_clean.requires = Some(desugar_expr(&req, &mut fresh_counter));
                }
                fns.push(f_clean);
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
                            specs.extend(base.iter().cloned());
                        }
                        TokenGroupEntry::Token(td) => specs.push(token_decl_to_spec(td)),
                    }
                }
                token_groups.insert(name.clone(), specs);
            }
            TopItem::Mapping(m) => {
                validate_mapping(m, &pre.enum_variants)?;
                let (dec_fn, enc_fn) = synthesize_mapping_fns(m);
                if let Some(owner) = decl_modules.get(Ns::Mapping, &m.name).cloned() {
                    decl_modules.insert((Ns::Fn, dec_fn.name.clone()), owner.clone());
                    decl_modules.insert((Ns::Fn, enc_fn.name.clone()), owner);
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
                let mut sealed = seal_machine(m, &tape_groups, &machine_map, &pre)?;
                super::compose::check_machine_linearity(&sealed, &struct_linearity, &decls)?;
                let mut sctx = SubmachineContext {
                    structs: &mut structs,
                    enums: &mut enums,
                    fns: &mut fns,
                    machines: &machine_map,
                    effects: &effect_map,
                    synthesized_machines: &mut synthesized_machines,
                    synthesized_pools: &mut synthesized_pools,
                    synthesized_handlers: &mut synthesized_handlers,
                    fresh_counter: &mut fresh_counter,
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
                        decl_modules.insert((Ns::Fn, f.name.clone()), owner.clone());
                    }
                }
                desugar_machine_rules(&mut sealed, &mut fresh_counter);
                machine_map.insert(sealed.name.clone(), sealed.clone());
                machines.push(sealed);
            }
            TopItem::Law(l) => {
                validate_law(l, &machine_map)?;
                check_law_resources(l)?;
                laws.push(desugar_law(l, &mut fresh_counter));
            }
            TopItem::Query(q) => {
                check_fn_linearity(&q.params, &q.body, &struct_linearity, &decls)?;
                let mut q_clean = q.clone();
                let rewritten = rewrite_with_decls(&q_clean.body, &machine_map);
                q_clean.body = desugar_expr(&rewritten, &mut fresh_counter);
                queries.push(q_clean);
            }
        }
    }

    crate::lang::usefulness::check_program_matches(
        program,
        &crate::lang::usefulness::enum_sigs(&enums, &machines),
    )?;

    let mut tests = Vec::with_capacity(program.tests.len());
    for t in &program.tests {
        check_fn_linearity(&[], &t.body, &struct_linearity, &decls)?;
        let mut t_clean = t.clone();
        let rewritten = rewrite_with_decls(&t_clean.body, &machine_map);
        t_clean.body = desugar_expr(&rewritten, &mut fresh_counter);
        tests.push(t_clean);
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

    let overlaps = analyze_machine_overlaps(&machines);
    let mut core = CoreProgram {
        semantic_digest: String::new(),
        structs,
        enums,
        consts,
        hooks,
        fns,
        mappings,
        grammars,
        machines,
        laws,
        queries,
        tests,
        tape_groups,
        overlaps,
        modules,
        decl_modules,
        pub_decls: program.pub_decls.clone(),
        fn_effects: BTreeMap::new(),
        fn_recursion: BTreeMap::new(),
    };
    desugar_tuple_field_indices_in_core(&mut core)?;
    core.semantic_digest = core.compute_world1_digest();
    crate::lang::analyze::analyze_core_program(&mut core);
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

    Ok(CoreGrammar {
        name: g.name.clone(),
        source_kind,
        ast_ty: g.ast_ty.clone(),
        tokens,
        rules,
        nonterms,
    })
}

fn validate_mapping(
    m: &MappingDecl,
    enum_variants: &BTreeMap<String, BTreeSet<String>>,
) -> Result<(), LangError> {
    let expected_bits = IntWidth::from_type(&m.src_ty).bit_width();
    for arm in &m.arms {
        if let (Some(target_bits), Pat::Bits(bfs, sp)) = (expected_bits, &arm.lhs) {
            let sum: u32 = bfs
                .iter()
                .map(|bf| match bf {
                    BitField::Lit { width, .. } | BitField::Var { width, .. } => *width,
                })
                .sum();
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
    }
    // Exhaustiveness on RHS if target is a declared enum
    if let TypeExpr::Named(ename, args) = &m.dst_ty
        && args.is_empty()
        && let Some(all_variants) = enum_variants.get(ename)
    {
        let mut covered: BTreeSet<String> = BTreeSet::new();
        let mut has_wild = false;
        for arm in &m.arms {
            collect_pat_enum_variants(&arm.rhs, ename, &mut covered, &mut has_wild);
        }
        if !has_wild && covered.len() < all_variants.len() {
            let missing: Vec<&str> = all_variants
                .difference(&covered)
                .map(String::as_str)
                .collect();
            return Err(LangError::refusal(
                "non-exhaustive-mapping",
                m.span,
                format!(
                    "mapping `{}` does not cover `{ename}` variant(s): {}",
                    m.name,
                    missing.join(", ")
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
        .map(|arm| (arm.rhs.clone(), pat_to_expr(&arm.lhs, sp)))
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
        Pat::Tuple(a, b, _) => Expr::Tuple(
            Box::new(pat_to_expr(a, sp)),
            Box::new(pat_to_expr(b, sp)),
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
            let total: u32 = bfs
                .iter()
                .map(|b| match b {
                    BitField::Lit { width, .. } | BitField::Var { width, .. } => *width,
                })
                .sum();
            encode_bit_fields(bfs, total, sp)
        }
        _ => Expr::Int(0, sp),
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

fn encode_bit_fields(bfs: &[BitField], rem: u32, sp: Span) -> Expr {
    if bfs.is_empty() {
        return Expr::Int(0, sp);
    }
    let (val_expr, w) = match &bfs[0] {
        BitField::Lit { value, width, .. } => (Expr::Int(*value, sp), *width),
        BitField::Var { name, width, .. } => (Expr::Var(name.clone(), sp), *width),
    };
    let mask = (1i128 << w) - 1;
    let shift = rem.saturating_sub(w);
    let masked = Expr::Binary {
        op: BinOp::BitAnd,
        lhs: Box::new(val_expr),
        rhs: Box::new(Expr::Int(mask, sp)),
        span: sp,
    };
    let shifted = Expr::Binary {
        op: BinOp::Shl,
        lhs: Box::new(masked),
        rhs: Box::new(Expr::Int(i128::from(shift), sp)),
        span: sp,
    };
    let rest = encode_bit_fields(&bfs[1..], shift, sp);
    Expr::Binary {
        op: BinOp::BitOr,
        lhs: Box::new(shifted),
        rhs: Box::new(rest),
        span: sp,
    }
}

fn seal_machine(
    m: &MachineDecl,
    tape_groups: &BTreeMap<String, Vec<CoreTape>>,
    existing_machines: &BTreeMap<String, CoreMachine>,
    pre: &PrePass,
) -> Result<CoreMachine, LangError> {
    let (mut hooks, mut emits, mut tapes, mut states, mut rules) =
        if let Some((base_name, _proj)) = &m.refines {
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
            MachineItem::Rule(r) => apply_machine_rule(&mut rules, r)?,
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

    let tape_map: BTreeMap<String, &CoreTape> =
        tapes.iter().map(|t| (t.name.clone(), t)).collect();
    let state_names: BTreeSet<String> = states.iter().map(|s| s.name.clone()).collect();
    let terminal_states: BTreeSet<String> = states
        .iter()
        .filter(|s| s.is_terminal)
        .map(|s| s.name.clone())
        .collect();
    let allowed_hooks: BTreeSet<String> = hooks.iter().cloned().collect();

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
        )?;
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

fn apply_machine_rule(rules: &mut Vec<RuleDecl>, r: &RuleDecl) -> Result<(), LangError> {
    if r.is_override {
        if let Some(pos) = rules.iter().position(|x| x.name == r.name) {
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
#[expect(clippy::too_many_lines, reason = "validates sealed machine rule diffs, states, params, and where clauses")]
fn validate_sealed_rule(
    machine_name: &str,
    rule: &RuleDecl,
    tape_map: &BTreeMap<String, &CoreTape>,
    state_names: &BTreeSet<String>,
    terminal_states: &BTreeSet<String>,
    allowed_hooks: &BTreeSet<String>,
    has_emits: bool,
    pre: &PrePass,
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
                format!("rule `{}` parameter `{pname}` shadows tape `{pname}`", rule.name),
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
        }
    }
    if let Some(ret_expr) = &rule.ret_expr {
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

fn desugar_state_expr(se: &StateExpr, counter: &mut usize) -> StateExpr {
    match se {
        StateExpr::Unit(s) => StateExpr::Unit(s.clone()),
        StateExpr::Tuple(s, args) => StateExpr::Tuple(
            s.clone(),
            args.iter().map(|a| desugar_expr(a, counter)).collect(),
        ),
        StateExpr::Struct(s, fields) => StateExpr::Struct(
            s.clone(),
            fields
                .iter()
                .map(|(k, v)| (k.clone(), desugar_expr(v, counter)))
                .collect(),
        ),
        StateExpr::If {
            cond,
            then_st,
            else_st,
        } => StateExpr::If {
            cond: Box::new(desugar_expr(cond, counter)),
            then_st: Box::new(desugar_state_expr(then_st, counter)),
            else_st: Box::new(desugar_state_expr(else_st, counter)),
        },
        StateExpr::Match { scrutinee, arms } => StateExpr::Match {
            scrutinee: Box::new(desugar_expr(scrutinee, counter)),
            arms: arms
                .iter()
                .map(|(p, st)| (p.clone(), desugar_state_expr(st, counter)))
                .collect(),
        },
    }
}

fn desugar_machine_rules(m: &mut CoreMachine, counter: &mut usize) {
    for r in &mut m.rules {
        if let Some(st) = &mut r.state_trans {
            st.to = desugar_state_expr(&st.to, counter);
        }
        for d in &mut r.diffs {
            if let Some(a) = &d.after {
                d.after = Some(desugar_expr(a, counter));
            }
        }
        for wc in &mut r.where_clauses {
            match wc {
                WhereClause::Requires(e, _) | WhereClause::Emit(e, _) | WhereClause::Let(_, e, _) => {
                    *e = desugar_expr(e, counter);
                }
            }
        }
        if let Some(re) = &r.ret_expr {
            r.ret_expr = Some(desugar_expr(re, counter));
        }
    }
}

fn desugar_law(l: &LawDecl, counter: &mut usize) -> LawDecl {
    let body = match &l.body {
        LawBody::Expr(e) => LawBody::Expr(desugar_expr(e, counter)),
        LawBody::ForallVal { params, body } => LawBody::ForallVal {
            params: params.clone(),
            body: desugar_expr(body, counter),
        },
        LawBody::Steps {
            s1,
            s2,
            machine,
            kind,
            body,
        } => LawBody::Steps {
            s1: s1.clone(),
            s2: s2.clone(),
            machine: machine.clone(),
            kind: kind.clone(),
            body: desugar_expr(body, counter),
        },
        LawBody::Runs {
            first,
            mid,
            last,
            machine,
            kind,
            body,
        } => LawBody::Runs {
            first: first.clone(),
            mid: mid.clone(),
            last: last.clone(),
            machine: machine.clone(),
            kind: kind.clone(),
            body: desugar_expr(body, counter),
        },
    };
    LawDecl {
        name: l.name.clone(),
        body,
        span: l.span,
    }
}

fn check_rule_expr(
    e: &Expr,
    allowed_hooks: &BTreeSet<String>,
    sp: Span,
    pre: &PrePass,
) -> Result<(), LangError> {
    check_world1_expr(e, &pre.query_names, &pre.decl_hooks, Some(allowed_hooks), sp)?;
    check_no_result_try_in_rule(e, &pre.fn_ret_types)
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

#[expect(clippy::too_many_lines, reason = "enforces World-1 isolation across all Expr variants")]
fn check_world1_expr(
    expr: &Expr,
    query_names: &BTreeSet<String>,
    decl_hooks: &BTreeSet<String>,
    allowed_hooks: Option<&BTreeSet<String>>,
    _fallback_span: Span,
) -> Result<(), LangError> {
    let check = |e: &Expr, sp: Span| check_world1_expr(e, query_names, decl_hooks, allowed_hooks, sp);
    match expr {
        Expr::MachineRun { span, .. } => Err(LangError::refusal(
            "machine-run-in-world1",
            *span,
            "Machine::run is forbidden inside World-1 functions and rules",
        )),
        Expr::MachineInit { fields, span, .. } => {
            if allowed_hooks.is_none() {
                return Err(LangError::refusal(
                    "machine-run-in-world1",
                    *span,
                    "Machine::init is forbidden inside World-1 functions and constants",
                ));
            }
            fields.iter().try_for_each(|(_, v)| check(v, *span))
        }
        Expr::Call { callee, args, span } => {
            if query_names.contains(callee) {
                return Err(LangError::refusal(
                    "query-in-where",
                    *span,
                    format!("World-2 query `{callee}` cannot be called in World 1"),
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
        Expr::Tuple(a, b, sp)
        | Expr::Binary { lhs: a, rhs: b, span: sp, .. }
        | Expr::ListCons { head: a, tail: b, span: sp }
        | Expr::Let { value: a, body: b, span: sp, .. } => {
            check(a, *sp)?;
            check(b, *sp)
        }
        Expr::Forall { pred, span, .. }
        | Expr::Exists { pred, span, .. }
        | Expr::Some(pred, span)
        | Expr::Ok(pred, span)
        | Expr::Err(pred, span)
        | Expr::Field { base: pred, span, .. }
        | Expr::Try(pred, span)
        | Expr::Unary { expr: pred, span, .. }
        | Expr::IsPat { expr: pred, span, .. } => check(pred, *span),
        Expr::MethodCall { base, args, span, .. } => {
            check(base, *span)?;
            args.iter().try_for_each(|a| check(a, *span))
        }
        Expr::ListFold { list: a, init: b, body: c, span, .. }
        | Expr::If { cond: a, then_br: b, else_br: c, span }
        | Expr::TemporalMatch { trace: a, then_br: b, else_br: c, span, .. } => {
            check(a, *span)?;
            check(b, *span)?;
            check(c, *span)
        }
        Expr::CtorStruct { fields, span, .. } => {
            fields.iter().try_for_each(|(_, v)| check(v, *span))
        }
        Expr::StructLit { base, fields, span, .. } => {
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
        Expr::Match { scrutinee, arms, span } => {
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
        Expr::Unit(_)
        | Expr::Int(_, _)
        | Expr::BigInt(_, _)
        | Expr::Bool(_, _)
        | Expr::Str(_, _)
        | Expr::Var(_, _)
        | Expr::None(_) => {
            Ok(())
        }
    }
}

fn check_no_result_try_in_rule(
    expr: &Expr,
    fn_ret_types: &BTreeMap<String, TypeExpr>,
) -> Result<(), LangError> {
    match expr {
        Expr::Try(inner, sp) => {
            let is_result = match inner.as_ref() {
                Expr::Ok(_, _) | Expr::Err(_, _) => true,
                Expr::Call { callee, .. } => {
                    matches!(fn_ret_types.get(callee), Some(TypeExpr::Result(_, _)))
                }
                _ => false,
            };
            if is_result {
                return Err(LangError::refusal(
                    "result-try-in-rule",
                    *sp,
                    "`?` on `Result` is forbidden inside machine rules (use `Option` only)",
                ));
            }
            check_no_result_try_in_rule(inner, fn_ret_types)
        }
        Expr::Tuple(a, b, _)
        | Expr::Binary { lhs: a, rhs: b, .. }
        | Expr::Let { value: a, body: b, .. } => {
            check_no_result_try_in_rule(a, fn_ret_types)?;
            check_no_result_try_in_rule(b, fn_ret_types)
        }
        Expr::If { cond, then_br, else_br, .. } => {
            check_no_result_try_in_rule(cond, fn_ret_types)?;
            check_no_result_try_in_rule(then_br, fn_ret_types)?;
            check_no_result_try_in_rule(else_br, fn_ret_types)
        }
        Expr::Match { scrutinee, arms, .. } => {
            check_no_result_try_in_rule(scrutinee, fn_ret_types)?;
            for (_, b) in arms {
                check_no_result_try_in_rule(b, fn_ret_types)?;
            }
            Ok(())
        }
        Expr::Call { args, .. } => {
            for a in args {
                check_no_result_try_in_rule(a, fn_ret_types)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

fn collect_pat_enum_variants(
    pat: &Pat,
    ename: &str,
    out: &mut BTreeSet<String>,
    has_wild: &mut bool,
) {
    match pat {
        Pat::Wild(_) | Pat::Var(_, _) => *has_wild = true,
        Pat::At(_, p, _) => collect_pat_enum_variants(p, ename, out, has_wild),
        Pat::Or(a, b, _) => {
            collect_pat_enum_variants(a, ename, out, has_wild);
            collect_pat_enum_variants(b, ename, out, has_wild);
        }
        Pat::Ctor {
            enum_name, variant, ..
        }
        | Pat::CtorStruct {
            enum_name, variant, ..
        } if enum_name == ename => {
            out.insert(variant.clone());
        }
        _ => {}
    }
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
        StateExpr::Match { arms, .. } => arms
            .first()
            .map_or("", |(_, st)| state_expr_name(st)),
    }
}

fn analyze_machine_overlaps(machines: &[CoreMachine]) -> OverlapSummary {
    let mut summary = OverlapSummary::default();
    for m in machines {
        let auto_rules: Vec<&RuleDecl> = m
            .rules
            .iter()
            .filter(|r| !r.has_input_parens && r.input.is_none())
            .collect();
        for i in 0..auto_rules.len() {
            for j in (i + 1)..auto_rules.len() {
                let a = auto_rules[i];
                let b = auto_rules[j];
                if rules_provably_disjoint(a, b) {
                    summary.proven_disjoint += 1;
                } else {
                    summary
                        .unresolved
                        .push(format!("{}: {} <-> {}", m.name, a.name, b.name));
                }
            }
        }
    }
    summary
}

pub(crate) fn rules_provably_disjoint(a: &RuleDecl, b: &RuleDecl) -> bool {
    // 1. Different typestate `From` states => disjoint
    if let (Some(sa), Some(sb)) = (&a.state_trans, &b.state_trans)
        && state_pat_name(&sa.from) != state_pat_name(&sb.from)
    {
        return true;
    }
    // 2. Shared tape with disjoint head patterns (bool, int, str, ctor, empty vs cons list)
    for da in &a.diffs {
        if let Some(db) = b.diffs.iter().find(|d| d.tape == da.tape)
            && pats_disjoint(&da.pat, &db.pat)
        {
            return true;
        }
    }
    // 3. Explicit negated `requires` on boolean/comparison guard (simple structural check)
    for wa in &a.where_clauses {
        for wb in &b.where_clauses {
            if let (WhereClause::Requires(ea, _), WhereClause::Requires(eb, _)) = (wa, wb)
                && exprs_complementary(ea, eb)
            {
                return true;
            }
        }
    }
    false
}

fn pats_disjoint(a: &Pat, b: &Pat) -> bool {
    match (a, b) {
        (Pat::Int(x, _), Pat::Int(y, _)) => x != y,
        (Pat::BigInt(x, _), Pat::BigInt(y, _)) => x != y,
        (Pat::Int(x, _), Pat::BigInt(y, _)) | (Pat::BigInt(y, _), Pat::Int(x, _)) => {
            crate::lang::u256::KayoU256::from_i128(*x) != Some(*y)
        }
        (Pat::Bool(x, _), Pat::Bool(y, _)) => x != y,
        (Pat::Str(x, _), Pat::Str(y, _)) => x != y,
        (Pat::Some(_, _), Pat::None(_))
        | (Pat::None(_), Pat::Some(_, _))
        | (Pat::Ok(_, _), Pat::Err(_, _))
        | (Pat::Err(_, _), Pat::Ok(_, _))
        | (Pat::ListEmpty(_), Pat::ListSingle(_, _) | Pat::ListCons { .. })
        | (Pat::ListSingle(_, _) | Pat::ListCons { .. }, Pat::ListEmpty(_)) => true,
        (
            Pat::Ctor {
                enum_name: e1,
                variant: v1,
                ..
            },
            Pat::Ctor {
                enum_name: e2,
                variant: v2,
                ..
            },
        )
        | (
            Pat::CtorStruct {
                enum_name: e1,
                variant: v1,
                ..
            },
            Pat::CtorStruct {
                enum_name: e2,
                variant: v2,
                ..
            },
        ) => e1 == e2 && v1 != v2,
        (
            Pat::ListCons {
                head: h1,
                tail: t1,
                ..
            },
            Pat::ListCons {
                head: h2,
                tail: t2,
                ..
            },
        ) => pats_disjoint(h1, h2) || pats_disjoint(t1, t2),
        _ => false,
    }
}

fn exprs_complementary(a: &Expr, b: &Expr) -> bool {
    matches!(
        (a, b),
        (
            Expr::Binary {
                op: BinOp::Ge,
                lhs: l1,
                rhs: r1,
                ..
            },
            Expr::Binary {
                op: BinOp::Lt,
                lhs: l2,
                rhs: r2,
                ..
            },
        ) | (
            Expr::Binary {
                op: BinOp::Lt,
                lhs: l1,
                rhs: r1,
                ..
            },
            Expr::Binary {
                op: BinOp::Ge,
                lhs: l2,
                rhs: r2,
                ..
            },
        ) | (
            Expr::Binary {
                op: BinOp::Gt,
                lhs: l1,
                rhs: r1,
                ..
            },
            Expr::Binary {
                op: BinOp::Le,
                lhs: l2,
                rhs: r2,
                ..
            },
        ) | (
            Expr::Binary {
                op: BinOp::Le,
                lhs: l1,
                rhs: r1,
                ..
            },
            Expr::Binary {
                op: BinOp::Gt,
                lhs: l2,
                rhs: r2,
                ..
            },
        ) | (
            Expr::Binary {
                op: BinOp::Eq,
                lhs: l1,
                rhs: r1,
                ..
            },
            Expr::Binary {
                op: BinOp::Ne,
                lhs: l2,
                rhs: r2,
                ..
            },
        ) | (
            Expr::Binary {
                op: BinOp::Ne,
                lhs: l1,
                rhs: r1,
                ..
            },
            Expr::Binary {
                op: BinOp::Eq,
                lhs: l2,
                rhs: r2,
                ..
            },
        ) if exprs_structurally_eq(l1, l2) && exprs_structurally_eq(r1, r2)
    )
}

fn exprs_structurally_eq(a: &Expr, b: &Expr) -> bool {
    match (a, b) {
        (Expr::Unit(_), Expr::Unit(_)) | (Expr::None(_), Expr::None(_)) => true,
        (Expr::Int(x, _), Expr::Int(y, _)) => x == y,
        (Expr::BigInt(x, _), Expr::BigInt(y, _)) => x == y,
        (Expr::Bool(x, _), Expr::Bool(y, _)) => x == y,
        (Expr::Str(x, _), Expr::Str(y, _)) | (Expr::Var(x, _), Expr::Var(y, _)) => x == y,
        (
            Expr::Field {
                base: b1,
                field: f1,
                ..
            },
            Expr::Field {
                base: b2,
                field: f2,
                ..
            },
        ) => f1 == f2 && exprs_structurally_eq(b1, b2),
        (
            Expr::Binary {
                op: o1,
                lhs: l1,
                rhs: r1,
                ..
            },
            Expr::Binary {
                op: o2,
                lhs: l2,
                rhs: r2,
                ..
            },
        ) => o1 == o2 && exprs_structurally_eq(l1, l2) && exprs_structurally_eq(r1, r2),
        (Expr::Unary { op: o1, expr: e1, .. }, Expr::Unary { op: o2, expr: e2, .. }) => {
            o1 == o2 && exprs_structurally_eq(e1, e2)
        }
        _ => false,
    }
}

/// Desugar `.0`/`.1`/`.2`/... tuple projections on right-nested N-ary tuples `(A, B, C)`
/// into exact binary `.1`/`.0` projection chains so every backend (`CoreEval`, `NativeLayer`,
/// `SymbolicLayer`, `LeanLayer`, Z3) handles arbitrary-arity tuple indexing identically.
fn desugar_tuple_field_indices_in_core(core: &mut CoreProgram) -> Result<(), LangError> {
    let tctx = crate::lang::backend::native::types::TypeCtx::from_core(core);
    let empty = BTreeMap::new();
    for c in &mut core.consts {
        desugar_tuple_idx_expr(&mut c.value, &tctx, &empty)?;
    }
    for f in &mut core.fns {
        let mut locals = BTreeMap::new();
        for p in &f.params {
            locals.insert(p.name.clone(), p.ty.clone());
        }
        if let Some(req) = &mut f.requires {
            desugar_tuple_idx_expr(req, &tctx, &locals)?;
        }
        if let Some(dec) = &mut f.decreases {
            desugar_tuple_idx_expr(dec, &tctx, &locals)?;
        }
        desugar_tuple_idx_expr(&mut f.body, &tctx, &locals)?;
    }
    for m in &mut core.machines {
        let tape_tys: BTreeMap<String, TypeExpr> = m
            .tapes
            .iter()
            .map(|t| (t.name.clone(), t.ty.clone()))
            .collect();
        for r in &mut m.rules {
            let mut locals = tape_tys.clone();
            if let Some((pname, pty)) = &r.input {
                locals.insert(pname.clone(), pty.clone());
            }
            for (pname, pty) in &r.extra_inputs {
                locals.insert(pname.clone(), pty.clone());
            }
            for d in &r.diffs {
                if let Some(tty) = tape_tys.get(&d.tape) {
                    tctx.bind_pat_types(&d.pat, tty, &mut locals);
                }
            }
            for wc in &mut r.where_clauses {
                match wc {
                    WhereClause::Requires(e, _) | WhereClause::Emit(e, _) => {
                        desugar_tuple_idx_expr(e, &tctx, &locals)?;
                    }
                    WhereClause::Let(p, e, _) => {
                        desugar_tuple_idx_expr(e, &tctx, &locals)?;
                        if let Some(ty) = tctx.infer_expr(e, &locals) {
                            tctx.bind_pat_types(p, &ty, &mut locals);
                        }
                    }
                }
            }
            for d in &mut r.diffs {
                if let Some(after) = &mut d.after {
                    desugar_tuple_idx_expr(after, &tctx, &locals)?;
                }
            }
            if let Some(ret) = &mut r.ret_expr {
                desugar_tuple_idx_expr(ret, &tctx, &locals)?;
            }
            if let Some(st) = &mut r.state_trans {
                desugar_tuple_idx_state_expr(&mut st.to, &tctx, &locals)?;
            }
        }
    }
    for l in &mut core.laws {
        let mut locals = BTreeMap::new();
        match &mut l.body {
            LawBody::ForallVal { params, body } => {
                for p in params {
                    locals.insert(p.name.clone(), p.ty.clone());
                }
                desugar_tuple_idx_expr(body, &tctx, &locals)?;
            }
            LawBody::Expr(body) | LawBody::Steps { body, .. } | LawBody::Runs { body, .. } => {
                desugar_tuple_idx_expr(body, &tctx, &locals)?;
            }
        }
    }
    for q in &mut core.queries {
        let mut locals = BTreeMap::new();
        for p in &q.params {
            locals.insert(p.name.clone(), p.ty.clone());
        }
        desugar_tuple_idx_expr(&mut q.body, &tctx, &locals)?;
    }
    for t in &mut core.tests {
        desugar_tuple_idx_expr(&mut t.body, &tctx, &empty)?;
    }
    Ok(())
}

fn desugar_tuple_idx_state_expr(
    st: &mut StateExpr,
    tctx: &crate::lang::backend::native::types::TypeCtx,
    locals: &BTreeMap<String, TypeExpr>,
) -> Result<(), LangError> {
    match st {
        StateExpr::Unit(_) => Ok(()),
        StateExpr::Tuple(_, es) => {
            for e in es {
                desugar_tuple_idx_expr(e, tctx, locals)?;
            }
            Ok(())
        }
        StateExpr::Struct(_, fs) => {
            for (_, e) in fs {
                desugar_tuple_idx_expr(e, tctx, locals)?;
            }
            Ok(())
        }
        StateExpr::If {
            cond,
            then_st,
            else_st,
        } => {
            desugar_tuple_idx_expr(cond, tctx, locals)?;
            desugar_tuple_idx_state_expr(then_st, tctx, locals)?;
            desugar_tuple_idx_state_expr(else_st, tctx, locals)
        }
        StateExpr::Match { scrutinee, arms } => {
            desugar_tuple_idx_expr(scrutinee, tctx, locals)?;
            let sty = tctx.infer_expr(scrutinee, locals);
            for (pat, arm_st) in arms {
                let mut l2 = locals.clone();
                if let Some(ref t) = sty {
                    tctx.bind_pat_types(pat, t, &mut l2);
                }
                desugar_tuple_idx_state_expr(arm_st, tctx, &l2)?;
            }
            Ok(())
        }
    }
}

#[expect(clippy::too_many_lines, reason = "desugars N-ary tuple field indices across all Expr variants")]
fn desugar_tuple_idx_expr(
    expr: &mut Expr,
    tctx: &crate::lang::backend::native::types::TypeCtx,
    locals: &BTreeMap<String, TypeExpr>,
) -> Result<(), LangError> {
    match expr {
        Expr::Field { base, field, span } => {
            desugar_tuple_idx_expr(base, tctx, locals)?;
            if let Ok(idx) = field.parse::<usize>()
                && let Some(base_ty) = tctx.infer_expr(base, locals)
                && matches!(base_ty, TypeExpr::Tuple(..))
            {
                let Some((_, path)) = base_ty.tuple_elem_path(idx) else {
                    return Err(LangError::refusal(
                        "tuple-index-out-of-bounds",
                        *span,
                        format!("tuple index `.{idx}` is out of bounds for tuple type"),
                    ));
                };
                if path.len() > 1 {
                    let sp = *span;
                    let mut cur = std::mem::replace(base.as_mut(), Expr::Unit(sp));
                    for step in path {
                        cur = Expr::Field {
                            base: Box::new(cur),
                            field: step.to_owned(),
                            span: sp,
                        };
                    }
                    *expr = cur;
                }
            }
            Ok(())
        }
        Expr::Tuple(a, b, _) | Expr::Binary { lhs: a, rhs: b, .. } | Expr::ListCons { head: a, tail: b, .. } => {
            desugar_tuple_idx_expr(a, tctx, locals)?;
            desugar_tuple_idx_expr(b, tctx, locals)
        }
        Expr::Unary { expr: x, .. }
        | Expr::Some(x, _)
        | Expr::Ok(x, _)
        | Expr::Err(x, _)
        | Expr::Try(x, _)
        | Expr::IsPat { expr: x, .. }
        | Expr::Discard(x, _) => desugar_tuple_idx_expr(x, tctx, locals),
        Expr::Let {
            pat,
            ty,
            value,
            body,
            ..
        } => {
            desugar_tuple_idx_expr(value, tctx, locals)?;
            let mut inner = locals.clone();
            if let Some(val_ty) = ty.as_deref().cloned().or_else(|| tctx.infer_expr(value, locals)) {
                tctx.bind_pat_types(pat, &val_ty, &mut inner);
            }
            desugar_tuple_idx_expr(body, tctx, &inner)
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => {
            desugar_tuple_idx_expr(cond, tctx, locals)?;
            desugar_tuple_idx_expr(then_br, tctx, locals)?;
            desugar_tuple_idx_expr(else_br, tctx, locals)
        }
        Expr::Assert { cond, rest, .. } => {
            desugar_tuple_idx_expr(cond, tctx, locals)?;
            if let Some(r) = rest {
                desugar_tuple_idx_expr(r, tctx, locals)?;
            }
            Ok(())
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            desugar_tuple_idx_expr(scrutinee, tctx, locals)?;
            let scr_ty = tctx.infer_expr(scrutinee, locals);
            for (pat, body) in arms {
                let mut inner = locals.clone();
                if let Some(st) = &scr_ty {
                    tctx.bind_pat_types(pat, st, &mut inner);
                }
                desugar_tuple_idx_expr(body, tctx, &inner)?;
            }
            Ok(())
        }
        Expr::List(es, _) | Expr::Call { args: es, .. } | Expr::QualCall { args: Some(es), .. } => {
            for e in es {
                desugar_tuple_idx_expr(e, tctx, locals)?;
            }
            Ok(())
        }
        Expr::MethodCall { base, args, .. } => {
            desugar_tuple_idx_expr(base, tctx, locals)?;
            for e in args {
                desugar_tuple_idx_expr(e, tctx, locals)?;
            }
            Ok(())
        }
        Expr::StructLit { base, fields, .. } => {
            if let Some(b) = base {
                desugar_tuple_idx_expr(b, tctx, locals)?;
            }
            for (_, e) in fields {
                desugar_tuple_idx_expr(e, tctx, locals)?;
            }
            Ok(())
        }
        Expr::CtorStruct { fields, .. } | Expr::MachineInit { fields, .. } => {
            for (_, e) in fields {
                desugar_tuple_idx_expr(e, tctx, locals)?;
            }
            Ok(())
        }
        Expr::ListFold {
            list,
            init,
            acc_var,
            elem_var,
            body,
            ..
        } => {
            desugar_tuple_idx_expr(list, tctx, locals)?;
            desugar_tuple_idx_expr(init, tctx, locals)?;
            let mut inner = locals.clone();
            if let Some(ity) = tctx.infer_expr(init, locals) {
                inner.insert(acc_var.clone(), ity);
            }
            if let Some(TypeExpr::List(ety)) = tctx.infer_expr(list, locals) {
                inner.insert(elem_var.clone(), *ety);
            }
            desugar_tuple_idx_expr(body, tctx, &inner)
        }
        Expr::MachineRun {
            fields,
            handle_arms,
            ..
        } => {
            for (_, e) in fields {
                desugar_tuple_idx_expr(e, tctx, locals)?;
            }
            for arm in handle_arms {
                desugar_tuple_idx_expr(&mut arm.arg, tctx, locals)?;
            }
            Ok(())
        }
        Expr::Forall { pred, .. } | Expr::Exists { pred, .. } => {
            desugar_tuple_idx_expr(pred, tctx, locals)
        }
        _ => Ok(()),
    }
}
