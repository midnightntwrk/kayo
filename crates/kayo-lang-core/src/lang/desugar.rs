#![forbid(unsafe_code)]
//! Surface AST desugaring pass executed at elaboration/lowering entry (never inside the parser).
//!
//! Lowers pure syntactic sugar while preserving source spans:
//! 1. Pipe expressions `lhs |> f(a, b)` -> `f(lhs, a, b)` (and `xs |> List::fold(init, |a, x| body)` -> `Expr::ListFold`).
//! 2. Unary negation of integer literals `-42` / `-170141183460469231731687303715884105728` in expressions and patterns.
//! 3. Flat N-ary tuple expressions & patterns `(a, b, c)` -> right-nested binary tuples.

use crate::lang::ast::{
    EnumDecl, Expr, FieldPat, FnDecl, GrammarDeclBlock, GrammarItem, GrammarItemDecl, HandleArm,
    HookDecl, LawBody, LawDecl, LawGroupDecl, MachineDecl, MachineItem, MappingArm, MappingDecl,
    Pat, Program, QueryClause, QueryDecl, RefinementDecl, RuleDecl, StateExpr, StatePat, StructDecl,
    TestDecl, TopItem, UnOp, WhereClause,
};
use crate::lang::ast::{ConstNatExpr, ElseItem, GenericParam, HookBind, TapeDecl, TokenGroupEntry, TypeExpr, VariantKind};
use crate::lang::span::{LangError, Span};
use std::collections::{BTreeMap, BTreeSet};

/// Desugar a parsed surface [`Program`] prior to resolution, typechecking, and Core lowering.
///
/// # Errors
/// Returns [`LangError::Parse`] if a pipe RHS is not a valid callable target.
pub fn desugar_program(program: &Program) -> Result<Program, LangError> {
    let parts = kayo_par::map_chunks(&program.items, 64, 4, |chunk| {
        chunk
            .iter()
            .map(desugar_top_item)
            .collect::<Result<Vec<TopItem>, LangError>>()
    });
    let mut items = Vec::with_capacity(program.items.len());
    for part in parts {
        items.extend(part?);
    }
    let mut tests = Vec::with_capacity(program.tests.len());
    for t in &program.tests {
        tests.push(desugar_test(t)?);
    }
    let mut out = Program {
        items,
        tests,
        modules: program.modules.clone(),
        decl_modules: program.decl_modules.clone(),
        pub_decls: program.pub_decls.clone(),
    };
    resolve_rule_delegations(&mut out)?;
    crate::lang::ast::assign_node_ids(&mut out);
    Ok(out)
}

type RuleSig = (Vec<(String, TypeExpr)>, TypeExpr);

/// Resolves point-free rule delegations (`rule op = target_fn;`) and pure expression rules with
/// omitted return types (`rule op(x: T) = expr;`) across the whole post-qualify program, before
/// typechecking and conformance.
#[expect(
    clippy::too_many_lines,
    reason = "single whole-program pass collecting interfaces/fns and lowering pure rule delegations"
)]
fn resolve_rule_delegations(program: &mut Program) -> Result<(), LangError> {
    let has_pending = program.items.iter().any(|item| match item {
        TopItem::Machine(m) => m.items.iter().any(|mi| match mi {
            MachineItem::Rule(r) => r.delegate.is_some() || r.infer_ret_ty,
            _ => false,
        }),
        _ => false,
    });
    if !has_pending {
        return Ok(());
    }

    let mut ifaces: BTreeMap<String, (Vec<String>, BTreeMap<String, RuleSig>)> = BTreeMap::new();
    let mut fns: BTreeMap<String, RuleSig> = BTreeMap::new();
    for item in &program.items {
        match item {
            TopItem::Abi(h) | TopItem::Effect(h) => {
                let gparams = GenericParam::names(&h.generic_params);
                let mut members = BTreeMap::new();
                for f in &h.fns {
                    let ps = f.params.iter().map(|p| (p.name.clone(), p.ty.clone())).collect();
                    members.insert(f.name.clone(), (ps, f.ret_ty.clone()));
                }
                for r in &h.rules {
                    let ps = r.params.iter().map(|p| (p.name.clone(), p.ty.clone())).collect();
                    let ret = r.ret_ty.clone().unwrap_or(TypeExpr::Unit);
                    members.insert(r.name.clone(), (ps, ret));
                }
                ifaces.insert(h.name.clone(), (gparams, members));
            }
            TopItem::Fn(f) => {
                let ps = f.params.iter().map(|p| (p.name.clone(), p.ty.clone())).collect();
                fns.insert(f.name.clone(), (ps, f.ret_ty.clone()));
            }
            TopItem::Mapping(m) => {
                fns.insert(
                    format!("{}_decode", m.name),
                    (
                        vec![("v".to_owned(), m.src_ty.clone())],
                        TypeExpr::Option(Box::new(m.dst_ty.clone())),
                    ),
                );
                fns.insert(
                    format!("{}_encode", m.name),
                    (vec![("v".to_owned(), m.dst_ty.clone())], m.src_ty.clone()),
                );
            }
            _ => {}
        }
    }

    let iface_sigs_for = |m_ifaces: &[TypeExpr], rule_name: &str| -> Vec<(String, RuleSig)> {
        let mut found = Vec::new();
        for iface_ty in m_ifaces {
            let TypeExpr::Named(iname, iargs) = iface_ty else {
                continue;
            };
            let Some((gparams, members)) = ifaces.get(iname) else {
                continue;
            };
            let Some((mparams, mret)) = members.get(rule_name) else {
                continue;
            };
            if gparams.len() != iargs.len() {
                continue;
            }
            let mut sub_params = Vec::with_capacity(mparams.len());
            let mut ok = true;
            for (pn, pt) in mparams {
                let mut t = pt.clone();
                if crate::lang::resolve::substitute(&mut t, gparams, iargs).is_err() {
                    ok = false;
                    break;
                }
                sub_params.push((pn.clone(), t));
            }
            if !ok {
                continue;
            }
            let mut sub_ret = mret.clone();
            if crate::lang::resolve::substitute(&mut sub_ret, gparams, iargs).is_err() {
                continue;
            }
            found.push((iname.clone(), (sub_params, sub_ret)));
        }
        found
    };

    for item in &mut program.items {
        let TopItem::Machine(m) = item else { continue };
        let m_name = m.name.clone();
        let m_ifaces = m.ifaces.clone();
        let m_span = m.span;
        for mi in &mut m.items {
            let MachineItem::Rule(r) = mi else { continue };
            if let Some((target, target_span)) = r.delegate.take() {
                let candidates = iface_sigs_for(&m_ifaces, &r.name);
                let (raw_params, ret_ty) = if let Some((first_iface, (first_ps, first_ret))) =
                    candidates.first()
                {
                    let first_ptys: Vec<&TypeExpr> = first_ps.iter().map(|(_, t)| t).collect();
                    for (other_iface, (other_ps, other_ret)) in candidates.iter().skip(1) {
                        let other_ptys: Vec<&TypeExpr> = other_ps.iter().map(|(_, t)| t).collect();
                        if first_ptys != other_ptys || first_ret != other_ret {
                            return Err(LangError::refusal(
                                "iface-member-collision",
                                m_span,
                                format!(
                                    "machine `{m_name}` implements conflicting signatures for `{}` from `{first_iface}` and `{other_iface}`: ({first_ptys:?}) -> {first_ret:?} vs ({other_ptys:?}) -> {other_ret:?}",
                                    r.name
                                ),
                            ));
                        }
                    }
                    (first_ps.clone(), first_ret.clone())
                } else if let Some((fparams, fret)) = fns.get(&target) {
                    (fparams.clone(), fret.clone())
                } else {
                    (Vec::new(), TypeExpr::Unit)
                };

                let mut seen = BTreeSet::new();
                let mut params: Vec<(String, TypeExpr)> = Vec::with_capacity(raw_params.len());
                for (idx, (orig, ty)) in raw_params.into_iter().enumerate() {
                    let pname = if !orig.is_empty()
                        && orig != "_"
                        && orig != target
                        && seen.insert(orig.clone())
                    {
                        orig
                    } else {
                        let mut fresh = format!("__p{idx}");
                        while fresh == target || !seen.insert(fresh.clone()) {
                            fresh.push('_');
                        }
                        fresh
                    };
                    params.push((pname, ty));
                }
                let args: Vec<Expr> = params
                    .iter()
                    .map(|(pname, _)| Expr::Var(pname.clone(), target_span))
                    .collect();
                let mut iter = params.into_iter();
                r.has_input_parens = true;
                r.input = iter.next();
                r.extra_inputs = iter.collect();
                r.ret_ty = Some(ret_ty);
                r.diffs.clear();
                r.where_clauses.clear();
                r.ret_expr = Some(Expr::Call {
                    callee: target,
                    explicit_type_args: Vec::new(),
                    args,
                    span: target_span,
                });
                r.infer_ret_ty = false;
            } else if r.infer_ret_ty {
                r.infer_ret_ty = false;
                if r.ret_ty.is_none() {
                    let candidates = iface_sigs_for(&m_ifaces, &r.name);
                    let ret_ty = if let Some((first_iface, (first_ps, first_ret))) =
                        candidates.first()
                    {
                        let first_ptys: Vec<&TypeExpr> = first_ps.iter().map(|(_, t)| t).collect();
                        for (other_iface, (other_ps, other_ret)) in candidates.iter().skip(1) {
                            let other_ptys: Vec<&TypeExpr> =
                                other_ps.iter().map(|(_, t)| t).collect();
                            if first_ptys != other_ptys || first_ret != other_ret {
                                return Err(LangError::refusal(
                                    "iface-member-collision",
                                    m_span,
                                    format!(
                                        "machine `{m_name}` implements conflicting signatures for `{}` from `{first_iface}` and `{other_iface}`: ({first_ptys:?}) -> {first_ret:?} vs ({other_ptys:?}) -> {other_ret:?}",
                                        r.name
                                    ),
                                ));
                            }
                        }
                        first_ret.clone()
                    } else {
                        TypeExpr::Unit
                    };
                    r.ret_ty = Some(ret_ty);
                }
            }
        }
    }
    Ok(())
}

#[expect(
    clippy::large_stack_frames,
    reason = "exhaustive top-level item desugaring"
)]
fn desugar_top_item(item: &TopItem) -> Result<TopItem, LangError> {
    Ok(match item {
        TopItem::Import {
            is_pub,
            package,
            module,
            names,
            span,
        } => TopItem::Import {
            is_pub: *is_pub,
            package: package.clone(),
            module: module.clone(),
            names: names.clone(),
            span: *span,
        },
        TopItem::Struct(x) => TopItem::Struct(desugar_struct(x)),
        TopItem::Enum(x) => TopItem::Enum(desugar_enum(x)),
        TopItem::TapesGroup { name, decls, span } => TopItem::TapesGroup {
            name: name.clone(),
            decls: decls.clone(),
            span: *span,
        },
        TopItem::TokensGroup {
            name,
            entries,
            span,
        } => TopItem::TokensGroup {
            name: name.clone(),
            entries: entries.clone(),
            span: *span,
        },
        TopItem::Const {
            name,
            ty,
            value,
            span,
        } => TopItem::Const {
            name: name.clone(),
            ty: ty.clone(),
            value: desugar_expr(value)?,
            span: *span,
        },
        TopItem::Fn(f) => TopItem::Fn(Box::new(desugar_fn(f)?)),
        TopItem::Effect(h) => TopItem::Effect(desugar_iface(h)?),
        TopItem::Abi(h) => TopItem::Abi(desugar_iface(h)?),
        TopItem::Law(l) => TopItem::Law(desugar_law(l)?),
        TopItem::LawGroup(g) => TopItem::LawGroup(LawGroupDecl {
            name: g.name.clone(),
            version: g.version.clone(),
            laws: g
                .laws
                .iter()
                .map(desugar_law)
                .collect::<Result<Vec<_>, _>>()?,
            span: g.span,
        }),
        TopItem::UseLawGroup(u) => TopItem::UseLawGroup(u.clone()),
        TopItem::Relation(r) => TopItem::Relation(r.clone()),
        TopItem::Refinement(r) => {
            let consts = const_nat_params(&r.generic_params);
            let mut out = RefinementDecl {
                map_expr: r.map_expr.as_ref().map(desugar_expr).transpose()?,
                ..(**r).clone()
            };
            normalize_generic_params(&mut out.generic_params, &consts);
            normalize_const_nat(&mut out.impl_ty, &consts);
            normalize_const_nat(&mut out.spec_ty, &consts);
            TopItem::Refinement(Box::new(out))
        }
        TopItem::Mapping(m) => TopItem::Mapping(desugar_mapping(m)),
        TopItem::Grammar(g) => TopItem::Grammar(desugar_grammar(g)?),
        TopItem::Machine(m) => TopItem::Machine(desugar_machine(m)?),
        TopItem::Query(q) => TopItem::Query(QueryDecl {
            name: q.name.clone(),
            params: q.params.clone(),
            ret_ty: q.ret_ty.clone(),
            body: desugar_expr(&q.body)?,
            span: q.span,
        }),
    })
}

fn desugar_struct(s: &StructDecl) -> StructDecl {
    let consts = const_nat_params(&s.generic_params);
    let mut out = s.clone();
    normalize_generic_params(&mut out.generic_params, &consts);
    for f in &mut out.fields {
        normalize_const_nat(&mut f.ty, &consts);
    }
    out
}

fn desugar_enum(e: &EnumDecl) -> EnumDecl {
    let consts = const_nat_params(&e.generic_params);
    let mut out = e.clone();
    normalize_generic_params(&mut out.generic_params, &consts);
    edit_variants(&mut out.variants, &|t| normalize_const_nat(t, &consts));
    out
}

fn desugar_iface(h: &HookDecl) -> Result<HookDecl, LangError> {
    let consts = const_nat_params(&h.generic_params);
    let mut generic_params = h.generic_params.clone();
    normalize_generic_params(&mut generic_params, &consts);
    let mut fns = h.fns.clone();
    for f in &mut fns {
        normalize_params(&mut f.params, &consts);
        normalize_const_nat(&mut f.ret_ty, &consts);
    }
    let mut rules = h.rules.clone();
    for r in &mut rules {
        normalize_params(&mut r.params, &consts);
        if let Some(t) = &mut r.ret_ty {
            normalize_const_nat(t, &consts);
        }
    }
    Ok(HookDecl {
        name: h.name.clone(),
        kind: h.kind,
        generic_params,
        fns,
        rules,
        laws: h
            .laws
            .iter()
            .map(desugar_law)
            .collect::<Result<Vec<_>, _>>()?,
        span: h.span,
    })
}

fn desugar_test(t: &TestDecl) -> Result<TestDecl, LangError> {
    let mut hook_binds = Vec::with_capacity(t.hook_binds.len());
    for hb in &t.hook_binds {
        let mut h = hb.clone();
        h.args = hb
            .args
            .iter()
            .map(desugar_expr)
            .collect::<Result<Vec<_>, _>>()?;
        h.result = desugar_expr(&hb.result)?;
        hook_binds.push(h);
    }
    Ok(TestDecl {
        name: t.name.clone(),
        hook_binds,
        body: desugar_expr(&t.body)?,
        span: t.span,
    })
}

fn desugar_fn(f: &FnDecl) -> Result<FnDecl, LangError> {
    let consts = const_nat_params(&f.generic_params);
    let mut out = FnDecl {
        name: f.name.clone(),
        generic_params: f.generic_params.clone(),
        is_transparent: f.is_transparent,
        is_partial: f.is_partial,
        decreases: f.decreases.as_ref().map(desugar_expr).transpose()?,
        requires: f.requires.as_ref().map(desugar_expr).transpose()?,
        params: f.params.clone(),
        ret_ty: f.ret_ty.clone(),
        body: desugar_expr(&f.body)?,
        span: f.span,
    };
    normalize_generic_params(&mut out.generic_params, &consts);
    normalize_params(&mut out.params, &consts);
    normalize_const_nat(&mut out.ret_ty, &consts);
    if !consts.is_empty() {
        let edit = |t: &mut TypeExpr| normalize_const_nat(t, &consts);
        for e in out.decreases.iter_mut().chain(&mut out.requires) {
            edit_expr(e, &Edits::types(&edit));
        }
        edit_expr(&mut out.body, &Edits::types(&edit));
    }
    Ok(out)
}

fn desugar_law(l: &LawDecl) -> Result<LawDecl, LangError> {
    let body = match &l.body {
        LawBody::Expr(e) => LawBody::Expr(desugar_expr(e)?),
        LawBody::ForallVal { params, body } => LawBody::ForallVal {
            params: params.clone(),
            body: desugar_expr(body)?,
        },
        LawBody::Steps {
            s1,
            s2,
            machine,
            explicit_type_args,
            kind,
            body,
        } => LawBody::Steps {
            s1: s1.clone(),
            s2: s2.clone(),
            machine: machine.clone(),
            explicit_type_args: explicit_type_args.clone(),
            kind: kind.clone(),
            body: desugar_expr(body)?,
        },
        LawBody::Runs {
            first,
            mid,
            last,
            machine,
            explicit_type_args,
            kind,
            body,
        } => LawBody::Runs {
            first: first.clone(),
            mid: mid.clone(),
            last: last.clone(),
            machine: machine.clone(),
            explicit_type_args: explicit_type_args.clone(),
            kind: kind.clone(),
            body: desugar_expr(body)?,
        },
    };
    Ok(LawDecl {
        name: l.name.clone(),
        is_premise: l.is_premise,
        body,
        using_groups: l.using_groups.clone(),
        span: l.span,
    })
}

fn desugar_mapping(m: &MappingDecl) -> MappingDecl {
    let mut arms = Vec::with_capacity(m.arms.len());
    for arm in &m.arms {
        arms.push(MappingArm {
            lhs: desugar_pat(&arm.lhs),
            rhs: desugar_pat(&arm.rhs),
            span: arm.span,
        });
    }
    MappingDecl {
        name: m.name.clone(),
        src_ty: m.src_ty.clone(),
        dst_ty: m.dst_ty.clone(),
        arms,
        span: m.span,
    }
}

fn desugar_grammar(g: &GrammarDeclBlock) -> Result<GrammarDeclBlock, LangError> {
    let mut items = Vec::with_capacity(g.items.len());
    for it in &g.items {
        items.push(desugar_grammar_item(it)?);
    }
    Ok(GrammarDeclBlock {
        name: g.name.clone(),
        source: g.source.clone(),
        ast_ty: g.ast_ty.clone(),
        items,
        span: g.span,
    })
}

fn desugar_grammar_item(it: &GrammarItemDecl) -> Result<GrammarItemDecl, LangError> {
    Ok(match it {
        GrammarItemDecl::InlineToken(t) => GrammarItemDecl::InlineToken(t.clone()),
        GrammarItemDecl::Precedence { levels, span } => GrammarItemDecl::Precedence {
            levels: levels.clone(),
            span: *span,
        },
        GrammarItemDecl::Format { directives, span } => GrammarItemDecl::Format {
            directives: directives.clone(),
            span: *span,
        },
        GrammarItemDecl::Rule {
            items,
            rhs,
            guard,
            span,
        } => {
            let mut new_items = items.clone();
            for gi in &mut new_items {
                match gi {
                    GrammarItem::ByteRead {
                        len_expr: Some(e), ..
                    } => {
                        **e = desugar_expr(e)?;
                    }
                    GrammarItem::TypedNonTerm { args, .. } => {
                        for a in args {
                            *a = desugar_expr(a)?;
                        }
                    }
                    _ => {}
                }
            }
            GrammarItemDecl::Rule {
                items: new_items,
                rhs: rhs.clone(),
                guard: guard
                    .as_ref()
                    .map(|g| desugar_expr(g).map(Box::new))
                    .transpose()?,
                span: *span,
            }
        }
        GrammarItemDecl::NonTermBlock {
            name,
            params,
            ast_ty,
            items,
            span,
        } => {
            let mut ds = Vec::with_capacity(items.len());
            for sub in items {
                ds.push(desugar_grammar_item(sub)?);
            }
            GrammarItemDecl::NonTermBlock {
                name: name.clone(),
                params: params.clone(),
                ast_ty: ast_ty.clone(),
                items: ds,
                span: *span,
            }
        }
    })
}

fn desugar_machine(m: &MachineDecl) -> Result<MachineDecl, LangError> {
    let consts = const_nat_params(&m.generic_params);
    let mut items = Vec::with_capacity(m.items.len());
    for it in &m.items {
        let mut item = match it {
            MachineItem::Tapes(ts, sp) => MachineItem::Tapes(ts.clone(), *sp),
            MachineItem::States(ss, sp) => MachineItem::States(ss.clone(), *sp),
            MachineItem::Rule(r) => MachineItem::Rule(Box::new(desugar_rule(r)?)),
        };
        if !consts.is_empty() {
            edit_machine_item(&mut item, &|t| normalize_const_nat(t, &consts));
        }
        items.push(item);
    }
    let mut generic_params = m.generic_params.clone();
    normalize_generic_params(&mut generic_params, &consts);
    let mut ifaces = m.ifaces.clone();
    let mut emits = m.emits.clone();
    for t in ifaces.iter_mut().chain(emits.iter_mut()) {
        normalize_const_nat(t, &consts);
    }
    Ok(MachineDecl {
        name: m.name.clone(),
        generic_params,
        ifaces,
        hooks: m.hooks.clone(),
        emits,
        items,
        stuck: m.stuck.clone(),
        span: m.span,
    })
}

fn desugar_rule(r: &RuleDecl) -> Result<RuleDecl, LangError> {
    let mut out = r.clone();
    if let Some(st) = &mut out.state_trans {
        st.from = desugar_state_pat(&st.from);
        st.to = desugar_state_expr(&st.to)?;
    }
    for d in &mut out.diffs {
        d.pat = desugar_pat(&d.pat);
        d.after = d.after.as_ref().map(desugar_expr).transpose()?;
    }
    for wc in &mut out.where_clauses {
        match wc {
            WhereClause::Requires(e, _) | WhereClause::Emit(e, _) => {
                *e = desugar_expr(e)?;
            }
            WhereClause::Let(p, e, _) => {
                *p = desugar_pat(p);
                *e = desugar_expr(e)?;
            }
            WhereClause::RequiresElse(e, arm, _) => {
                *e = desugar_expr(e)?;
                desugar_else_arm(arm)?;
            }
            WhereClause::LetElse(p, e, arm, _) => {
                *p = desugar_pat(p);
                *e = desugar_expr(e)?;
                desugar_else_arm(arm)?;
            }
        }
    }
    out.ret_expr = out.ret_expr.as_ref().map(desugar_expr).transpose()?;
    Ok(out)
}

fn desugar_else_arm(arm: &mut crate::lang::ast::ElseArm) -> Result<(), LangError> {
    for item in &mut arm.items {
        match item {
            ElseItem::Let(p, e, _) => {
                *p = desugar_pat(p);
                *e = desugar_expr(e)?;
            }
            ElseItem::Emit(e, _) | ElseItem::Update(_, e, _) => *e = desugar_expr(e)?,
            ElseItem::Goto(st, _) => *st = desugar_state_expr(st)?,
        }
    }
    Ok(())
}

fn desugar_state_pat(sp: &StatePat) -> StatePat {
    match sp {
        StatePat::Unit(n) => StatePat::Unit(n.clone()),
        StatePat::Tuple(n, ps) => StatePat::Tuple(n.clone(), ps.iter().map(desugar_pat).collect()),
        StatePat::Struct(n, fps) => StatePat::Struct(n.clone(), desugar_field_pats(fps)),
    }
}

fn desugar_state_expr(se: &StateExpr) -> Result<StateExpr, LangError> {
    Ok(match se {
        StateExpr::Unit(n) => StateExpr::Unit(n.clone()),
        StateExpr::Tuple(n, es) => StateExpr::Tuple(
            n.clone(),
            es.iter().map(desugar_expr).collect::<Result<Vec<_>, _>>()?,
        ),
        StateExpr::Struct(n, fs) => StateExpr::Struct(
            n.clone(),
            fs.iter()
                .map(|(k, e)| Ok((k.clone(), desugar_expr(e)?)))
                .collect::<Result<Vec<_>, LangError>>()?,
        ),
        StateExpr::If {
            cond,
            then_st,
            else_st,
        } => StateExpr::If {
            cond: Box::new(desugar_expr(cond)?),
            then_st: Box::new(desugar_state_expr(then_st)?),
            else_st: Box::new(desugar_state_expr(else_st)?),
        },
        StateExpr::Match { scrutinee, arms } => StateExpr::Match {
            scrutinee: Box::new(desugar_expr(scrutinee)?),
            arms: arms
                .iter()
                .map(|(p, se)| Ok((desugar_pat(p), desugar_state_expr(se)?)))
                .collect::<Result<Vec<_>, LangError>>()?,
        },
    })
}

fn desugar_field_pats(fps: &[FieldPat]) -> Vec<FieldPat> {
    fps.iter()
        .map(|fp| match fp {
            FieldPat::Rest => FieldPat::Rest,
            FieldPat::Shorthand(n) => FieldPat::Shorthand(n.clone()),
            FieldPat::Named(n, p) => FieldPat::Named(n.clone(), desugar_pat(p)),
        })
        .collect()
}

/// Desugar a surface [`Pat`] (folding negated integer literals and right-nesting flat tuples).
#[must_use]
pub fn desugar_pat(pat: &Pat) -> Pat {
    match pat {
        Pat::Wild(s) => Pat::Wild(*s),
        Pat::Int(n, s) => Pat::Int(*n, *s),
        Pat::BigInt(n, s) => Pat::BigInt(n.clone(), *s),
        Pat::Float(raw, s) => Pat::Float(raw.clone(), *s),
        Pat::Neg(inner, sp) => match desugar_pat(inner) {
            Pat::Int(n, _) if n >= 0 => Pat::Int(-n, *sp),
            Pat::BigInt(n, _) => {
                let signed = format!("-{n}");
                signed
                    .parse::<i128>()
                    .map_or_else(|_| Pat::BigInt(signed, *sp), |v| Pat::Int(v, *sp))
            }
            Pat::Float(raw, _) => Pat::Float(format!("-{raw}"), *sp),
            other => Pat::Neg(Box::new(other), *sp),
        },
        Pat::Bool(b, s) => Pat::Bool(*b, *s),
        Pat::Str(x, s) => Pat::Str(x.clone(), *s),
        Pat::Var(x, s) => Pat::Var(x.clone(), *s),
        Pat::At(x, p, s) => Pat::At(x.clone(), Box::new(desugar_pat(p)), *s),
        Pat::Or(a, b, s) => Pat::Or(Box::new(desugar_pat(a)), Box::new(desugar_pat(b)), *s),
        Pat::Some(p, s) => Pat::Some(Box::new(desugar_pat(p)), *s),
        Pat::None(s) => Pat::None(*s),
        Pat::Ok(p, s) => Pat::Ok(Box::new(desugar_pat(p)), *s),
        Pat::Err(p, s) => Pat::Err(Box::new(desugar_pat(p)), *s),
        Pat::Tuple(a, b, more, s) => {
            Pat::Tuple(Box::new(desugar_pat(a)), Box::new(desugar_pat(b)), *more, *s)
        }
        Pat::TupleList(elems, sp) => {
            let mut ds: Vec<Pat> = elems.iter().map(desugar_pat).collect();
            let Some(mut acc) = ds.pop() else {
                return Pat::Wild(*sp);
            };
            for (i, prev) in ds.into_iter().rev().enumerate() {
                acc = Pat::Tuple(Box::new(prev), Box::new(acc), i != 0, *sp);
            }
            acc
        }
        Pat::Ctor {
            enum_name,
            variant,
            args,
            span,
        } => Pat::Ctor {
            enum_name: enum_name.clone(),
            variant: variant.clone(),
            args: args.iter().map(desugar_pat).collect(),
            span: *span,
        },
        Pat::CtorStruct {
            enum_name,
            variant,
            fields,
            span,
        } => Pat::CtorStruct {
            enum_name: enum_name.clone(),
            variant: variant.clone(),
            fields: desugar_field_pats(fields),
            span: *span,
        },
        Pat::Struct { name, fields, span } => Pat::Struct {
            name: name.clone(),
            fields: desugar_field_pats(fields),
            span: *span,
        },
        Pat::Bits(bfs, s) => Pat::Bits(bfs.clone(), *s),
        Pat::ListEmpty(s) => Pat::ListEmpty(*s),
        Pat::ListSingle(p, s) => Pat::ListSingle(Box::new(desugar_pat(p)), *s),
        Pat::ListCons { head, tail, span } => Pat::ListCons {
            head: Box::new(desugar_pat(head)),
            tail: Box::new(desugar_pat(tail)),
            span: *span,
        },
    }
}

fn collect_pat_idents(pat: &Pat, out: &mut std::collections::BTreeSet<String>) {
    match pat {
        Pat::Wild(_)
        | Pat::Int(..)
        | Pat::BigInt(..)
        | Pat::Float(..)
        | Pat::Bool(..)
        | Pat::Str(..)
        | Pat::None(_)
        | Pat::ListEmpty(_) => {}
        Pat::Var(name, _) => {
            out.insert(name.clone());
        }
        Pat::At(name, inner, _) => {
            out.insert(name.clone());
            collect_pat_idents(inner, out);
        }
        Pat::Neg(inner, _)
        | Pat::Some(inner, _)
        | Pat::Ok(inner, _)
        | Pat::Err(inner, _)
        | Pat::ListSingle(inner, _) => collect_pat_idents(inner, out),
        Pat::Or(a, b, _)
        | Pat::Tuple(a, b, _, _)
        | Pat::ListCons {
            head: a, tail: b, ..
        } => {
            collect_pat_idents(a, out);
            collect_pat_idents(b, out);
        }
        Pat::TupleList(ps, _) | Pat::Ctor { args: ps, .. } => {
            for p in ps {
                collect_pat_idents(p, out);
            }
        }
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
            for fp in fields {
                match fp {
                    FieldPat::Named(_, p) => collect_pat_idents(p, out),
                    FieldPat::Shorthand(name) => {
                        out.insert(name.clone());
                    }
                    FieldPat::Rest => {}
                }
            }
        }
        Pat::Bits(bfs, _) => {
            for bf in bfs {
                if let super::ast::BitField::Var { name, .. } = bf {
                    out.insert(name.clone());
                }
            }
        }
    }
}

fn collect_state_pat_idents(sp: &StatePat, out: &mut std::collections::BTreeSet<String>) {
    match sp {
        StatePat::Unit(_) => {}
        StatePat::Tuple(_, ps) => {
            for p in ps {
                collect_pat_idents(p, out);
            }
        }
        StatePat::Struct(_, fs) => {
            for fp in fs {
                match fp {
                    FieldPat::Named(_, p) => collect_pat_idents(p, out),
                    FieldPat::Shorthand(name) => {
                        out.insert(name.clone());
                    }
                    FieldPat::Rest => {}
                }
            }
        }
    }
}

fn collect_expr_idents(expr: &Expr, out: &mut std::collections::BTreeSet<String>) {
    // Exhaustive match (no `_ =>`) so every identifier/binder field on `ast::Expr` is collected.
    match expr {
        Expr::Var(name, _) | Expr::Call { callee: name, .. } => {
            out.insert(name.clone());
        }
        Expr::Let { pat, .. } | Expr::IsPat { pat, .. } => collect_pat_idents(pat, out),
        Expr::Match { arms, .. } => {
            for (p, _) in arms {
                collect_pat_idents(p, out);
            }
        }
        Expr::Lambda { params, .. } => {
            for p in params {
                collect_pat_idents(p, out);
            }
        }
        Expr::ListFold {
            acc_var, elem_var, ..
        } => {
            out.insert(acc_var.clone());
            out.insert(elem_var.clone());
        }
        Expr::Forall { var, list_id, .. } | Expr::Exists { var, list_id, .. } => {
            out.insert(var.clone());
            out.insert(list_id.clone());
        }
        Expr::TemporalMatch {
            s1,
            mid,
            s2,
            clauses,
            ..
        } => {
            out.insert(s1.clone());
            out.insert(mid.clone());
            out.insert(s2.clone());
            for c in clauses {
                match c {
                    QueryClause::Let(p, _, _) => collect_pat_idents(p, out),
                    QueryClause::Requires(..) => {}
                    QueryClause::RequiresForall { var, list_id, .. } => {
                        out.insert(var.clone());
                        out.insert(list_id.clone());
                    }
                }
            }
        }
        Expr::MachineRun { handle_arms, .. } => {
            for arm in handle_arms {
                collect_state_pat_idents(&arm.state_pat, out);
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
        | Expr::Some(..)
        | Expr::Ok(..)
        | Expr::Err(..)
        | Expr::Try(..)
        | Expr::Discard(..)
        | Expr::Pipe { .. }
        | Expr::Tuple(..)
        | Expr::TupleList(..)
        | Expr::List(..)
        | Expr::ListCons { .. }
        | Expr::QualCall { .. }
        | Expr::CtorStruct { .. }
        | Expr::StructLit { .. }
        | Expr::MachineInit { .. }
        | Expr::Field { .. }
        | Expr::MethodCall { .. }
        | Expr::Unary { .. }
        | Expr::Binary { .. }
        | Expr::If { .. }
        | Expr::Assert { .. }
        | Expr::HandleEffect { .. } => {}
    }
    super::ast::for_each_expr_child(expr, &mut |child| collect_expr_idents(child, out));
}

fn fresh_fold_ident(base: &str, used: &mut std::collections::BTreeSet<String>) -> String {
    if used.insert(base.to_owned()) {
        return base.to_owned();
    }
    let mut n = 1usize;
    loop {
        let cand = format!("{base}_{n}");
        if used.insert(cand.clone()) {
            return cand;
        }
        n += 1;
    }
}

pub(crate) fn wrap_pat_let(pat: Pat, var_name: &str, body: Expr) -> Expr {
    if matches!(&pat, Pat::Var(name, _) if name == var_name) {
        return body;
    }
    let sp = body.span();
    Expr::Let {
        pat,
        ty: None,
        value: Box::new(Expr::Var(var_name.to_owned(), sp)),
        body: Box::new(body),
        span: sp,
    }
}

fn try_lower_list_fold(
    ns: String,
    op: String,
    explicit_type_args: Vec<TypeExpr>,
    args: Vec<Expr>,
    sp: Span,
) -> Expr {
    if ns == "List"
        && op == "fold"
        && args.len() == 3
        && matches!(&args[2], Expr::Lambda { params, .. } if params.len() == 2)
    {
        let mut it = args.into_iter();
        let list = it.next().expect("arg 0");
        let init = it.next().expect("arg 1");
        let Expr::Lambda { params, body, .. } = it.next().expect("arg 2") else {
            unreachable!("checked above");
        };
        let mut pit = params.into_iter();
        let p0 = pit.next().expect("p0");
        let p1 = pit.next().expect("p1");
        let (acc_var, acc_span, elem_var, elem_span, body) = match (&p0, &p1) {
            (Pat::Var(a, a_sp), Pat::Var(b, b_sp)) if a != b => {
                (a.clone(), *a_sp, b.clone(), *b_sp, *body)
            }
            _ => {
                let mut used = std::collections::BTreeSet::new();
                collect_pat_idents(&p0, &mut used);
                collect_pat_idents(&p1, &mut used);
                collect_expr_idents(&body, &mut used);
                let acc_var = fresh_fold_ident("__fold_acc", &mut used);
                let elem_var = fresh_fold_ident("__fold_elem", &mut used);
                let wrapped = wrap_pat_let(p0, &acc_var, wrap_pat_let(p1, &elem_var, *body));
                (acc_var, sp, elem_var, sp, wrapped)
            }
        };
        return Expr::ListFold {
            explicit_type_args,
            list: Box::new(list),
            init: Box::new(init),
            acc_var,
            acc_span,
            elem_var,
            elem_span,
            body: Box::new(body),
            span: sp,
        };
    }
    Expr::QualCall {
        explicit_type_args,
        ns,
        op,
        args: Some(args),
        span: sp,
    }
}

#[expect(
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "exhaustive pipe RHS desugaring including Option/Result constructors and List::fold"
)]
fn desugar_pipe(lhs: Expr, rhs: &Expr, sp: Span) -> Result<Expr, LangError> {
    match rhs {
        Expr::Call {
            callee,
            explicit_type_args,
            args,
            ..
        } => {
            let mut dargs = Vec::with_capacity(args.len() + 1);
            dargs.push(lhs);
            for a in args {
                dargs.push(desugar_expr(a)?);
            }
            Ok(Expr::Call {
                explicit_type_args: explicit_type_args.clone(),
                callee: callee.clone(),
                args: dargs,
                span: sp,
            })
        }
        Expr::QualCall {
            ns,
            op,
            explicit_type_args,
            args: Some(args),
            ..
        } => {
            let mut dargs = Vec::with_capacity(args.len() + 1);
            dargs.push(lhs);
            for a in args {
                dargs.push(desugar_expr(a)?);
            }
            if explicit_type_args.is_empty() && dargs.len() == 1 {
                if ns == "Option" && op == "Some" {
                    let arg = dargs.into_iter().next().expect("arg 0");
                    return Ok(Expr::Some(Box::new(arg), sp));
                }
                if ns == "Result" && op == "Ok" {
                    let arg = dargs.into_iter().next().expect("arg 0");
                    return Ok(Expr::Ok(Box::new(arg), sp));
                }
                if ns == "Result" && op == "Err" {
                    let arg = dargs.into_iter().next().expect("arg 0");
                    return Ok(Expr::Err(Box::new(arg), sp));
                }
            }
            Ok(try_lower_list_fold(ns.clone(), op.clone(), explicit_type_args.clone(), dargs, sp))
        }
        Expr::Some(a, _) => Ok(Expr::QualCall {
            explicit_type_args: Vec::new(),
            ns: "Option".to_owned(),
            op: "Some".to_owned(),
            args: Some(vec![lhs, desugar_expr(a)?]),
            span: sp,
        }),
        Expr::None(_) => Ok(Expr::QualCall {
            explicit_type_args: Vec::new(),
            ns: "Option".to_owned(),
            op: "None".to_owned(),
            args: Some(vec![lhs]),
            span: sp,
        }),
        Expr::Ok(a, _) => Ok(Expr::QualCall {
            explicit_type_args: Vec::new(),
            ns: "Result".to_owned(),
            op: "Ok".to_owned(),
            args: Some(vec![lhs, desugar_expr(a)?]),
            span: sp,
        }),
        Expr::Err(a, _) => Ok(Expr::QualCall {
            explicit_type_args: Vec::new(),
            ns: "Result".to_owned(),
            op: "Err".to_owned(),
            args: Some(vec![lhs, desugar_expr(a)?]),
            span: sp,
        }),
        Expr::ListFold {
            list,
            init,
            acc_var,
            elem_var,
            body,
            ..
        } => Ok(Expr::QualCall {
            explicit_type_args: Vec::new(),
            ns: "List".to_owned(),
            op: "fold".to_owned(),
            args: Some(vec![
                lhs,
                desugar_expr(list)?,
                desugar_expr(init)?,
                Expr::Lambda {
                    params: vec![
                        Pat::Var(acc_var.clone(), sp),
                        Pat::Var(elem_var.clone(), sp),
                    ],
                    body: Box::new(desugar_expr(body)?),
                    span: sp,
                },
            ]),
            span: sp,
        }),
        Expr::Var(callee, _) => Ok(Expr::Call {
            explicit_type_args: Vec::new(),
            callee: callee.clone(),
            args: vec![lhs],
            span: sp,
        }),
        Expr::QualCall {
            ns,
            op,
            explicit_type_args,
            args: None,
            ..
        } => {
            if explicit_type_args.is_empty() {
                match (ns.as_str(), op.as_str()) {
                    ("Option", "Some") => return Ok(Expr::Some(Box::new(lhs), sp)),
                    ("Result", "Ok") => return Ok(Expr::Ok(Box::new(lhs), sp)),
                    ("Result", "Err") => return Ok(Expr::Err(Box::new(lhs), sp)),
                    _ => {}
                }
            }
            Ok(Expr::QualCall {
                explicit_type_args: explicit_type_args.clone(),
                ns: ns.clone(),
                op: op.clone(),
                args: Some(vec![lhs]),
                span: sp,
            })
        }
        other => Err(LangError::parse(
            other.span(),
            "right-hand side of `|>` must be a function call or identifier",
        )),
    }
}

/// Desugar a surface [`Expr`] (`|>`, negative literals, flat N-ary tuples).
///
/// # Errors
/// Returns [`LangError::Parse`] if a pipe RHS is not a callable target.
#[expect(
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "exhaustive AST expression desugaring"
)]
pub fn desugar_expr(expr: &Expr) -> Result<Expr, LangError> {
    Ok(match expr {
        Expr::Unconstrained(t, s) => Expr::Unconstrained(t.clone(), *s),
        Expr::Unit(s) => Expr::Unit(*s),
        Expr::Int(n, s) => Expr::Int(*n, *s),
        Expr::BigInt(n, s) => Expr::BigInt(n.clone(), *s),
        Expr::Float(raw, s) => Expr::Float(raw.clone(), *s),
        Expr::Bool(b, s) => Expr::Bool(*b, *s),
        Expr::Str(x, s) => Expr::Str(x.clone(), *s),
        Expr::Var(x, s) => Expr::Var(x.clone(), *s),
        Expr::None(s) => Expr::None(*s),
        Expr::Some(e, s) => Expr::Some(Box::new(desugar_expr(e)?), *s),
        Expr::Ok(e, s) => Expr::Ok(Box::new(desugar_expr(e)?), *s),
        Expr::Err(e, s) => Expr::Err(Box::new(desugar_expr(e)?), *s),
        Expr::Try(e, s) => Expr::Try(Box::new(desugar_expr(e)?), *s),
        Expr::Discard(e, s) => Expr::Discard(Box::new(desugar_expr(e)?), *s),
        Expr::Pipe { lhs, rhs, span } => {
            let l = desugar_expr(lhs)?;
            desugar_pipe(l, rhs, *span)?
        }
        Expr::Tuple(a, b, more, s) => Expr::Tuple(
            Box::new(desugar_expr(a)?),
            Box::new(desugar_expr(b)?),
            *more,
            *s,
        ),
        Expr::TupleList(elems, sp) => {
            let mut ds = Vec::with_capacity(elems.len());
            for e in elems {
                ds.push(desugar_expr(e)?);
            }
            let Some(mut acc) = ds.pop() else {
                return Ok(Expr::Unit(*sp));
            };
            for (i, prev) in ds.into_iter().rev().enumerate() {
                let tsp = prev.span().merge(*sp);
                acc = Expr::Tuple(Box::new(prev), Box::new(acc), i != 0, tsp);
            }
            acc
        }
        Expr::Unary { op, expr, span } => {
            let inner = desugar_expr(expr)?;
            if *op == UnOp::Neg {
                if let Expr::Int(n, _) = inner
                    && n >= 0
                {
                    return Ok(Expr::Int(-n, *span));
                }
                if let Expr::BigInt(ref n, _) = inner
                    && *n == i128::MIN.unsigned_abs().to_string()
                {
                    return Ok(Expr::Int(i128::MIN, *span));
                }
            }
            Expr::Unary {
                op: *op,
                expr: Box::new(inner),
                span: *span,
            }
        }
        Expr::Binary { op, lhs, rhs, span } => Expr::Binary {
            op: *op,
            lhs: Box::new(desugar_expr(lhs)?),
            rhs: Box::new(desugar_expr(rhs)?),
            span: *span,
        },
        Expr::Forall {
            var,
            list_id,
            pred,
            span,
        } => Expr::Forall {
            var: var.clone(),
            list_id: list_id.clone(),
            pred: Box::new(desugar_expr(pred)?),
            span: *span,
        },
        Expr::Exists {
            var,
            list_id,
            pred,
            span,
        } => Expr::Exists {
            var: var.clone(),
            list_id: list_id.clone(),
            pred: Box::new(desugar_expr(pred)?),
            span: *span,
        },
        Expr::MachineInit {
            explicit_type_args,
            machine,
            fields,
            hook_binds,
            span,
        } => Expr::MachineInit {
            explicit_type_args: explicit_type_args.clone(),
            machine: machine.clone(),
            fields: fields
                .iter()
                .map(|(k, e)| Ok((k.clone(), desugar_expr(e)?)))
                .collect::<Result<Vec<_>, LangError>>()?,
            hook_binds: hook_binds
                .iter()
                .map(|hb| {
                    let mut h = hb.clone();
                    h.args = hb
                        .args
                        .iter()
                        .map(desugar_expr)
                        .collect::<Result<Vec<_>, _>>()?;
                    h.result = desugar_expr(&hb.result)?;
                    Ok(h)
                })
                .collect::<Result<Vec<_>, LangError>>()?,
            span: *span,
        },
        Expr::MachineRun {
            explicit_type_args,
            machine,
            fields,
            handle_arms,
            hook_binds,
            span,
        } => Expr::MachineRun {
            explicit_type_args: explicit_type_args.clone(),
            machine: machine.clone(),
            fields: fields
                .iter()
                .map(|(k, e)| Ok((k.clone(), desugar_expr(e)?)))
                .collect::<Result<Vec<_>, LangError>>()?,
            handle_arms: handle_arms
                .iter()
                .map(|arm| {
                    Ok(HandleArm {
                        state_pat: desugar_state_pat(&arm.state_pat),
                        rule_name: arm.rule_name.clone(),
                        arg: desugar_expr(&arm.arg)?,
                        span: arm.span,
                    })
                })
                .collect::<Result<Vec<_>, LangError>>()?,
            hook_binds: hook_binds
                .iter()
                .map(|hb| {
                    let mut h = hb.clone();
                    h.args = hb
                        .args
                        .iter()
                        .map(desugar_expr)
                        .collect::<Result<Vec<_>, _>>()?;
                    h.result = desugar_expr(&hb.result)?;
                    Ok(h)
                })
                .collect::<Result<Vec<_>, LangError>>()?,
            span: *span,
        },
        Expr::ListFold {
            list,
            init,
            acc_var,
            acc_span,
            elem_var,
            elem_span,
            body,
            explicit_type_args,
            span,
        } => Expr::ListFold {
            explicit_type_args: explicit_type_args.clone(),
            list: Box::new(desugar_expr(list)?),
            init: Box::new(desugar_expr(init)?),
            acc_var: acc_var.clone(),
            acc_span: *acc_span,
            elem_var: elem_var.clone(),
            elem_span: *elem_span,
            body: Box::new(desugar_expr(body)?),
            span: *span,
        },
        Expr::QualCall {
            ns,
            op,
            explicit_type_args,
            args,
            span,
        } => {
            let ds_args = args
                .as_ref()
                .map(|es| es.iter().map(desugar_expr).collect::<Result<Vec<_>, _>>())
                .transpose()?;
            if let Some(ds_args) = ds_args {
                try_lower_list_fold(ns.clone(), op.clone(), explicit_type_args.clone(), ds_args, *span)
            } else {
                Expr::QualCall {
                    explicit_type_args: explicit_type_args.clone(),
                    ns: ns.clone(),
                    op: op.clone(),
                    args: None,
                    span: *span,
                }
            }
        }
        Expr::CtorStruct {
            enum_name,
            variant,
            explicit_type_args,
            fields,
            span,
        } => Expr::CtorStruct {
            enum_name: enum_name.clone(),
            variant: variant.clone(),
            explicit_type_args: explicit_type_args.clone(),
            fields: fields
                .iter()
                .map(|(k, e)| Ok((k.clone(), desugar_expr(e)?)))
                .collect::<Result<Vec<_>, LangError>>()?,
            span: *span,
        },
        Expr::StructLit {
            explicit_type_args,
            name,
            fields,
            base,
            span,
        } => Expr::StructLit {
            explicit_type_args: explicit_type_args.clone(),
            name: name.clone(),
            fields: fields
                .iter()
                .map(|(k, e)| Ok((k.clone(), desugar_expr(e)?)))
                .collect::<Result<Vec<_>, LangError>>()?,
            base: base.as_ref().map(|b| desugar_expr(b).map(Box::new)).transpose()?,
            span: *span,
        },
        Expr::List(es, s) => Expr::List(
            es.iter().map(desugar_expr).collect::<Result<Vec<_>, _>>()?,
            *s,
        ),
        Expr::ListCons { head, tail, span } => Expr::ListCons {
            head: Box::new(desugar_expr(head)?),
            tail: Box::new(desugar_expr(tail)?),
            span: *span,
        },
        Expr::Call {
            callee,
            explicit_type_args,
            args,
            span,
        } => Expr::Call {
            explicit_type_args: explicit_type_args.clone(),
            callee: callee.clone(),
            args: args
                .iter()
                .map(desugar_expr)
                .collect::<Result<Vec<_>, _>>()?,
            span: *span,
        },
        Expr::MethodCall {
            base,
            method,
            args,
            span,
        } => Expr::MethodCall {
            base: Box::new(desugar_expr(base)?),
            method: method.clone(),
            args: args
                .iter()
                .map(desugar_expr)
                .collect::<Result<Vec<_>, _>>()?,
            span: *span,
        },
        Expr::Field { base, field, span } => Expr::Field {
            base: Box::new(desugar_expr(base)?),
            field: field.clone(),
            span: *span,
        },
        Expr::Assert { cond, rest, span } => Expr::Assert {
            cond: Box::new(desugar_expr(cond)?),
            rest: rest
                .as_ref()
                .map(|r| desugar_expr(r).map(Box::new))
                .transpose()?,
            span: *span,
        },
        Expr::Let {
            pat,
            ty,
            value,
            body,
            span,
        } => Expr::Let {
            pat: desugar_pat(pat),
            ty: ty.clone(),
            value: Box::new(desugar_expr(value)?),
            body: Box::new(desugar_expr(body)?),
            span: *span,
        },
        Expr::If {
            cond,
            then_br,
            else_br,
            span,
        } => Expr::If {
            cond: Box::new(desugar_expr(cond)?),
            then_br: Box::new(desugar_expr(then_br)?),
            else_br: Box::new(desugar_expr(else_br)?),
            span: *span,
        },
        Expr::Match {
            scrutinee,
            arms,
            span,
        } => Expr::Match {
            scrutinee: Box::new(desugar_expr(scrutinee)?),
            arms: arms
                .iter()
                .map(|(p, e)| Ok((desugar_pat(p), desugar_expr(e)?)))
                .collect::<Result<Vec<_>, LangError>>()?,
            span: *span,
        },
        Expr::TemporalMatch {
            trace,
            s1,
            mid,
            s2,
            clauses,
            then_br,
            else_br,
            span,
        } => Expr::TemporalMatch {
            trace: Box::new(desugar_expr(trace)?),
            s1: s1.clone(),
            mid: mid.clone(),
            s2: s2.clone(),
            clauses: clauses
                .iter()
                .map(|c| {
                    Ok(match c {
                        QueryClause::Requires(e, s) => QueryClause::Requires(desugar_expr(e)?, *s),
                        QueryClause::RequiresForall {
                            var,
                            list_id,
                            pred,
                            span,
                        } => QueryClause::RequiresForall {
                            var: var.clone(),
                            list_id: list_id.clone(),
                            pred: desugar_expr(pred)?,
                            span: *span,
                        },
                        QueryClause::Let(p, e, s) => {
                            QueryClause::Let(desugar_pat(p), desugar_expr(e)?, *s)
                        }
                    })
                })
                .collect::<Result<Vec<_>, LangError>>()?,
            then_br: Box::new(desugar_expr(then_br)?),
            else_br: Box::new(desugar_expr(else_br)?),
            span: *span,
        },
        Expr::IsPat { expr, pat, span } => Expr::IsPat {
            expr: Box::new(desugar_expr(expr)?),
            pat: desugar_pat(pat),
            span: *span,
        },
        Expr::Lambda { params, body, span } => Expr::Lambda {
            params: params.iter().map(desugar_pat).collect(),
            body: Box::new(desugar_expr(body)?),
            span: *span,
        },
        Expr::HandleEffect {
            expr,
            handlers,
            span,
        } => Expr::HandleEffect {
            expr: Box::new(desugar_expr(expr)?),
            handlers: handlers
                .iter()
                .map(|(eff, h)| Ok((eff.clone(), desugar_expr(h)?)))
                .collect::<Result<Vec<_>, LangError>>()?,
            span: *span,
        },
    })
}

/// Names of the `const N: Nat` parameters among `params`.
fn const_nat_params(params: &[GenericParam]) -> BTreeSet<String> {
    params
        .iter()
        .filter_map(|p| match p {
            GenericParam::ConstNat { name, .. } => Some(name.clone()),
            GenericParam::Type { .. } | GenericParam::RefBound { .. } => None,
        })
        .collect()
}

/// Rewrites every bare `N` naming a `const N: Nat` parameter in `consts` into the canonical
/// [`TypeExpr::ConstNat`] form, so `ChipAbi<N>`, `ChipAbi<N + 0>` and `ChipAbi<0 + N>` coincide.
pub(crate) fn normalize_const_nat(ty: &mut TypeExpr, consts: &BTreeSet<String>) {
    if consts.is_empty() {
        return;
    }
    match ty {
        TypeExpr::Named(name, args) => {
            if args.is_empty() && consts.contains(name.as_str()) {
                *ty = TypeExpr::ConstNat(ConstNatExpr::var(name.clone()));
            } else {
                for a in args {
                    normalize_const_nat(a, consts);
                }
            }
        }
        TypeExpr::Option(x)
        | TypeExpr::List(x)
        | TypeExpr::Set(x)
        | TypeExpr::Pool(x)
        | TypeExpr::Trace(x)
        | TypeExpr::MachineStates(x, _) => normalize_const_nat(x, consts),
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
            normalize_const_nat(a, consts);
            normalize_const_nat(b, consts);
        }
        TypeExpr::ConstNat(_)
        | TypeExpr::Unit
        | TypeExpr::Bool
        | TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::I64
        | TypeExpr::U256
        | TypeExpr::F32
        | TypeExpr::F64
        | TypeExpr::Int
        | TypeExpr::Str
        | TypeExpr::Bytes => {}
    }
}

fn normalize_params(params: &mut [crate::lang::ast::Param], consts: &BTreeSet<String>) {
    for p in params {
        normalize_const_nat(&mut p.ty, consts);
    }
}

fn normalize_generic_params(params: &mut [GenericParam], consts: &BTreeSet<String>) {
    for p in params {
        match p {
            GenericParam::Type {
                abi_bound: Some(t), ..
            } => normalize_const_nat(t, consts),
            GenericParam::RefBound {
                impl_ty, spec_ty, ..
            } => {
                normalize_const_nat(impl_ty, consts);
                normalize_const_nat(spec_ty, consts);
            }
            GenericParam::Type {
                abi_bound: None, ..
            }
            | GenericParam::ConstNat { .. } => {}
        }
    }
}

/// Rewrites one written type in place.
pub(crate) type TypeEdit<'a> = dyn Fn(&mut TypeExpr) + 'a;

pub(crate) fn edit_variants(vs: &mut [crate::lang::ast::VariantDecl], edit: &TypeEdit<'_>) {
    for v in vs {
        match &mut v.kind {
            VariantKind::Unit => {}
            VariantKind::Tuple(ts) => {
                for t in ts {
                    edit(t);
                }
            }
            VariantKind::Struct(fs) => {
                for f in fs {
                    edit(&mut f.ty);
                }
            }
        }
    }
}

fn edit_machine_item(item: &mut MachineItem, edit: &TypeEdit<'_>) {
    match item {
        MachineItem::Tapes(ts, _) => {
            for t in ts {
                if let TapeDecl::Field { ty, .. } = t {
                    edit(ty);
                }
            }
        }
        MachineItem::States(vs, _) => edit_variants(vs, edit),
        MachineItem::Rule(r) => edit_rule(r, &Edits::types(edit)),
    }
}

/// Applies `edit` to every type of data written in `program`.
///
/// The head of an `abi` reference and of a refinement subject is not a type of data; only its
/// arguments are.
pub(crate) fn edit_program_types(program: &mut Program, edit: &TypeEdit<'_>) {
    for item in &mut program.items {
        edit_item_types(item, edit);
    }
    let edits = Edits::types(edit);
    for t in &mut program.tests {
        edit_hook_binds(&mut t.hook_binds, &edits);
        edit_expr(&mut t.body, &edits);
    }
}

fn edit_applied(t: &mut TypeExpr, edit: &TypeEdit<'_>) {
    if let TypeExpr::Named(_, args) = t {
        args.iter_mut().for_each(edit);
    }
}

fn edit_generics(params: &mut [GenericParam], edit: &TypeEdit<'_>) {
    for p in params {
        match p {
            GenericParam::Type { abi_bound, .. } => {
                if let Some(t) = abi_bound {
                    edit_applied(t, edit);
                }
            }
            GenericParam::RefBound { impl_ty, spec_ty, .. } => {
                edit_applied(impl_ty, edit);
                edit_applied(spec_ty, edit);
            }
            GenericParam::ConstNat { .. } => {}
        }
    }
}

fn edit_law(l: &mut LawDecl, edit: &TypeEdit<'_>) {
    let body = match &mut l.body {
        LawBody::Expr(body) => body,
        LawBody::ForallVal { params, body } => {
            for p in params {
                edit(&mut p.ty);
            }
            body
        }
        LawBody::Steps { explicit_type_args, body, .. }
        | LawBody::Runs { explicit_type_args, body, .. } => {
            explicit_type_args.iter_mut().for_each(edit);
            body
        }
    };
    edit_expr(body, &Edits::types(edit));
}

fn edit_grammar_items(items: &mut [GrammarItemDecl], edit: &TypeEdit<'_>) {
    let edits = Edits::types(edit);
    for item in items {
        match item {
            GrammarItemDecl::InlineToken(t) => t.ty.iter_mut().for_each(edit),
            GrammarItemDecl::NonTermBlock { params, items, .. } => {
                for p in params {
                    edit(&mut p.ty);
                }
                edit_grammar_items(items, edit);
            }
            GrammarItemDecl::Rule { items, guard, .. } => {
                for i in items {
                    match i {
                        GrammarItem::ByteRead { len_expr, .. } => {
                            edit_exprs(len_expr.as_deref_mut(), &edits);
                        }
                        GrammarItem::TypedNonTerm { args, .. } => edit_exprs(args, &edits),
                        GrammarItem::Lit(_)
                        | GrammarItem::TokCap { .. }
                        | GrammarItem::TokVariant { .. }
                        | GrammarItem::NonTerm(_) => {}
                    }
                }
                edit_exprs(guard.as_deref_mut(), &edits);
            }
            GrammarItemDecl::Precedence { .. } | GrammarItemDecl::Format { .. } => {}
        }
    }
}

fn edit_item_types(item: &mut TopItem, edit: &TypeEdit<'_>) {
    let edits = Edits::types(edit);
    match item {
        TopItem::Import { .. } | TopItem::UseLawGroup(_) => {}
        TopItem::Const { ty, value, .. } => {
            edit(ty);
            edit_expr(value, &edits);
        }
        TopItem::Struct(s) => {
            edit_generics(&mut s.generic_params, edit);
            s.fields.iter_mut().for_each(|f| edit(&mut f.ty));
        }
        TopItem::Enum(e) => {
            edit_generics(&mut e.generic_params, edit);
            edit_variants(&mut e.variants, edit);
        }
        TopItem::Fn(f) => {
            edit_generics(&mut f.generic_params, edit);
            f.params.iter_mut().for_each(|p| edit(&mut p.ty));
            edit(&mut f.ret_ty);
            edit_exprs(
                f.requires.iter_mut().chain(&mut f.decreases).chain([&mut f.body]),
                &edits,
            );
        }
        TopItem::TapesGroup { decls, .. } => {
            for d in decls {
                if let TapeDecl::Field { ty, .. } = d {
                    edit(ty);
                }
            }
        }
        TopItem::TokensGroup { entries, .. } => {
            for e in entries {
                if let TokenGroupEntry::Token(t) = e {
                    t.ty.iter_mut().for_each(edit);
                }
            }
        }
        TopItem::Effect(h) | TopItem::Abi(h) => {
            edit_generics(&mut h.generic_params, edit);
            for f in &mut h.fns {
                f.params.iter_mut().for_each(|p| edit(&mut p.ty));
                edit(&mut f.ret_ty);
            }
            for r in &mut h.rules {
                r.params.iter_mut().for_each(|p| edit(&mut p.ty));
                r.ret_ty.iter_mut().for_each(edit);
            }
            h.laws.iter_mut().for_each(|l| edit_law(l, edit));
        }
        TopItem::Law(l) => edit_law(l, edit),
        TopItem::LawGroup(g) => g.laws.iter_mut().for_each(|l| edit_law(l, edit)),
        TopItem::Relation(r) => r.params.iter_mut().for_each(|p| edit(&mut p.ty)),
        TopItem::Refinement(r) => {
            edit_generics(&mut r.generic_params, edit);
            edit_applied(&mut r.impl_ty, edit);
            edit_applied(&mut r.spec_ty, edit);
            edit_exprs(&mut r.map_expr, &edits);
        }
        TopItem::Mapping(m) => {
            edit(&mut m.src_ty);
            edit(&mut m.dst_ty);
        }
        TopItem::Grammar(g) => edit_grammar_items(&mut g.items, edit),
        TopItem::Machine(m) => {
            edit_generics(&mut m.generic_params, edit);
            m.ifaces.iter_mut().for_each(|t| edit_applied(t, edit));
            m.emits.iter_mut().for_each(edit);
            m.items.iter_mut().for_each(|i| edit_machine_item(i, edit));
        }
        TopItem::Query(q) => {
            q.params.iter_mut().for_each(|p| edit(&mut p.ty));
            edit(&mut q.ret_ty);
            edit_expr(&mut q.body, &edits);
        }
    }
}

/// Generic declaration that an explicit `::<...>` argument list instantiates.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Applied<'n> {
    /// `struct`, `enum`, `machine` or builtin type.
    Type(&'n str),
    /// `fn`, `query` or `law`.
    Callable(&'n str),
}

/// Rewrites one explicit generic argument list in place.
pub(crate) type ArgsEdit<'a> = dyn Fn(Applied<'_>, &mut [TypeExpr]) + 'a;

/// Rewrites the written types and the variables of an expression in place.
pub(crate) struct Edits<'a> {
    pub(crate) ty: &'a TypeEdit<'a>,
    /// Applied to every explicit generic argument list; `None` applies `ty` to each argument.
    pub(crate) args: Option<&'a ArgsEdit<'a>>,
    pub(crate) variable: &'a dyn Fn(&mut Expr),
}

impl<'a> Edits<'a> {
    fn types(ty: &'a TypeEdit<'a>) -> Self {
        Self {
            ty,
            args: None,
            variable: &|_| {},
        }
    }
}

pub(crate) fn edit_rule(r: &mut RuleDecl, edit: &Edits<'_>) {
    for (_, t) in r.input.iter_mut().chain(r.extra_inputs.iter_mut()) {
        (edit.ty)(t);
    }
    if let Some(t) = &mut r.ret_ty {
        (edit.ty)(t);
    }
    edit_rule_exprs(r, edit);
}

pub(crate) fn edit_rule_exprs(r: &mut RuleDecl, edit: &Edits<'_>) {
    if let Some(st) = &mut r.state_trans {
        edit_state_expr(&mut st.to, edit);
    }
    for e in r.diffs.iter_mut().filter_map(|d| d.after.as_mut()) {
        edit_expr(e, edit);
    }
    for wc in &mut r.where_clauses {
        match wc {
            WhereClause::Requires(e, _) | WhereClause::Emit(e, _) | WhereClause::Let(_, e, _) => {
                edit_expr(e, edit);
            }
            WhereClause::RequiresElse(e, arm, _) | WhereClause::LetElse(_, e, arm, _) => {
                edit_expr(e, edit);
                for item in &mut arm.items {
                    match item {
                        ElseItem::Let(_, e, _)
                        | ElseItem::Emit(e, _)
                        | ElseItem::Update(_, e, _) => edit_expr(e, edit),
                        ElseItem::Goto(st, _) => edit_state_expr(st, edit),
                    }
                }
            }
        }
    }
    if let Some(e) = &mut r.ret_expr {
        edit_expr(e, edit);
    }
}

fn edit_state_expr(st: &mut StateExpr, edit: &Edits<'_>) {
    match st {
        StateExpr::Unit(_) => {}
        StateExpr::Tuple(_, es) => edit_exprs(es, edit),
        StateExpr::Struct(_, fs) => edit_exprs(fs.iter_mut().map(|(_, e)| e), edit),
        StateExpr::If {
            cond,
            then_st,
            else_st,
        } => {
            edit_expr(cond, edit);
            edit_state_expr(then_st, edit);
            edit_state_expr(else_st, edit);
        }
        StateExpr::Match { scrutinee, arms } => {
            edit_expr(scrutinee, edit);
            for (_, st) in arms {
                edit_state_expr(st, edit);
            }
        }
    }
}

fn edit_exprs<'a>(es: impl IntoIterator<Item = &'a mut Expr>, edit: &Edits<'_>) {
    for e in es {
        edit_expr(e, edit);
    }
}

fn edit_args(applied: Applied<'_>, ts: &mut [TypeExpr], edit: &Edits<'_>) {
    if let Some(args) = edit.args {
        return args(applied, ts);
    }
    for t in ts {
        (edit.ty)(t);
    }
}

pub(crate) fn edit_hook_binds(binds: &mut [HookBind], edit: &Edits<'_>) {
    for hb in binds {
        edit_exprs(&mut hb.args, edit);
        edit_expr(&mut hb.result, edit);
    }
}

/// Applies `edit` to every variable of `expr` and to every type written inside it:
/// `let` annotations, `unconstrained<T>()`, and explicit generic arguments.
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive traversal over every surface ast::Expr variant without a wildcard arm"
)]
pub(crate) fn edit_expr(expr: &mut Expr, edit: &Edits<'_>) {
    match expr {
        Expr::Unit(_)
        | Expr::Int(..)
        | Expr::BigInt(..)
        | Expr::Float(..)
        | Expr::Bool(..)
        | Expr::Str(..)
        | Expr::None(_) => {}
        Expr::Var(..) => (edit.variable)(expr),
        Expr::Unconstrained(t, _) => (edit.ty)(t),
        Expr::Some(e, _)
        | Expr::Ok(e, _)
        | Expr::Err(e, _)
        | Expr::Try(e, _)
        | Expr::Discard(e, _)
        | Expr::Unary { expr: e, .. }
        | Expr::Field { base: e, .. }
        | Expr::IsPat { expr: e, .. }
        | Expr::Lambda { body: e, .. }
        | Expr::Forall { pred: e, .. }
        | Expr::Exists { pred: e, .. } => edit_expr(e, edit),
        Expr::Tuple(a, b, _, _)
        | Expr::Pipe { lhs: a, rhs: b, .. }
        | Expr::Binary { lhs: a, rhs: b, .. }
        | Expr::ListCons {
            head: a, tail: b, ..
        } => {
            edit_expr(a, edit);
            edit_expr(b, edit);
        }
        Expr::TupleList(es, _) | Expr::List(es, _) => edit_exprs(es, edit),
        Expr::Call {
            callee,
            explicit_type_args,
            args,
            ..
        } => {
            edit_args(Applied::Callable(callee), explicit_type_args, edit);
            edit_exprs(args, edit);
        }
        Expr::QualCall {
            ns,
            explicit_type_args,
            args,
            ..
        } => {
            edit_args(Applied::Type(ns), explicit_type_args, edit);
            edit_exprs(args.iter_mut().flatten(), edit);
        }
        Expr::MethodCall { base, args, .. } => {
            edit_expr(base, edit);
            edit_exprs(args, edit);
        }
        Expr::CtorStruct {
            enum_name,
            explicit_type_args,
            fields,
            ..
        } => {
            edit_args(Applied::Type(enum_name), explicit_type_args, edit);
            edit_exprs(fields.iter_mut().map(|(_, e)| e), edit);
        }
        Expr::StructLit {
            name,
            explicit_type_args,
            base,
            fields,
            ..
        } => {
            edit_args(Applied::Type(name), explicit_type_args, edit);
            if let Some(b) = base {
                edit_expr(b, edit);
            }
            edit_exprs(fields.iter_mut().map(|(_, e)| e), edit);
        }
        Expr::MachineInit {
            machine,
            explicit_type_args,
            fields,
            hook_binds,
            ..
        } => {
            edit_args(Applied::Type(machine), explicit_type_args, edit);
            edit_exprs(fields.iter_mut().map(|(_, e)| e), edit);
            edit_hook_binds(hook_binds, edit);
        }
        Expr::MachineRun {
            machine,
            explicit_type_args,
            fields,
            handle_arms,
            hook_binds,
            ..
        } => {
            edit_args(Applied::Type(machine), explicit_type_args, edit);
            edit_exprs(fields.iter_mut().map(|(_, e)| e), edit);
            edit_exprs(handle_arms.iter_mut().map(|a| &mut a.arg), edit);
            edit_hook_binds(hook_binds, edit);
        }
        Expr::ListFold {
            explicit_type_args,
            list,
            init,
            body,
            ..
        } => {
            edit_args(Applied::Type("List"), explicit_type_args, edit);
            edit_expr(list, edit);
            edit_expr(init, edit);
            edit_expr(body, edit);
        }
        Expr::Assert { cond, rest, .. } => {
            edit_expr(cond, edit);
            if let Some(r) = rest {
                edit_expr(r, edit);
            }
        }
        Expr::Let {
            ty, value, body, ..
        } => {
            if let Some(t) = ty {
                (edit.ty)(t);
            }
            edit_expr(value, edit);
            edit_expr(body, edit);
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => {
            edit_expr(cond, edit);
            edit_expr(then_br, edit);
            edit_expr(else_br, edit);
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            edit_expr(scrutinee, edit);
            edit_exprs(arms.iter_mut().map(|(_, e)| e), edit);
        }
        Expr::TemporalMatch {
            trace,
            clauses,
            then_br,
            else_br,
            ..
        } => {
            edit_expr(trace, edit);
            for c in clauses {
                match c {
                    QueryClause::Requires(e, _)
                    | QueryClause::RequiresForall { pred: e, .. }
                    | QueryClause::Let(_, e, _) => edit_expr(e, edit),
                }
            }
            edit_expr(then_br, edit);
            edit_expr(else_br, edit);
        }
        Expr::HandleEffect { expr, handlers, .. } => {
            edit_expr(expr, edit);
            edit_exprs(handlers.iter_mut().map(|(_, h)| h), edit);
        }
    }
}
