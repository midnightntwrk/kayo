#![forbid(unsafe_code)]
//! Surface AST desugaring pass executed at elaboration/lowering entry (never inside the parser).
//!
//! Lowers pure syntactic sugar while preserving source spans:
//! 1. Pipe expressions `lhs |> f(a, b)` -> `f(lhs, a, b)` (and `xs |> List::fold(init, |a, x| body)` -> `Expr::ListFold`).
//! 2. Unary negation of integer literals `-42` / `-170141183460469231731687303715884105728` in expressions and patterns.
//! 3. Flat N-ary tuple expressions & patterns `(a, b, c)` -> right-nested binary tuples.

use crate::lang::ast::{
    EnumDecl, Expr, FieldPat, FnDecl, GrammarDeclBlock, GrammarItem, GrammarItemDecl, HandleArm,
    HookDecl, LawBody, LawDecl, MachineDecl, MachineItem, MappingArm, MappingDecl, Pat, Program,
    QueryClause, QueryDecl, RuleDecl, StateExpr, StatePat, TestDecl, TopItem, UnOp, WhereClause,
};
use crate::lang::span::{LangError, Span};

/// Desugar a parsed surface [`Program`] prior to resolution, typechecking, and Core lowering.
///
/// # Errors
/// Returns [`LangError::Parse`] if a pipe RHS is not a valid callable target.
///
/// # Panics
/// Panics if a scoped worker thread panics while desugaring items.
pub fn desugar_program(program: &Program) -> Result<Program, LangError> {
    #[cfg(not(target_arch = "wasm32"))]
    let items = if program.items.len() >= 64 {
        let chunk_len = program.items.len().div_ceil(4);
        let parts: Vec<Result<Vec<TopItem>, LangError>> = std::thread::scope(|s| {
            #[expect(
                clippy::needless_collect,
                reason = "must spawn all worker threads before joining"
            )]
            let handles: Vec<_> = program
                .items
                .chunks(chunk_len)
                .map(|chunk| {
                    s.spawn(move || {
                        let mut out = Vec::with_capacity(chunk.len());
                        for item in chunk {
                            out.push(desugar_top_item(item)?);
                        }
                        Ok(out)
                    })
                })
                .collect();
            handles
                .into_iter()
                .map(|h| h.join().expect("desugar worker panicked"))
                .collect()
        });
        let mut items = Vec::with_capacity(program.items.len());
        for part in parts {
            items.extend(part?);
        }
        items
    } else {
        let mut items = Vec::with_capacity(program.items.len());
        for item in &program.items {
            items.push(desugar_top_item(item)?);
        }
        items
    };
    #[cfg(target_arch = "wasm32")]
    let items = {
        let mut items = Vec::with_capacity(program.items.len());
        for item in &program.items {
            items.push(desugar_top_item(item)?);
        }
        items
    };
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
    crate::lang::ast::assign_node_ids(&mut out);
    Ok(out)
}

fn desugar_top_item(item: &TopItem) -> Result<TopItem, LangError> {
    Ok(match item {
        TopItem::Import {
            module,
            names,
            span,
        } => TopItem::Import {
            module: module.clone(),
            names: names.clone(),
            span: *span,
        },
        TopItem::Struct(x) => TopItem::Struct(x.clone()),
        TopItem::Enum(x) => TopItem::Enum(EnumDecl { ..x.clone() }),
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
        TopItem::Effect(h) => TopItem::Effect(HookDecl {
            name: h.name.clone(),
            fns: h.fns.clone(),
            laws: h
                .laws
                .iter()
                .map(desugar_law)
                .collect::<Result<Vec<_>, _>>()?,
            span: h.span,
        }),
        TopItem::Law(l) => TopItem::Law(desugar_law(l)?),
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
    Ok(FnDecl {
        name: f.name.clone(),
        type_params: f.type_params.clone(),
        is_partial: f.is_partial,
        decreases: f.decreases.as_ref().map(desugar_expr).transpose()?,
        requires: f.requires.as_ref().map(desugar_expr).transpose()?,
        params: f.params.clone(),
        ret_ty: f.ret_ty.clone(),
        body: desugar_expr(&f.body)?,
        span: f.span,
    })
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
            kind,
            body,
        } => LawBody::Steps {
            s1: s1.clone(),
            s2: s2.clone(),
            machine: machine.clone(),
            kind: kind.clone(),
            body: desugar_expr(body)?,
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
            body: desugar_expr(body)?,
        },
    };
    Ok(LawDecl {
        name: l.name.clone(),
        body,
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
    let mut items = Vec::with_capacity(m.items.len());
    for it in &m.items {
        items.push(match it {
            MachineItem::Tapes(ts, sp) => MachineItem::Tapes(ts.clone(), *sp),
            MachineItem::States(ss, sp) => MachineItem::States(ss.clone(), *sp),
            MachineItem::Rule(r) => MachineItem::Rule(Box::new(desugar_rule(r)?)),
            MachineItem::RemoveRule(n, sp) => MachineItem::RemoveRule(n.clone(), *sp),
        });
    }
    Ok(MachineDecl {
        name: m.name.clone(),
        refines: m.refines.clone(),
        hooks: m.hooks.clone(),
        emits: m.emits.clone(),
        items,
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
        }
    }
    out.ret_expr = out.ret_expr.as_ref().map(desugar_expr).transpose()?;
    Ok(out)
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

pub(crate) fn pat_as_ident_or_tmp(pat: &Pat, prefix: &str) -> String {
    match pat {
        Pat::Var(name, _) => name.clone(),
        _ => prefix.to_owned(),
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

fn desugar_pipe(lhs: Expr, rhs: Expr, sp: Span) -> Result<Expr, LangError> {
    match rhs {
        Expr::Call {
            callee, mut args, ..
        } => {
            args.insert(0, lhs);
            Ok(Expr::Call {
                callee,
                args,
                span: sp,
            })
        }
        Expr::QualCall {
            ns,
            op,
            args: Some(mut args),
            ..
        } => {
            args.insert(0, lhs);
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
                let acc_var = pat_as_ident_or_tmp(&p0, "__fold_acc");
                let elem_var = pat_as_ident_or_tmp(&p1, "__fold_elem");
                let body = wrap_pat_let(p0, &acc_var, wrap_pat_let(p1, &elem_var, *body));
                return Ok(Expr::ListFold {
                    list: Box::new(list),
                    init: Box::new(init),
                    acc_var,
                    elem_var,
                    body: Box::new(body),
                    span: sp,
                });
            }
            Ok(Expr::QualCall {
                ns,
                op,
                args: Some(args),
                span: sp,
            })
        }
        Expr::Var(callee, _) => Ok(Expr::Call {
            callee,
            args: vec![lhs],
            span: sp,
        }),
        Expr::QualCall {
            ns, op, args: None, ..
        } => Ok(Expr::QualCall {
            ns,
            op,
            args: Some(vec![lhs]),
            span: sp,
        }),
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
            let r = desugar_expr(rhs)?;
            desugar_pipe(l, r, *span)?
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
            machine,
            fields,
            hook_binds,
            span,
        } => Expr::MachineInit {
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
            machine,
            fields,
            handle_arms,
            hook_binds,
            span,
        } => Expr::MachineRun {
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
            elem_var,
            body,
            span,
        } => Expr::ListFold {
            list: Box::new(desugar_expr(list)?),
            init: Box::new(desugar_expr(init)?),
            acc_var: acc_var.clone(),
            elem_var: elem_var.clone(),
            body: Box::new(desugar_expr(body)?),
            span: *span,
        },
        Expr::QualCall { ns, op, args, span } => Expr::QualCall {
            ns: ns.clone(),
            op: op.clone(),
            args: args
                .as_ref()
                .map(|es| es.iter().map(desugar_expr).collect::<Result<Vec<_>, _>>())
                .transpose()?,
            span: *span,
        },
        Expr::CtorStruct {
            enum_name,
            variant,
            fields,
            span,
        } => Expr::CtorStruct {
            enum_name: enum_name.clone(),
            variant: variant.clone(),
            fields: fields
                .iter()
                .map(|(k, e)| Ok((k.clone(), desugar_expr(e)?)))
                .collect::<Result<Vec<_>, LangError>>()?,
            span: *span,
        },
        Expr::StructLit {
            name,
            fields,
            base,
            span,
        } => Expr::StructLit {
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
        Expr::Call { callee, args, span } => Expr::Call {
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
