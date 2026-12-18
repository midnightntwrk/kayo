#![forbid(unsafe_code)]
//! `compose` declaration validation, sub-machine & `Pool<M>` synthesis, and Stage-0 sealing.

use super::lower::{elaborate_compose_run, elaborate_compose_step};
use super::typestate::{check_compose_body, initial_submachine_states};
use super::{ComposeContext, SealedCompose, TapeKind, pat_is_irrefutable, rule_is_guarded};
use crate::lang::ast::{
    BinOp, ComposeDecl, ComposeItem, EnumDecl, Expr, FieldDecl, FieldPat, FnDecl, Linearity, Param,
    Pat, RuleDecl, StateExpr, StatePat, StructDecl, TypeExpr, UnOp, VariantDecl, VariantKind,
    WhereClause,
};
use crate::lang::check::expand_tape_decls;
use crate::lang::core_ir::{CoreMachine, CoreTape};
use crate::lang::span::{LangError, Span};
use std::collections::{BTreeMap, BTreeSet};

/// Validate and elaborate a [`ComposeDecl`] into a sealed [`CoreMachine`] + [`SealedCompose`].
///
/// # Errors
///
/// Returns [`LangError::Refusal`] on refinement, encapsulation, typestate, or linearity errors.
#[expect(clippy::too_many_lines, reason = "compose sealing, typestate fixed-point, and Stage-0 elaboration")]
pub fn seal_compose(
    c: &ComposeDecl,
    ctx: &mut ComposeContext<'_>,
) -> Result<(CoreMachine, SealedCompose), LangError> {
    let (mut hooks, mut emits, mut raw_tapes, mut steps, mut run_body) =
        if let Some((base_name, _proj)) = &c.refines {
            let Some(base) = ctx.composes.get(base_name) else {
                return Err(LangError::refusal(
                    "unknown-refines-base",
                    c.span,
                    format!("compose `{}` refines unknown base `{base_name}`", c.name),
                ));
            };
            (
                base.hooks.clone(),
                base.emits.clone(),
                base.raw_tapes.clone(),
                base.steps.clone(),
                base.run_body.clone(),
            )
        } else {
            (Vec::new(), None, Vec::new(), Vec::new(), None)
        };

    for h in &c.hooks {
        if !hooks.contains(h) {
            hooks.push(h.clone());
        }
    }
    if c.emits.is_some() {
        emits.clone_from(&c.emits);
    }

    let mut seen_tapes: BTreeSet<String> = raw_tapes.iter().map(|t| t.name.clone()).collect();
    for item in &c.items {
        match item {
            ComposeItem::Tapes(decls, _) => {
                for t in expand_tape_decls(decls, ctx.tape_groups)? {
                    if !seen_tapes.insert(t.name.clone()) {
                        return Err(LangError::refusal(
                            "duplicate-tape",
                            c.span,
                            format!("duplicate tape `{}` in compose `{}`", t.name, c.name),
                        ));
                    }
                    raw_tapes.push(t);
                }
            }
            ComposeItem::Step(s) => {
                if s.is_override {
                    if let Some(pos) = steps.iter().position(|x| x.name == s.name) {
                        steps[pos] = s.as_ref().clone();
                    } else {
                        return Err(LangError::refusal(
                            "invalid-override",
                            s.span,
                            format!("`override step {}` has no base step to override", s.name),
                        ));
                    }
                } else {
                    if steps.iter().any(|x| x.name == s.name) {
                        return Err(LangError::refusal(
                            "shadowed-rule",
                            s.span,
                            format!("duplicate step `{}` in compose `{}`", s.name, c.name),
                        ));
                    }
                    steps.push(s.as_ref().clone());
                }
            }
            ComposeItem::RemoveStep(sname, sp) => {
                if let Some(pos) = steps.iter().position(|x| x.name == *sname) {
                    steps.remove(pos);
                } else {
                    return Err(LangError::refusal(
                        "invalid-remove",
                        *sp,
                        format!("`remove step {sname}` has no base step to remove"),
                    ));
                }
            }
            ComposeItem::Run(stmts, _) => {
                run_body = Some(stmts.clone());
            }
        }
    }

    // Classify every tape and ensure sub-machine instance types & helper functions are synthesized.
    let mut tape_kinds: BTreeMap<String, TapeKind> = BTreeMap::new();
    let mut core_tapes: Vec<CoreTape> = Vec::with_capacity(raw_tapes.len());
    for t in &raw_tapes {
        let (kind, lowered_ty) = classify_and_synthesize_tape(&t.ty, ctx)?;
        tape_kinds.insert(t.name.clone(), kind);
        core_tapes.push(CoreTape {
            name: t.name.clone(),
            readonly: t.readonly,
            ty: lowered_ty,
        });
    }

    let names: Vec<_> = core_tapes.iter().map(|t| t.name.clone()).collect();
    super::lower::declare_frame(&c.name, &names, &tape_kinds, ctx);

    let mut sealed = SealedCompose {
        event_dispatch: BTreeMap::new(),
        name: c.name.clone(),
        hooks: hooks.clone(),
        emits: emits.clone(),
        raw_tapes: raw_tapes.clone(),
        steps: steps.clone(),
        run_body: run_body.clone(),
    };

    // Static checks (encapsulation + finite-state typestate + linearity + emit) on all `step`s and `run`.
    let has_emits = emits.is_some();
    if !steps.is_empty() {
        let mut entry_states = initial_submachine_states(&tape_kinds, ctx);
        loop {
            let mut next_entry = entry_states.clone();
            for s in &steps {
                let post = check_compose_body(
                    &s.body,
                    &s.params,
                    &raw_tapes,
                    &tape_kinds,
                    &entry_states,
                    has_emits,
                    ctx,
                )?;
                for (k, vs) in post {
                    next_entry.entry(k).or_default().extend(vs);
                }
            }
            if next_entry == entry_states {
                break;
            }
            entry_states = next_entry;
        }
    }
    if let Some(rb) = &run_body {
        let init_states = initial_submachine_states(&tape_kinds, ctx);
        let _ = check_compose_body(
            rb,
            &[],
            &raw_tapes,
            &tape_kinds,
            &init_states,
            has_emits,
            ctx,
        )?;
    }

    // Elaborate into a Stage 0 CoreMachine!
    let mut states: Vec<VariantDecl> = Vec::new();
    let mut rules: Vec<RuleDecl> = Vec::new();

    if let Some(ty) = &emits {
        tape_kinds.insert(ctx.fresh("pending"), TapeKind::Event(ty.clone()));
    }
    if let Some(rb) = &run_body {
        elaborate_compose_run(&c.name, rb, &core_tapes, &tape_kinds, &mut states, &mut rules, ctx)?;
    } else {
        for s in &steps {
            let rule = elaborate_compose_step(&c.name, s, &core_tapes, &tape_kinds, ctx)?;
            rules.push(rule);
        }
    }

    if let Some(ty) = &emits {
        super::lower::split_event_rules(&mut rules, &core_tapes, &mut sealed, ty, ctx);
    }

    let machine = CoreMachine {
        name: c.name.clone(),
        hooks,
        refines: c.refines.clone(),
        emits,
        tapes: core_tapes,
        states,
        rules,
    };

    Ok((machine, sealed))
}

pub(super) fn classify_and_synthesize_tape(
    ty: &TypeExpr,
    ctx: &mut ComposeContext<'_>,
) -> Result<(TapeKind, TypeExpr), LangError> {
    match ty {
        TypeExpr::Named(mname, args) if args.is_empty() && ctx.machines.contains_key(mname) => {
            ensure_machine_synthesized(mname, ctx);
            Ok((
                TapeKind::SubMachine(mname.clone()),
                TypeExpr::Named(format!("{mname}__Inst"), Vec::new()),
            ))
        }
        TypeExpr::Map(k, v) => {
            if let TypeExpr::Named(mname, args) = v.as_ref()
                && args.is_empty()
                && ctx.machines.contains_key(mname)
            {
                ensure_machine_synthesized(mname, ctx);
                return Ok((
                    TapeKind::MapSubMachine((**k).clone(), mname.clone()),
                    TypeExpr::Map(
                        k.clone(),
                        Box::new(TypeExpr::Named(format!("{mname}__Inst"), Vec::new())),
                    ),
                ));
            }
            Ok((TapeKind::Plain(ty.clone()), ty.clone()))
        }
        TypeExpr::Pool(inner) => {
            if let TypeExpr::Named(mname, args) = inner.as_ref()
                && args.is_empty()
                && ctx.machines.contains_key(mname)
            {
                ensure_machine_synthesized(mname, ctx);
                ensure_pool_synthesized(mname, ctx);
                return Ok((
                    TapeKind::PoolSubMachine(mname.clone()),
                    TypeExpr::Named(format!("Pool__{mname}"), Vec::new()),
                ));
            }
            Err(LangError::refusal(
                "unknown-pool-machine",
                Span::default(),
                format!("`Pool<...>` requires a declared `machine` or `compose` type, got `{inner:?}`"),
            ))
        }
        _ => Ok((TapeKind::Plain(ty.clone()), ty.clone())),
    }
}

#[expect(clippy::too_many_lines, clippy::large_stack_frames, reason = "sub-machine Stage-0 struct/enum/helper synthesis")]
pub(super) fn ensure_machine_synthesized(mname: &str, ctx: &mut ComposeContext<'_>) {
    if !ctx.synthesized_machines.insert(mname.to_owned()) {
        return;
    }
    let Some(m) = ctx.machines.get(mname).cloned() else {
        return;
    };
    let sp = Span::default();
    let inst_name = format!("{mname}__Inst");
    let state_enum_name = format!("{mname}__State");
    let inst_ty = TypeExpr::Named(inst_name.clone(), Vec::new());

    // 1. State enum (if stateful)
    let mut fields = Vec::new();
    if !m.states.is_empty() {
        ctx.enums.push(EnumDecl {
            name: state_enum_name.clone(),
            type_params: Vec::new(),
            variants: m.states.clone(),
            span: sp,
        });
        fields.push(FieldDecl {
            name: "__state".to_owned(),
            ty: TypeExpr::Named(state_enum_name.clone(), Vec::new()),
            span: sp,
        });
    }
    for t in &m.tapes {
        fields.push(FieldDecl {
            name: t.name.clone(),
            ty: t.ty.clone(),
            span: sp,
        });
    }
    ctx.structs.push(StructDecl {
        name: inst_name.clone(),
        linearity: Linearity::Copyable,
        type_params: Vec::new(),
        fields,
        span: sp,
    });

    // 2. `M__is_terminal(inst: M__Inst) -> Bool`
    let term_variants: Vec<&VariantDecl> = m.states.iter().filter(|v| v.is_terminal).collect();
    let is_term_body = if term_variants.is_empty() {
        Expr::Bool(false, sp)
    } else {
        let mut arms: Vec<(Pat, Expr)> = term_variants
            .iter()
            .map(|v| (variant_wild_pat(&state_enum_name, v, sp), Expr::Bool(true, sp)))
            .collect();
        arms.push((Pat::Wild(sp), Expr::Bool(false, sp)));
        Expr::Match {
            scrutinee: Box::new(Expr::Field {
                base: Box::new(Expr::Var("inst".to_owned(), sp)),
                field: "__state".to_owned(),
                span: sp,
            }),
            arms,
            span: sp,
        }
    };
    ctx.fns.push(FnDecl {
        name: format!("{mname}__is_terminal"),
        type_params: Vec::new(),
        is_partial: false,
        decreases: None,
        requires: None,
        params: vec![Param {
            name: "inst".to_owned(),
            ty: inst_ty.clone(),
            span: sp,
        }],
        ret_ty: TypeExpr::Bool,
        body: is_term_body,
        span: sp,
    });

    // 3. Per-rule callable helper `M__call_<rule>(inst: M__Inst, params...) -> (M__Inst, RetTy | Option<RetTy>)`
    for rule in &m.rules {
        let mut joined;
        let rule = if ctx
            .composes
            .get(mname)
            .is_some_and(|c| c.event_dispatch.contains_key(&rule.name))
        {
            joined = rule.clone();
            joined.where_clauses.pop();
            if let Some(WhereClause::Let(Pat::Tuple(_, event, _), _, span)) =
                joined.where_clauses.last_mut()
            {
                **event = Pat::Wild(*span);
            }
            &joined
        } else {
            rule
        };
        let guarded = rule_is_guarded(rule);
        let base_ret_ty = rule.ret_ty.clone().unwrap_or(TypeExpr::Unit);
        let full_ret_ty = if guarded {
            TypeExpr::Option(Box::new(base_ret_ty.clone()))
        } else {
            base_ret_ty.clone()
        };
        let fn_ret = TypeExpr::pair(Box::new(inst_ty.clone()), Box::new(full_ret_ty));
        let mut params = vec![Param {
            name: "__inst".to_owned(),
            ty: inst_ty.clone(),
            span: sp,
        }];
        if let Some((pname, pty)) = &rule.input {
            params.push(Param {
                name: pname.clone(),
                ty: pty.clone(),
                span: sp,
            });
        }
        for (pname, pty) in &rule.extra_inputs {
            params.push(Param {
                name: pname.clone(),
                ty: pty.clone(),
                span: sp,
            });
        }
        let body = build_rule_fn_body(&m, rule, &inst_name, &state_enum_name, guarded, sp);
        ctx.fns.push(FnDecl {
            name: format!("{mname}__call_{}", rule.name),
            type_params: Vec::new(),
            is_partial: false,
            decreases: None,
            requires: None,
            params,
            ret_ty: fn_ret,
            body,
            span: sp,
        });
    }

    // 4. Autonomous 1-step helper `M__step_once(__inst: M__Inst) -> Option<M__Inst>`
    let auto_rules: Vec<&RuleDecl> = m
        .rules
        .iter()
        .filter(|r| !r.has_input_parens && r.input.is_none())
        .collect();
    let mut step_body = Expr::None(sp);
    for r in auto_rules.into_iter().rev() {
        let try_r = build_auto_rule_try_expr(&m, r, &inst_name, &state_enum_name, sp);
        let next_var = format!("__next_{}", r.name);
        step_body = Expr::Match {
            scrutinee: Box::new(try_r),
            arms: vec![
                (
                    Pat::Some(Box::new(Pat::Var(next_var.clone(), sp)), sp),
                    Expr::Some(Box::new(Expr::Var(next_var, sp)), sp),
                ),
                (Pat::None(sp), step_body),
            ],
            span: sp,
        };
    }
    ctx.fns.push(FnDecl {
        name: format!("{mname}__step_once"),
        type_params: Vec::new(),
        is_partial: false,
        decreases: None,
        requires: None,
        params: vec![Param {
            name: "__inst".to_owned(),
            ty: inst_ty.clone(),
            span: sp,
        }],
        ret_ty: TypeExpr::Option(Box::new(inst_ty.clone())),
        body: step_body,
        span: sp,
    });

    // 5. Autonomous run-to-quiescence helper `M__call_run(__inst: M__Inst) -> (M__Inst, Unit)`
    let run_fn_name = format!("{mname}__call_run");
    let run_next_v = "__run_nxt".to_owned();
    let run_body = Expr::Match {
        scrutinee: Box::new(Expr::Call {
            callee: format!("{mname}__step_once"),
            args: vec![Expr::Var("__inst".to_owned(), sp)],
            span: sp,
        }),
        arms: vec![
            (
                Pat::Some(Box::new(Pat::Var(run_next_v.clone(), sp)), sp),
                Expr::Call {
                    callee: run_fn_name.clone(),
                    args: vec![Expr::Var(run_next_v, sp)],
                    span: sp,
                },
            ),
            (
                Pat::None(sp),
                Expr::Tuple(
                    Box::new(Expr::Var("__inst".to_owned(), sp)),
                    Box::new(Expr::Unit(sp)),
                    sp,
                ),
            ),
        ],
        span: sp,
    };
    ctx.fns.push(FnDecl {
        name: run_fn_name,
        type_params: Vec::new(),
        is_partial: true,
        decreases: None,
        requires: None,
        params: vec![Param {
            name: "__inst".to_owned(),
            ty: inst_ty.clone(),
            span: sp,
        }],
        ret_ty: TypeExpr::pair(Box::new(inst_ty), Box::new(TypeExpr::Unit)),
        body: run_body,
        span: sp,
    });
}

#[expect(clippy::too_many_lines, reason = "Pool<M> struct and spawn/prune helper synthesis")]
pub(super) fn ensure_pool_synthesized(mname: &str, ctx: &mut ComposeContext<'_>) {
    if !ctx.synthesized_pools.insert(mname.to_owned()) {
        return;
    }
    let sp = Span::default();
    let pool_name = format!("Pool__{mname}");
    let inst_ty = TypeExpr::Named(format!("{mname}__Inst"), Vec::new());
    let pool_ty = TypeExpr::Named(pool_name.clone(), Vec::new());
    ctx.structs.push(StructDecl {
        name: pool_name.clone(),
        linearity: Linearity::Copyable,
        type_params: Vec::new(),
        fields: vec![
            FieldDecl {
                name: "next_id".to_owned(),
                ty: TypeExpr::U64,
                span: sp,
            },
            FieldDecl {
                name: "items".to_owned(),
                ty: TypeExpr::Map(Box::new(TypeExpr::U64), Box::new(inst_ty.clone())),
                span: sp,
            },
        ],
        span: sp,
    });

    // `Pool__M__spawn(pool: Pool__M, elem: M__Inst) -> Pool__M`
    let spawn_body = Expr::StructLit {
        name: pool_name.clone(),
        base: None,
        fields: vec![
            (
                "next_id".to_owned(),
                Expr::Binary {
                    op: BinOp::Add,
                    lhs: Box::new(Expr::Field {
                        base: Box::new(Expr::Var("pool".to_owned(), sp)),
                        field: "next_id".to_owned(),
                        span: sp,
                    }),
                    rhs: Box::new(Expr::Int(1, sp)),
                    span: sp,
                },
            ),
            (
                "items".to_owned(),
                Expr::QualCall {
                    ns: "Map".to_owned(),
                    op: "insert".to_owned(),
                    args: Some(vec![
                        Expr::Field {
                            base: Box::new(Expr::Var("pool".to_owned(), sp)),
                            field: "items".to_owned(),
                            span: sp,
                        },
                        Expr::Field {
                            base: Box::new(Expr::Var("pool".to_owned(), sp)),
                            field: "next_id".to_owned(),
                            span: sp,
                        },
                        Expr::Var("elem".to_owned(), sp),
                    ]),
                    span: sp,
                },
            ),
        ],
        span: sp,
    };
    ctx.fns.push(FnDecl {
        name: format!("{pool_name}__spawn"),
        type_params: Vec::new(),
        is_partial: false,
        decreases: None,
        requires: None,
        params: vec![
            Param {
                name: "pool".to_owned(),
                ty: pool_ty.clone(),
                span: sp,
            },
            Param {
                name: "elem".to_owned(),
                ty: inst_ty,
                span: sp,
            },
        ],
        ret_ty: pool_ty.clone(),
        body: spawn_body,
        span: sp,
    });

    // `Pool__M__prune(pool: Pool__M) -> Pool__M` (retains all non-terminal items)
    let prune_items = Expr::ListFold {
        list: Box::new(Expr::QualCall {
            ns: "Map".to_owned(),
            op: "entries".to_owned(),
            args: Some(vec![Expr::Field {
                base: Box::new(Expr::Var("pool".to_owned(), sp)),
                field: "items".to_owned(),
                span: sp,
            }]),
            span: sp,
        }),
        init: Box::new(Expr::QualCall {
            ns: "Map".to_owned(),
            op: "empty".to_owned(),
            args: Some(Vec::new()),
            span: sp,
        }),
        acc_var: "__p_acc".to_owned(),
        elem_var: "__p_kv".to_owned(),
        body: Box::new(Expr::Let {
            pat: Pat::Tuple(
                Box::new(Pat::Var("__p_k".to_owned(), sp)),
                Box::new(Pat::Var("__p_v".to_owned(), sp)),
                sp,
            ),
            ty: None,
            value: Box::new(Expr::Var("__p_kv".to_owned(), sp)),
            body: Box::new(Expr::If {
                cond: Box::new(Expr::Unary {
                    op: UnOp::Not,
                    expr: Box::new(Expr::Call {
                        callee: format!("{mname}__is_terminal"),
                        args: vec![Expr::Var("__p_v".to_owned(), sp)],
                        span: sp,
                    }),
                    span: sp,
                }),
                then_br: Box::new(Expr::QualCall {
                    ns: "Map".to_owned(),
                    op: "insert".to_owned(),
                    args: Some(vec![
                        Expr::Var("__p_acc".to_owned(), sp),
                        Expr::Var("__p_k".to_owned(), sp),
                        Expr::Var("__p_v".to_owned(), sp),
                    ]),
                    span: sp,
                }),
                else_br: Box::new(Expr::Var("__p_acc".to_owned(), sp)),
                span: sp,
            }),
            span: sp,
        }),
        span: sp,
    };
    ctx.fns.push(FnDecl {
        name: format!("{pool_name}__prune"),
        type_params: Vec::new(),
        is_partial: false,
        decreases: None,
        requires: None,
        params: vec![Param {
            name: "pool".to_owned(),
            ty: pool_ty.clone(),
            span: sp,
        }],
        ret_ty: pool_ty,
        body: Expr::StructLit {
            name: pool_name,
            base: Some(Box::new(Expr::Var("pool".to_owned(), sp))),
            fields: vec![("items".to_owned(), prune_items)],
            span: sp,
        },
        span: sp,
    });
}

pub(super) fn variant_wild_pat(enum_name: &str, v: &VariantDecl, sp: Span) -> Pat {
    match &v.kind {
        VariantKind::Unit => Pat::Ctor {
            enum_name: enum_name.to_owned(),
            variant: v.name.clone(),
            args: Vec::new(),
            span: sp,
        },
        VariantKind::Tuple(ts) => Pat::Ctor {
            enum_name: enum_name.to_owned(),
            variant: v.name.clone(),
            args: vec![Pat::Wild(sp); ts.len()],
            span: sp,
        },
        VariantKind::Struct(_) => Pat::CtorStruct {
            enum_name: enum_name.to_owned(),
            variant: v.name.clone(),
            fields: vec![FieldPat::Rest],
            span: sp,
        },
    }
}

pub(crate) fn state_pat_to_pat(enum_name: &str, sp_pat: &StatePat, sp: Span) -> Pat {
    match sp_pat {
        StatePat::Unit(v) => Pat::Ctor {
            enum_name: enum_name.to_owned(),
            variant: v.clone(),
            args: Vec::new(),
            span: sp,
        },
        StatePat::Tuple(v, ps) => Pat::Ctor {
            enum_name: enum_name.to_owned(),
            variant: v.clone(),
            args: ps.clone(),
            span: sp,
        },
        StatePat::Struct(v, fps) => Pat::CtorStruct {
            enum_name: enum_name.to_owned(),
            variant: v.clone(),
            fields: fps.clone(),
            span: sp,
        },
    }
}

pub(super) fn state_expr_to_expr(enum_name: &str, se: &StateExpr, sp: Span) -> Expr {
    match se {
        StateExpr::Unit(v) => Expr::QualCall {
            ns: enum_name.to_owned(),
            op: v.clone(),
            args: None,
            span: sp,
        },
        StateExpr::Tuple(v, es) => Expr::QualCall {
            ns: enum_name.to_owned(),
            op: v.clone(),
            args: Some(es.clone()),
            span: sp,
        },
        StateExpr::Struct(v, fields) => Expr::CtorStruct {
            enum_name: enum_name.to_owned(),
            variant: v.clone(),
            fields: fields.clone(),
            span: sp,
        },
        StateExpr::If {
            cond,
            then_st,
            else_st,
        } => Expr::If {
            cond: cond.clone(),
            then_br: Box::new(state_expr_to_expr(enum_name, then_st, sp)),
            else_br: Box::new(state_expr_to_expr(enum_name, else_st, sp)),
            span: sp,
        },
    }
}

#[expect(clippy::too_many_lines, reason = "synthesizes Stage-0 callable rule wrapper")]
pub(super) fn build_rule_fn_body(
    m: &CoreMachine,
    rule: &RuleDecl,
    inst_name: &str,
    state_enum_name: &str,
    guarded: bool,
    sp: Span,
) -> Expr {
    // 1. Construct updated `M__Inst` & return value
    let mut upd_fields = Vec::new();
    if let Some(st) = &rule.state_trans {
        upd_fields.push((
            "__state".to_owned(),
            state_expr_to_expr(state_enum_name, &st.to, sp),
        ));
    }
    for d in &rule.diffs {
        if let Some(after) = &d.after {
            upd_fields.push((d.tape.clone(), after.clone()));
        }
    }
    let next_inst = Expr::StructLit {
        name: inst_name.to_owned(),
        base: Some(Box::new(Expr::Var("__inst".to_owned(), sp))),
        fields: upd_fields,
        span: sp,
    };
    let ret_val = rule
        .ret_expr
        .clone()
        .unwrap_or(Expr::Unit(sp));
    let fail_expr = Expr::Tuple(
        Box::new(Expr::Var("__inst".to_owned(), sp)),
        Box::new(Expr::None(sp)),
        sp,
    );
    let mut inner = if guarded {
        Expr::Tuple(
            Box::new(next_inst),
            Box::new(Expr::Some(Box::new(ret_val), sp)),
            sp,
        )
    } else {
        Expr::Tuple(Box::new(next_inst), Box::new(ret_val), sp)
    };

    // 2. Wrap `where` clauses (right-to-left)
    for wc in rule.where_clauses.iter().rev() {
        match wc {
            WhereClause::Requires(cond, _) => {
                inner = Expr::If {
                    cond: Box::new(cond.clone()),
                    then_br: Box::new(inner),
                    else_br: Box::new(fail_expr.clone()),
                    span: sp,
                };
            }
            WhereClause::Let(pat, val, _) => {
                if pat_is_irrefutable(pat) {
                    inner = Expr::Let {
                        pat: pat.clone(),
                        ty: None,
                        value: Box::new(val.clone()),
                        body: Box::new(inner),
                        span: sp,
                    };
                } else {
                    inner = Expr::Match {
                        scrutinee: Box::new(val.clone()),
                        arms: vec![(pat.clone(), inner), (Pat::Wild(sp), fail_expr.clone())],
                        span: sp,
                    };
                }
            }
            WhereClause::Emit(_, _) => {}
        }
    }

    // 3. Match tape diff patterns (binding tape vars; if refutable, fail arm returns fail_expr)
    for d in rule.diffs.iter().rev() {
        let tape_read = Expr::Field {
            base: Box::new(Expr::Var("__inst".to_owned(), sp)),
            field: d.tape.clone(),
            span: sp,
        };
        if matches!(&d.pat, Pat::Wild(_)) {
            continue;
        }
        if pat_is_irrefutable(&d.pat) {
            inner = Expr::Let {
                pat: d.pat.clone(),
                ty: None,
                value: Box::new(tape_read),
                body: Box::new(inner),
                span: sp,
            };
        } else {
            inner = Expr::Match {
                scrutinee: Box::new(tape_read),
                arms: vec![(d.pat.clone(), inner), (Pat::Wild(sp), fail_expr.clone())],
                span: sp,
            };
        }
    }

    // 4. Bind all tapes of `m` by name so `where` clauses and RHS expressions can read any tape directly!
    let bound_in_diffs: BTreeSet<&str> = rule
        .diffs
        .iter()
        .filter_map(|d| match &d.pat {
            Pat::Var(v, _) if v == &d.tape => Some(d.tape.as_str()),
            _ => None,
        })
        .collect();
    for t in m.tapes.iter().rev() {
        if bound_in_diffs.contains(t.name.as_str()) {
            continue;
        }
        // Avoid shadowing input parameters
        let shadows_param = rule.input.as_ref().is_some_and(|(p, _)| p == &t.name)
            || rule.extra_inputs.iter().any(|(p, _)| p == &t.name);
        if shadows_param {
            continue;
        }
        inner = Expr::Let {
            pat: Pat::Var(t.name.clone(), sp),
            ty: None,
            value: Box::new(Expr::Field {
                base: Box::new(Expr::Var("__inst".to_owned(), sp)),
                field: t.name.clone(),
                span: sp,
            }),
            body: Box::new(inner),
            span: sp,
        };
    }

    // 5. Match `From` state pattern if stateful
    if let Some(st) = &rule.state_trans {
        let pat = state_pat_to_pat(state_enum_name, &st.from, sp);
        if guarded {
            inner = Expr::Match {
                scrutinee: Box::new(Expr::Field {
                    base: Box::new(Expr::Var("__inst".to_owned(), sp)),
                    field: "__state".to_owned(),
                    span: sp,
                }),
                arms: vec![(pat, inner), (Pat::Wild(sp), fail_expr)],
                span: sp,
            };
        } else {
            // Total rule in known state (statically checked by finite-state typestate!)
            let mut arms = vec![(pat, inner)];
            if m.states.len() > 1 {
                // Unreachable fallback satisfying Lean/Rust match exhaustiveness
                let fallback_val = default_expr_for_type(
                    rule.ret_ty.as_ref().unwrap_or(&TypeExpr::Unit),
                    sp,
                );
                arms.push((
                    Pat::Wild(sp),
                    Expr::Tuple(
                        Box::new(Expr::Var("__inst".to_owned(), sp)),
                        Box::new(fallback_val),
                        sp,
                    ),
                ));
            }
            inner = Expr::Match {
                scrutinee: Box::new(Expr::Field {
                    base: Box::new(Expr::Var("__inst".to_owned(), sp)),
                    field: "__state".to_owned(),
                    span: sp,
                }),
                arms,
                span: sp,
            };
        }
    }

    inner
}

pub(super) fn build_auto_rule_try_expr(
    m: &CoreMachine,
    rule: &RuleDecl,
    inst_name: &str,
    state_enum_name: &str,
    sp: Span,
) -> Expr {
    let mut upd_fields = Vec::new();
    if let Some(st) = &rule.state_trans {
        upd_fields.push((
            "__state".to_owned(),
            state_expr_to_expr(state_enum_name, &st.to, sp),
        ));
    }
    for d in &rule.diffs {
        if let Some(after) = &d.after {
            upd_fields.push((d.tape.clone(), after.clone()));
        }
    }
    let next_inst = Expr::StructLit {
        name: inst_name.to_owned(),
        base: Some(Box::new(Expr::Var("__inst".to_owned(), sp))),
        fields: upd_fields,
        span: sp,
    };
    let mut inner = Expr::Some(Box::new(next_inst), sp);
    for wc in rule.where_clauses.iter().rev() {
        match wc {
            WhereClause::Requires(cond, _) => {
                inner = Expr::If {
                    cond: Box::new(cond.clone()),
                    then_br: Box::new(inner),
                    else_br: Box::new(Expr::None(sp)),
                    span: sp,
                };
            }
            WhereClause::Let(pat, val, _) => {
                if pat_is_irrefutable(pat) {
                    inner = Expr::Let {
                        pat: pat.clone(),
                        ty: None,
                        value: Box::new(val.clone()),
                        body: Box::new(inner),
                        span: sp,
                    };
                } else {
                    inner = Expr::Match {
                        scrutinee: Box::new(val.clone()),
                        arms: vec![(pat.clone(), inner), (Pat::Wild(sp), Expr::None(sp))],
                        span: sp,
                    };
                }
            }
            WhereClause::Emit(_, _) => {}
        }
    }
    for d in rule.diffs.iter().rev() {
        let tape_read = Expr::Field {
            base: Box::new(Expr::Var("__inst".to_owned(), sp)),
            field: d.tape.clone(),
            span: sp,
        };
        if matches!(&d.pat, Pat::Wild(_)) {
            continue;
        }
        if pat_is_irrefutable(&d.pat) {
            inner = Expr::Let {
                pat: d.pat.clone(),
                ty: None,
                value: Box::new(tape_read),
                body: Box::new(inner),
                span: sp,
            };
        } else {
            inner = Expr::Match {
                scrutinee: Box::new(tape_read),
                arms: vec![(d.pat.clone(), inner), (Pat::Wild(sp), Expr::None(sp))],
                span: sp,
            };
        }
    }
    for t in m.tapes.iter().rev() {
        inner = Expr::Let {
            pat: Pat::Var(t.name.clone(), sp),
            ty: None,
            value: Box::new(Expr::Field {
                base: Box::new(Expr::Var("__inst".to_owned(), sp)),
                field: t.name.clone(),
                span: sp,
            }),
            body: Box::new(inner),
            span: sp,
        };
    }
    if let Some(st) = &rule.state_trans {
        let pat = state_pat_to_pat(state_enum_name, &st.from, sp);
        inner = Expr::Match {
            scrutinee: Box::new(Expr::Field {
                base: Box::new(Expr::Var("__inst".to_owned(), sp)),
                field: "__state".to_owned(),
                span: sp,
            }),
            arms: vec![(pat, inner), (Pat::Wild(sp), Expr::None(sp))],
            span: sp,
        };
    }
    inner
}

pub(super) fn default_expr_for_type(ty: &TypeExpr, sp: Span) -> Expr {
    match ty {
        TypeExpr::Bool => Expr::Bool(false, sp),
        TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::I64
        | TypeExpr::U256
        | TypeExpr::Int => Expr::Int(0, sp),
        TypeExpr::Str => Expr::Str(String::new(), sp),
        TypeExpr::Option(_) => Expr::None(sp),
        TypeExpr::List(_) => Expr::List(Vec::new(), sp),
        TypeExpr::Map(_, _) => Expr::QualCall {
            ns: "Map".to_owned(),
            op: "empty".to_owned(),
            args: Some(Vec::new()),
            span: sp,
        },
        TypeExpr::Tuple(a, b, ..) => Expr::Tuple(
            Box::new(default_expr_for_type(a, sp)),
            Box::new(default_expr_for_type(b, sp)),
            sp,
        ),
        _ => Expr::Unit(sp),
    }
}
