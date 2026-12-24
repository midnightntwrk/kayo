#![forbid(unsafe_code)]
//! Hook-free, pure World-1 constant evaluator used by [`crate::lang::core_ir::CoreProgram::seal`]
//! inside `kayo-lang-core` without depending on `kayo-lang-eval`, `kayo-hooks`, or `wasmtime`.

use crate::lang::ast::{Expr as SurfaceExpr, Program, TopItem};
use crate::lang::core_ir::{
    BinOp, BitField, CalleeTarget, CoreGenericArg, CoreGenericParam, CoreProgram, CoreProgramData,
    DeclKey, Expr, FieldPat, FnDecl, IntWidth, Pat, QualTarget, TypeExpr, UnOp,
};
use crate::lang::span::{LangError, Span};
use crate::lang::stdlib_pure::{
    apply_binop, checked_int, coerce_type, eval_builtin_qual, extract_bits_u256, val_eq,
    val_to_bits_u256,
};
use crate::lang::u256::KayoU256;
use crate::lang::val::{Env, EvalFlow, Val};
use kayo_budget::{Budget, HostBudgetLimits};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

const MAX_CONST_CALL_DEPTH: u32 = 256;

struct ConstWorld<'a> {
    program: &'a CoreProgram,
    consts: BTreeMap<String, Val>,
    fns: BTreeMap<&'a str, &'a FnDecl>,
    /// Values of the const `Nat` parameters of the function being evaluated.
    nats: BTreeMap<String, u64>,
    depth: u32,
    /// `const_steps` fuel of the initializer being evaluated; one step per evaluated node.
    budget: Budget,
}

impl<'a> ConstWorld<'a> {
    fn new(program: &'a CoreProgram) -> Self {
        Self {
            program,
            consts: BTreeMap::new(),
            fns: program.fns.iter().map(|f| (f.name.as_str(), f)).collect(),
            nats: BTreeMap::new(),
            depth: 0,
            budget: Budget::static_only(HostBudgetLimits::default()),
        }
    }
}

/// Evaluate all top-level `const` initializers in dependency order at elaboration time.
///
/// Each initializer runs under a fresh `HostBudgetLimits::default().const_steps` budget,
/// so a terminating but expensive initializer refuses instead of stalling elaboration.
///
/// # Errors
/// Returns `const-eval-refused` if any constant initializer refuses, propagates `None`/`Err`,
/// or exhausts its `const_steps` budget.
pub fn eval_consts_for_elaboration(program: &CoreProgram) -> Result<(), LangError> {
    if program.consts.is_empty() {
        return Ok(());
    }
    let mut world = ConstWorld::new(program);
    for c in &program.consts {
        world.budget = Budget::static_only(HostBudgetLimits::default());
        match eval_const_expr(&c.value, &mut world, &Env::new()) {
            EvalFlow::Ok(v) => {
                world.consts.insert(c.name.clone(), coerce_type(&c.ty, v));
            }
            EvalFlow::Refused(code) => {
                return Err(LangError::refusal(
                    "const-eval-refused",
                    Span::default(),
                    format!("constant `{}` refused during elaboration: {code}", c.name),
                ));
            }
            EvalFlow::PropNone | EvalFlow::PropErr(_) => {
                return Err(LangError::refusal(
                    "const-eval-refused",
                    Span::default(),
                    format!(
                        "constant `{}` propagated early exit during elaboration",
                        c.name
                    ),
                ));
            }
            EvalFlow::Incomplete(reason) => {
                return Err(LangError::refusal(
                    "const-eval-refused",
                    Span::default(),
                    format!(
                        "constant `{}` hit resource limit during elaboration: {reason}",
                        c.name
                    ),
                ));
            }
        }
    }
    Ok(())
}

/// Pure constant-initializer check returning a plain error string (for backend refusal checks).
///
/// # Errors
/// Returns an error description if any top-level `const` fails evaluation.
pub fn check_constants(program: &CoreProgram) -> Result<(), String> {
    eval_consts_for_elaboration(program).map_err(|err| err.to_string())
}

fn eval_const_expr(expr: &Expr, w: &mut ConstWorld<'_>, env: &Env) -> EvalFlow {
    kayo_par::with_stack(|| eval_const_expr_step(expr, w, env))
}

#[expect(
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "exhaustive pure Core-IR constant evaluator"
)]
fn eval_const_expr_step(expr: &Expr, w: &mut ConstWorld<'_>, env: &Env) -> EvalFlow {
    if let Err(err) = w.budget.charge_const_steps(1) {
        return EvalFlow::Incomplete(err.reason());
    }
    match expr {
        Expr::Unconstrained(_) => EvalFlow::Refused("unconstrained".into()),
        Expr::Unit(_) => EvalFlow::Ok(Val::Unit),
        Expr::Int(n, _) => EvalFlow::Ok(coerce_type(
            &expr.ty().repr().unwrap_or(TypeExpr::Int),
            Val::Z((*n).into()),
        )),
        Expr::BigInt(n, _) => EvalFlow::Ok(coerce_type(
            &expr.ty().repr().unwrap_or(TypeExpr::Int),
            Val::Z(n.parse().expect("validated numeral")),
        )),
        Expr::Float(width, bits, _) => EvalFlow::Ok(match width {
            crate::lang::core_ir::FloatWidth::F32 => {
                #[expect(
                    clippy::cast_possible_truncation,
                    reason = "F32 bit patterns occupy the low 32 bits"
                )]
                let b = *bits as u32;
                Val::F32(kayo_native_rt::KayoF32::from_bits(b))
            }
            crate::lang::core_ir::FloatWidth::F64 => {
                Val::F64(kayo_native_rt::KayoF64::from_bits(*bits))
            }
        }),
        Expr::Bool(b, _) => EvalFlow::Ok(Val::Bool(*b)),
        Expr::Str(s, _) => EvalFlow::Ok(Val::Str(s.clone())),
        Expr::Const(n, _) => w
            .consts
            .get(n)
            .cloned()
            .map_or_else(|| EvalFlow::Refused("unbound-var".into()), EvalFlow::Ok),
        Expr::ConstParam { name, .. } => w.nats.get(name).map_or_else(
            || EvalFlow::Refused("unbound-const-param".into()),
            |n| EvalFlow::Ok(Val::Z(i128::from(*n).into())),
        ),
        Expr::Coerce {
            value,
            src,
            result_ty,
            ..
        } => {
            let crate::lang::core_ir::CoreTy::Int(dst) = result_ty else {
                unreachable!("verified integer conversion")
            };
            let v = match eval_const_expr(value, w, env) {
                EvalFlow::Ok(v) => v,
                other => return other,
            };
            eval_builtin_qual(
                crate::lang::core_ir::BuiltinOp::IntCast(*src, *dst),
                &[v],
                w.program,
            )
        }
        Expr::Var(x, _) => env
            .get(x.id)
            .cloned()
            .map_or_else(|| EvalFlow::Refused("unbound-var".into()), EvalFlow::Ok),
        Expr::Some(e, _) => match eval_const_expr(e, w, env) {
            EvalFlow::Ok(v) => EvalFlow::Ok(Val::Some(Box::new(v))),
            other => other,
        },
        Expr::None(_) => EvalFlow::Ok(Val::None),
        Expr::Ok(e, _) => match eval_const_expr(e, w, env) {
            EvalFlow::Ok(v) => EvalFlow::Ok(Val::Ok(Box::new(v))),
            other => other,
        },
        Expr::Err(e, _) => match eval_const_expr(e, w, env) {
            EvalFlow::Ok(v) => EvalFlow::Ok(Val::Err(Box::new(v))),
            other => other,
        },
        Expr::Tuple(a, b, _) => {
            let va = match eval_const_expr(a, w, env) {
                EvalFlow::Ok(v) => v,
                other => return other,
            };
            let vb = match eval_const_expr(b, w, env) {
                EvalFlow::Ok(v) => v,
                other => return other,
            };
            EvalFlow::Ok(Val::Tuple(Box::new(va), Box::new(vb)))
        }
        Expr::List(es, _) => {
            let mut out = Vec::with_capacity(es.len());
            for e in es {
                match eval_const_expr(e, w, env) {
                    EvalFlow::Ok(v) => out.push(v),
                    other => return other,
                }
            }
            EvalFlow::Ok(Val::List(out.into()))
        }
        Expr::ListCons { head, tail, .. } => {
            let h = match eval_const_expr(head, w, env) {
                EvalFlow::Ok(v) => v,
                other => return other,
            };
            let t = match eval_const_expr(tail, w, env) {
                EvalFlow::Ok(Val::List(vs)) => vs,
                EvalFlow::Ok(_) => return EvalFlow::Refused("expected-list".into()),
                other => return other,
            };
            let mut out = Vec::with_capacity(t.len() + 1);
            out.push(h);
            out.extend(t);
            EvalFlow::Ok(Val::List(out.into()))
        }
        Expr::ListFold {
            list,
            init,
            acc_var,
            elem_var,
            body,
            ..
        } => {
            let elems = match eval_const_expr(list, w, env) {
                EvalFlow::Ok(Val::List(vs)) => vs,
                EvalFlow::Ok(_) => return EvalFlow::Refused("expected-list".into()),
                other => return other,
            };
            let mut acc = match eval_const_expr(init, w, env) {
                EvalFlow::Ok(v) => v,
                other => return other,
            };
            for el in elems {
                let mut e2 = env.clone();
                e2.insert(acc_var.id, acc);
                e2.insert(elem_var.id, el);
                acc = match eval_const_expr(body, w, &e2) {
                    EvalFlow::Ok(v) => v,
                    other => return other,
                };
            }
            EvalFlow::Ok(acc)
        }
        Expr::StructLit {
            name, base, fields, ..
        } => {
            let mut map = match base {
                Some(b) => match eval_const_expr(b, w, env) {
                    EvalFlow::Ok(Val::Struct(_, m)) => m,
                    EvalFlow::Ok(_) => return EvalFlow::Refused("expected-struct".into()),
                    other => return other,
                },
                None => BTreeMap::new(),
            };
            for (k, e) in fields {
                match eval_const_expr(e, w, env) {
                    EvalFlow::Ok(v) => {
                        map.insert(k.clone(), v);
                    }
                    other => return other,
                }
            }
            EvalFlow::Ok(Val::Struct(name.clone(), map))
        }
        Expr::CtorStruct {
            enum_name,
            variant,
            fields,
            ..
        } => {
            let mut map = BTreeMap::new();
            for (k, e) in fields {
                match eval_const_expr(e, w, env) {
                    EvalFlow::Ok(v) => {
                        map.insert(k.clone(), v);
                    }
                    other => return other,
                }
            }
            EvalFlow::Ok(Val::CtorStruct(enum_name.clone(), variant.clone(), map))
        }
        Expr::Field { base, field, .. } => match eval_const_expr(base, w, env) {
            EvalFlow::Ok(Val::Struct(_, m) | Val::CtorStruct(_, _, m)) => m
                .get(field)
                .cloned()
                .map_or_else(|| EvalFlow::Refused("missing-field".into()), EvalFlow::Ok),
            EvalFlow::Ok(_) => EvalFlow::Refused("expected-struct".into()),
            other => other,
        },
        Expr::Unary { op, expr, .. } => match (op, eval_const_expr(expr, w, env)) {
            (UnOp::Not, EvalFlow::Ok(Val::Bool(b))) => EvalFlow::Ok(Val::Bool(!b)),
            (UnOp::Neg, EvalFlow::Ok(Val::Z(n))) => EvalFlow::Ok(Val::Z(-n)),
            (UnOp::Neg, EvalFlow::Ok(Val::Int(width, n))) => checked_int(width, -n),
            (_, EvalFlow::Ok(_)) => EvalFlow::Refused("type-error".into()),
            (_, other) => other,
        },
        Expr::Binary { op, lhs, rhs, .. } => {
            use crate::lang::core_ir::BinOp;
            if *op == BinOp::And {
                return match eval_const_expr(lhs, w, env) {
                    EvalFlow::Ok(Val::Bool(false)) => EvalFlow::Ok(Val::Bool(false)),
                    EvalFlow::Ok(Val::Bool(true)) => eval_const_expr(rhs, w, env),
                    EvalFlow::Ok(_) => EvalFlow::Refused("type-error".into()),
                    other => other,
                };
            }
            if *op == BinOp::Or {
                return match eval_const_expr(lhs, w, env) {
                    EvalFlow::Ok(Val::Bool(true)) => EvalFlow::Ok(Val::Bool(true)),
                    EvalFlow::Ok(Val::Bool(false)) => eval_const_expr(rhs, w, env),
                    EvalFlow::Ok(_) => EvalFlow::Refused("type-error".into()),
                    other => other,
                };
            }
            let lv = match eval_const_expr(lhs, w, env) {
                EvalFlow::Ok(v) => v,
                other => return other,
            };
            let rv = match eval_const_expr(rhs, w, env) {
                EvalFlow::Ok(v) => v,
                other => return other,
            };
            apply_binop(*op, lv, rv)
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => match eval_const_expr(cond, w, env) {
            EvalFlow::Ok(Val::Bool(true)) => eval_const_expr(then_br, w, env),
            EvalFlow::Ok(Val::Bool(false)) => eval_const_expr(else_br, w, env),
            EvalFlow::Ok(_) => EvalFlow::Refused("type-error".into()),
            other => other,
        },
        Expr::Let {
            pat,
            ty,
            value,
            body,
            ..
        } => {
            let v = match eval_const_expr(value, w, env) {
                EvalFlow::Ok(v) => ty.as_ref().map_or(v.clone(), |t| coerce_type(t, v)),
                other => return other,
            };
            let Some(next_env) = match_pat_pure(pat, &v, env) else {
                return EvalFlow::Refused("let-pattern-mismatch".into());
            };
            eval_const_expr(body, w, &next_env)
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            let v = match eval_const_expr(scrutinee, w, env) {
                EvalFlow::Ok(v) => v,
                other => return other,
            };
            for (pat, body) in arms {
                if let Some(next_env) = match_pat_pure(pat, &v, env) {
                    return eval_const_expr(body, w, &next_env);
                }
            }
            EvalFlow::Refused("non-exhaustive-match".into())
        }
        Expr::IsPat { expr, pat, .. } => match eval_const_expr(expr, w, env) {
            EvalFlow::Ok(v) => EvalFlow::Ok(Val::Bool(match_pat_pure(pat, &v, env).is_some())),
            other => other,
        },
        Expr::Try(inner, _, _) => match eval_const_expr(inner, w, env) {
            EvalFlow::Ok(Val::Some(v) | Val::Ok(v)) => EvalFlow::Ok(*v),
            EvalFlow::Ok(Val::None) => EvalFlow::PropNone,
            EvalFlow::Ok(Val::Err(e)) => EvalFlow::PropErr(*e),
            EvalFlow::Ok(_) => EvalFlow::Refused("invalid-try-operand".into()),
            other => other,
        },
        Expr::Assert { cond, rest, .. } => match eval_const_expr(cond, w, env) {
            EvalFlow::Ok(Val::Bool(true)) => match rest {
                Some(r) => eval_const_expr(r, w, env),
                None => EvalFlow::Ok(Val::Unit),
            },
            EvalFlow::Ok(Val::Bool(false)) => EvalFlow::Refused("assert-failed".into()),
            EvalFlow::Ok(_) => EvalFlow::Refused("type-error".into()),
            other => other,
        },
        Expr::QualCall { target, args, .. } => {
            let mut vals = Vec::new();
            if let Some(es) = args {
                vals.reserve(es.len());
                for e in es {
                    match eval_const_expr(e, w, env) {
                        EvalFlow::Ok(v) => vals.push(v),
                        other => return other,
                    }
                }
            }
            match target {
                QualTarget::Builtin(op) => eval_builtin_qual(*op, &vals, w.program),
                QualTarget::Ctor {
                    enum_name, variant, ..
                } => EvalFlow::Ok(Val::Ctor(enum_name.clone(), variant.clone(), vals)),
                QualTarget::Hook { .. } => EvalFlow::Refused(
                    super::resolve::undef_refusal(target).unwrap_or_else(|| "hook-in-const".into()),
                ),
            }
        }
        Expr::Call {
            target,
            args,
            generic_args,
            ..
        } => {
            let mut vals = Vec::with_capacity(args.len());
            for a in args {
                match eval_const_expr(a, w, env) {
                    EvalFlow::Ok(v) => vals.push(v),
                    other => return other,
                }
            }
            let fn_name: Cow<'_, str> = match target {
                CalleeTarget::Fn(name) => Cow::Borrowed(name),
                CalleeTarget::Mapping { mapping, dir } => {
                    Cow::Owned(format!("{mapping}{}", dir.suffix()))
                }
                CalleeTarget::Query(_)
                | CalleeTarget::Law(_)
                | CalleeTarget::Grammar { .. }
                | CalleeTarget::Builtin(_) => {
                    return EvalFlow::Refused("unsupported-const-callee".into());
                }
            };
            let Some(&f) = w.fns.get(&*fn_name) else {
                return EvalFlow::Refused(format!("unknown-const-callee:{fn_name}"));
            };
            if w.depth >= MAX_CONST_CALL_DEPTH {
                return EvalFlow::Incomplete(format!("call-depth-exhausted:{MAX_CONST_CALL_DEPTH}"));
            }
            let mut call_env = Env::new();
            for (p, v) in f.params.iter().zip(vals) {
                call_env.insert(p.id, coerce_type(&p.ty, v));
            }
            let mut nats = BTreeMap::new();
            for (p, arg) in f.generic_params.iter().zip(generic_args) {
                if let (CoreGenericParam::ConstNat { name, min }, CoreGenericArg::Nat(e)) = (p, arg)
                {
                    match e.eval(&w.nats) {
                        Some(n) if n >= *min => nats.insert(name.clone(), n),
                        _ => return EvalFlow::Refused("const-nat-out-of-range".into()),
                    };
                }
            }
            let caller_nats = std::mem::replace(&mut w.nats, nats);
            w.depth += 1;
            let res = if let Some(req) = &f.requires {
                match eval_const_expr(req, w, &call_env) {
                    EvalFlow::Ok(Val::Bool(true)) => eval_const_expr(&f.body, w, &call_env),
                    EvalFlow::Ok(_) => EvalFlow::Refused("requires-failed".into()),
                    other => other,
                }
            } else {
                eval_const_expr(&f.body, w, &call_env)
            };
            w.depth -= 1;
            w.nats = caller_nats;
            match res {
                EvalFlow::Ok(v) => EvalFlow::Ok(coerce_type(&f.ret_ty, v)),
                EvalFlow::PropNone => EvalFlow::Ok(Val::None),
                EvalFlow::PropErr(e) => EvalFlow::Ok(Val::Err(Box::new(e))),
                other => other,
            }
        }
        Expr::Quantifier { .. }
        | Expr::MachineInit { .. }
        | Expr::MachineRun { .. }
        | Expr::MethodCall { .. }
        | Expr::TemporalMatch { .. } => EvalFlow::Refused("unsupported-const-expr".into()),
    }
}

fn match_pat_pure(pat: &Pat, val: &Val, env: &Env) -> Option<Env> {
    match (pat, val) {
        (Pat::Wild, _) | (Pat::None, Val::None) => Some(env.clone()),
        (Pat::Int(n), Val::Int(_, m)) => (*n == *m).then(|| env.clone()),
        (Pat::Int(n), Val::U256(u)) => (KayoU256::from_i128(*n) == Some(*u)).then(|| env.clone()),
        (Pat::Int(n), Val::Z(m)) => (*m == (*n).into()).then(|| env.clone()),
        (Pat::BigZ(u), Val::Z(m)) => (m == u).then(|| env.clone()),
        (Pat::U256(u), Val::U256(m)) => (m == u).then(|| env.clone()),
        (Pat::Float(crate::lang::core_ir::FloatWidth::F32, bits), Val::F32(x)) => {
            (u64::from(x.to_bits()) == *bits).then(|| env.clone())
        }
        (Pat::Float(crate::lang::core_ir::FloatWidth::F64, bits), Val::F64(x)) => {
            (x.to_bits() == *bits).then(|| env.clone())
        }
        (Pat::Bool(b1), Val::Bool(b2)) => (*b1 == *b2).then(|| env.clone()),
        (Pat::Str(s1), Val::Str(s2)) => (s1 == s2).then(|| env.clone()),
        (Pat::Bind(x), v) => {
            let mut next = env.clone();
            next.insert(x.id, v.clone());
            Some(next)
        }
        (Pat::EqVar(x), v) => val_eq(env.get(x.id)?, v).then(|| env.clone()),
        (Pat::At(x, p), v) => {
            let mut e1 = env.clone();
            e1.insert(x.id, v.clone());
            match_pat_pure(p, v, &e1)
        }
        (Pat::Or(p1, p2), v) => match_pat_pure(p1, v, env).or_else(|| match_pat_pure(p2, v, env)),
        (Pat::Some(p), Val::Some(v)) | (Pat::Ok(p), Val::Ok(v)) | (Pat::Err(p), Val::Err(v)) => {
            match_pat_pure(p, v, env)
        }
        (Pat::Tuple(p1, p2), Val::Tuple(v1, v2)) => {
            let e1 = match_pat_pure(p1, v1, env)?;
            match_pat_pure(p2, v2, &e1)
        }
        (
            Pat::Ctor {
                enum_name: e1,
                variant: v1,
                args: ps,
                ..
            },
            Val::Ctor(e2, v2, vs),
        ) if e1 == e2 && v1 == v2 && ps.len() == vs.len() => {
            let mut cur = env.clone();
            for (p, v) in ps.iter().zip(vs) {
                cur = match_pat_pure(p, v, &cur)?;
            }
            Some(cur)
        }
        (
            Pat::CtorStruct {
                enum_name: e1,
                variant: v1,
                fields: fps,
                ..
            },
            Val::CtorStruct(e2, v2, map),
        ) if e1 == e2 && v1 == v2 => match_fields_pure(fps, map, env),
        (
            Pat::Struct {
                name: opt_name,
                fields: fps,
                ..
            },
            Val::Struct(s2, map),
        ) if opt_name.as_deref().is_none_or(|n| n == s2) => match_fields_pure(fps, map, env),
        (Pat::Bits(bfs), v) => match_bits_pure(bfs, v, env),
        (Pat::ListEmpty, Val::List(vs)) if vs.is_empty() => Some(env.clone()),
        (Pat::ListSingle(p), Val::List(vs)) if vs.len() == 1 => match_pat_pure(p, &vs[0], env),
        (Pat::ListCons { head, tail, .. }, Val::List(vs)) if !vs.is_empty() => {
            let e1 = match_pat_pure(head, &vs[0], env)?;
            match_pat_pure(tail, &Val::List(vs.tail_from(1)), &e1)
        }
        _ => None,
    }
}

fn match_bits_pure(bfs: &[BitField], v: &Val, env: &Env) -> Option<Env> {
    let (raw, _) = val_to_bits_u256(v)?;
    let mut rem = bfs.iter().fold(0u32, |acc, b| match b {
        BitField::Lit { width, .. } | BitField::Var { width, .. } => acc.saturating_add(*width),
    });
    let mut cur = env.clone();
    for bf in bfs {
        match bf {
            BitField::Lit { value, width, .. } => {
                rem = rem.saturating_sub(*width);
                if extract_bits_u256(&raw, rem, *width) != KayoU256::from_i128(*value)? {
                    return None;
                }
            }
            BitField::Var { name, width, .. } => {
                rem = rem.saturating_sub(*width);
                let extracted = extract_bits_u256(&raw, rem, *width);
                let val = match IntWidth::for_bit_width(*width) {
                    IntWidth::U256 | IntWidth::Int => Val::U256(extracted),
                    w => Val::Int(w, extracted.to_i128()?),
                };
                cur.insert(name.id, val);
            }
        }
    }
    Some(cur)
}

fn match_fields_pure(fps: &[FieldPat], map: &BTreeMap<String, Val>, env: &Env) -> Option<Env> {
    let mut cur = env.clone();
    for fp in fps {
        match fp {
            FieldPat::Rest => {}
            FieldPat::Named(f, p) => {
                let v = map.get(f)?;
                cur = match_pat_pure(p, v, &cur)?;
            }
            FieldPat::Shorthand(f) => {
                let v = map.get(&f.name_hint)?;
                cur = match_pat_pure(&Pat::Bind(f.clone()), v, &cur)?;
            }
        }
    }
    Some(cur)
}

/// Shape of one node of a linear `Int` initializer, shared by the surface AST and Core-IR so that
/// both stages compute the same value.
pub(crate) enum LinearNode<'e, E> {
    /// Integer literal; `None` when it does not fit `i128`.
    Lit(Option<i128>),
    /// `-e`
    Neg(&'e E),
    /// `lhs op rhs` for `+`, `-` and `*`.
    Binary(BinOp, &'e E, &'e E),
    /// Reference to a name.
    Name(&'e str),
    /// Any other expression.
    Other,
}

/// Expression whose linear fragment the const pass evaluates.
pub(crate) trait LinearExpr: Sized {
    /// Classifies the root node.
    fn linear_node(&self) -> LinearNode<'_, Self>;
}

impl LinearExpr for crate::lang::ast::Expr {
    fn linear_node(&self) -> LinearNode<'_, Self> {
        match self {
            Self::Int(n, _) => LinearNode::Lit(Some(*n)),
            Self::BigInt(n, _) => LinearNode::Lit(n.parse().ok()),
            Self::Var(n, _) => LinearNode::Name(n),
            Self::Unary { op: UnOp::Neg, expr, .. } => LinearNode::Neg(expr),
            Self::Binary { op: op @ (BinOp::Add | BinOp::Sub | BinOp::Mul), lhs, rhs, .. } => {
                LinearNode::Binary(*op, lhs, rhs)
            }
            _ => LinearNode::Other,
        }
    }
}

impl LinearExpr for Expr {
    fn linear_node(&self) -> LinearNode<'_, Self> {
        match self {
            Self::Int(n, _) => LinearNode::Lit(Some(*n)),
            Self::BigInt(n, _) => LinearNode::Lit(n.parse().ok()),
            Self::Const(n, _) => LinearNode::Name(n),
            Self::Unary { op: UnOp::Neg, expr, .. } => LinearNode::Neg(expr),
            Self::Binary { op: op @ (BinOp::Add | BinOp::Sub | BinOp::Mul), lhs, rhs, .. } => {
                LinearNode::Binary(*op, lhs, rhs)
            }
            _ => LinearNode::Other,
        }
    }
}

/// Result of evaluating a `const` as a linear `Int` expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LinearValue {
    /// Mathematical value.
    Value(i128),
    /// The value or an intermediate result does not fit `i128`.
    Overflow,
    /// The declaration is not a linear `Int` constant.
    NonLinear,
}

/// Memoized linear values of a set of `const` declarations, in any declaration order.
struct LinearConsts<'e, E> {
    /// Initializer of every constant; `None` when its declared type is not `Int`.
    inits: BTreeMap<&'e str, Option<&'e E>>,
    /// `None` marks a constant under evaluation.
    memo: BTreeMap<&'e str, Option<LinearValue>>,
}

impl<'e, E: LinearExpr> LinearConsts<'e, E> {
    fn new(consts: impl IntoIterator<Item = (&'e str, &'e TypeExpr, &'e E)>) -> Self {
        Self {
            inits: consts
                .into_iter()
                .map(|(name, ty, value)| (name, (*ty == TypeExpr::Int).then_some(value)))
                .collect(),
            memo: BTreeMap::new(),
        }
    }

    fn get(&mut self, name: &'e str) -> LinearValue {
        if let Some(known) = self.memo.get(name) {
            return known.unwrap_or(LinearValue::NonLinear);
        }
        let Some(Some(init)) = self.inits.get(name).copied() else {
            return LinearValue::NonLinear;
        };
        self.memo.insert(name, None);
        let value = self.eval(init);
        self.memo.insert(name, Some(value));
        value
    }

    fn eval(&mut self, expr: &'e E) -> LinearValue {
        use LinearValue::{NonLinear, Overflow, Value};
        kayo_par::with_stack(|| match expr.linear_node() {
            LinearNode::Lit(n) => n.map_or(Overflow, Value),
            LinearNode::Name(name) => self.get(name),
            LinearNode::Neg(inner) => match self.eval(inner) {
                Value(n) => n.checked_neg().map_or(Overflow, Value),
                other => other,
            },
            LinearNode::Binary(op, lhs, rhs) => match (self.eval(lhs), self.eval(rhs)) {
                (NonLinear, _) | (_, NonLinear) => NonLinear,
                (Value(x), Value(y)) => match op {
                    BinOp::Add => x.checked_add(y),
                    BinOp::Sub => x.checked_sub(y),
                    BinOp::Mul => x.checked_mul(y),
                    _ => return NonLinear,
                }
                .map_or(Overflow, Value),
                _ => Overflow,
            },
            LinearNode::Other => NonLinear,
        })
    }
}

/// Top-level constants as the pre-typecheck pass sees them.
#[derive(Debug, Default)]
pub(crate) struct ConstTable {
    /// Value of every linear `Int` constant.
    pub(crate) values: BTreeMap<String, i128>,
    /// Linear `Int` constants outside `0..=i64::MAX`, including those without an `i128` value.
    pub(crate) out_of_range: BTreeSet<String>,
    /// Constants of another type or with another initializer.
    pub(crate) non_linear: BTreeSet<String>,
    /// Constants named by the type indices of each declaration.
    pub(crate) type_refs: BTreeMap<DeclKey, BTreeSet<String>>,
}

impl ConstTable {
    /// Evaluates the constants of a desugared program.
    ///
    /// # Errors
    /// Returns `cyclic-const` when the initializers refer to each other in a cycle. A cycle through
    /// a function body or a binding expression is refused after type checking.
    pub(crate) fn new(program: &Program) -> Result<Self, LangError> {
        let decls: Vec<(&str, &TypeExpr, &SurfaceExpr, Span)> = program
            .items
            .iter()
            .filter_map(|item| match item {
                TopItem::Const { name, ty, value, span } => {
                    Some((name.as_str(), ty, value, *span))
                }
                _ => None,
            })
            .collect();
        refuse_const_cycles(&decls)?;
        let mut linear = LinearConsts::new(decls.iter().map(|&(n, t, v, _)| (n, t, v)));
        let mut table = Self::default();
        for (name, ..) in decls {
            match linear.get(name) {
                LinearValue::Value(v) => {
                    table.values.insert(name.to_owned(), v);
                    if const_nat(v).is_none() {
                        table.out_of_range.insert(name.to_owned());
                    }
                }
                LinearValue::Overflow => {
                    table.out_of_range.insert(name.to_owned());
                }
                LinearValue::NonLinear => {
                    table.non_linear.insert(name.to_owned());
                }
            }
        }
        Ok(table)
    }
}

/// `value` as a const `Nat`, which ranges over `0..=i64::MAX`.
fn const_nat(value: i128) -> Option<u64> {
    i64::try_from(value).ok().and_then(|v| u64::try_from(v).ok())
}

/// Names that evaluating `e` reads, without entering an expression that can bind a name.
fn direct_reads(e: &SurfaceExpr, out: &mut Vec<String>) {
    use SurfaceExpr as X;
    match e {
        X::Var(n, _) => out.push(n.clone()),
        X::Unary { .. }
        | X::Binary { .. }
        | X::Call { .. }
        | X::QualCall { .. }
        | X::Tuple(..)
        | X::List(..)
        | X::Some(..)
        | X::Ok(..)
        | X::Err(..)
        | X::Field { .. } => {
            crate::lang::ast::for_each_expr_child(e, &mut |c| direct_reads(c, out));
        }
        _ => {}
    }
}

fn refuse_const_cycles(
    decls: &[(&str, &TypeExpr, &SurfaceExpr, Span)],
) -> Result<(), LangError> {
    let index: BTreeMap<&str, usize> =
        decls.iter().enumerate().map(|(i, d)| (d.0, i)).collect();
    let reads: Vec<Vec<usize>> = decls
        .iter()
        .map(|(_, _, value, _)| {
            let mut names = Vec::new();
            direct_reads(value, &mut names);
            names.iter().filter_map(|n| index.get(n.as_str()).copied()).collect()
        })
        .collect();
    // `Some(true)` marks a finished constant, `Some(false)` one on the current path.
    let mut state: Vec<Option<bool>> = vec![None; decls.len()];
    for root in 0..decls.len() {
        if state[root].is_some() {
            continue;
        }
        state[root] = Some(false);
        let mut path = vec![(root, 0)];
        while let Some((at, next)) = path.last_mut() {
            let Some(&dep) = reads[*at].get(*next) else {
                state[*at] = Some(true);
                path.pop();
                continue;
            };
            *next += 1;
            match state[dep] {
                Some(true) => {}
                Some(false) => {
                    return Err(LangError::refusal(
                        "cyclic-const",
                        decls[dep].3,
                        format!("cyclic constant definition involving `{}`", decls[dep].0),
                    ));
                }
                None => {
                    state[dep] = Some(false);
                    path.push((dep, 0));
                }
            }
        }
    }
    Ok(())
}

/// Recomputes [`CoreConst::nat_value`](crate::lang::core_ir::CoreConst::nat_value) of every constant
/// from its initializer.
pub(crate) fn refresh_nat_values(data: &mut CoreProgramData) {
    let values: Vec<Option<u64>> = {
        let mut linear =
            LinearConsts::new(data.consts.iter().map(|c| (c.name.as_str(), &c.ty, &c.value)));
        data.consts
            .iter()
            .map(|c| match linear.get(&c.name) {
                LinearValue::Value(v) => const_nat(v),
                LinearValue::Overflow | LinearValue::NonLinear => None,
            })
            .collect()
    };
    for (c, value) in data.consts.iter_mut().zip(values) {
        c.nat_value = value;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::elaborate_spec;

    /// `const N` folds `levels` nested times over a 50-element list (`50^levels` inner steps).
    fn nested_fold_spec(levels: usize) -> String {
        let xs: Vec<String> = (0..50).map(|i| i.to_string()).collect();
        let sum_xs: Vec<String> = (0..levels).map(|k| format!("x{k}")).collect();
        let mut body = format!("a{} + {}", levels - 1, sum_xs.join(" + "));
        for k in (0..levels).rev() {
            let init = if k == 0 { "0".to_owned() } else { format!("a{}", k - 1) };
            body = format!("List::fold(L, {init}, |a{k}, x{k}| {body})");
        }
        format!(
            "const L: List<Int> = [{}];\nconst N: Int = {body};\ntest ok {{ true }}\n",
            xs.join(", ")
        )
    }

    fn retarget_calls(e: &mut Expr, edit: &mut dyn FnMut(&mut String, &mut CalleeTarget)) {
        if let Expr::Call { callee, target, .. } = e {
            edit(callee, target);
        }
        crate::lang::core_ir::for_each_child_mut(e, &mut |c| retarget_calls(c, &mut *edit));
    }

    fn try_retarget_calls(
        core: &CoreProgram,
        edit: &mut dyn FnMut(&mut String, &mut CalleeTarget),
    ) -> Result<CoreProgram, LangError> {
        core.reseal_delta(|d| {
            for c in &mut d.consts {
                retarget_calls(&mut c.value, edit);
            }
        })
    }

    /// Evaluate an edited copy of the first initializer of a sealed `core` without resealing.
    fn eval_first_const(
        core: &CoreProgram,
        edit: &mut dyn FnMut(&mut String, &mut CalleeTarget),
    ) -> EvalFlow {
        let mut value = core.consts[0].value.clone();
        retarget_calls(&mut value, edit);
        eval_const_expr(&value, &mut ConstWorld::new(core), &Env::new())
    }

    #[test]
    fn const_initializers_within_the_step_budget_evaluate() {
        let core = elaborate_spec(&nested_fold_spec(2)).expect("2-level fold fits const_steps");
        eval_consts_for_elaboration(&core).expect("re-evaluation stays within budget");
    }

    #[test]
    fn const_initializers_exhausting_the_step_budget_refuse() {
        let err = elaborate_spec(&nested_fold_spec(3))
            .expect_err("125k inner fold steps exceed the default const_steps budget");
        assert_eq!(err.refusal_code(), Some("const-eval-refused"), "{err}");
        assert!(err.to_string().contains("budget:const-steps"), "{err}");
    }

    #[test]
    fn const_calls_dispatch_on_the_resolved_target() {
        let core = elaborate_spec(
            "fn dbl(x: Int) -> Int { x + x }\nconst D: Int = dbl(21);\ntest ok { D == 42 }\n",
        )
        .expect("valid spec");
        let err = try_retarget_calls(&core, &mut |callee, _| *callee = "not_a_fn".to_owned())
            .expect_err("sealing refuses a call whose spelling disagrees with its target");
        assert_eq!(err.refusal_code(), Some("invalid-core"), "{err}");
        assert!(err.to_string().contains("resolves to a different target"), "{err}");

        let EvalFlow::Ok(expected) = eval_first_const(&core, &mut |_, _| {}) else {
            panic!("dbl(21) evaluates");
        };
        let EvalFlow::Ok(respelled) =
            eval_first_const(&core, &mut |callee, _| *callee = "not_a_fn".to_owned())
        else {
            panic!("the callee spelling is not used for dispatch");
        };
        assert_eq!(respelled, expected);

        let query = eval_first_const(&core, &mut |_, target| {
            *target = CalleeTarget::Query("dbl".to_owned());
        });
        assert!(
            matches!(&query, EvalFlow::Refused(refusal) if refusal == "unsupported-const-callee"),
            "a query target is refused even when a fn shares its name"
        );
    }
}
