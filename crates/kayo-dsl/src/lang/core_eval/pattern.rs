#![forbid(unsafe_code)]
//! Pattern matching (literals, constructors, structs, bit-fields, lists, OR-patterns) and
//! temporal query clause evaluation.

use super::expr::eval_expr;
use super::stdlib::val_eq;
use super::{Env, EvalFlow, Val, World};
use crate::lang::ast::{BitField, FieldPat, Pat, QueryClause};
use crate::lang::core_ir::IntWidth;
use crate::lang::u256::KayoU256;
use std::collections::BTreeMap;

const SPAN_ZERO: crate::lang::span::Span = crate::lang::span::Span::new(0, 0, 0, 0);

pub(super) fn match_pat(pat: &Pat, val: &Val, env: &Env) -> Option<Env> {
    match (pat, val) {
        (Pat::Wild(_), _) | (Pat::None(_), Val::None) => Some(env.clone()),
        (Pat::Int(n, _), Val::Int(_, m)) => (*n == *m).then(|| env.clone()),
        (Pat::Int(n, _), Val::U256(u)) => {
            (KayoU256::from_i128(*n) == Some(*u)).then(|| env.clone())
        }
        (Pat::Int(n, _), Val::Z(m)) => (*m == (*n).into()).then(|| env.clone()),
        (Pat::BigInt(u, _), Val::Z(m)) => (m.to_string() == *u).then(|| env.clone()),
        (Pat::BigInt(u, _), Val::U256(m)) => (m.to_dec_string() == *u).then(|| env.clone()),
        (Pat::Bool(b1, _), Val::Bool(b2)) => (*b1 == *b2).then(|| env.clone()),
        (Pat::Str(s1, _), Val::Str(s2)) => (s1 == s2).then(|| env.clone()),
        (Pat::Var(x, _), v) => match_var(x, v, env),
        (Pat::At(x, p, _), v) => {
            let e1 = match_var(x, v, env)?;
            match_pat(p, v, &e1)
        }
        (Pat::Or(p1, p2, _), v) => match_pat(p1, v, env).or_else(|| match_pat(p2, v, env)),
        (Pat::Some(p, _), Val::Some(v))
        | (Pat::Ok(p, _), Val::Ok(v))
        | (Pat::Err(p, _), Val::Err(v)) => match_pat(p, v, env),
        (Pat::Tuple(p1, p2, _), Val::Tuple(v1, v2)) => {
            let e1 = match_pat(p1, v1, env)?;
            match_pat(p2, v2, &e1)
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
                cur = match_pat(p, v, &cur)?;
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
        ) if e1 == e2 && v1 == v2 => match_field_pats(fps, map, env),
        (
            Pat::Struct {
                name: opt_name,
                fields: fps,
                ..
            },
            Val::Struct(s2, map),
        ) if opt_name.as_deref().is_none_or(|n| n == s2) => match_field_pats(fps, map, env),
        (Pat::Bits(bfs, _), Val::Int(_, raw)) => match_bits_pat(bfs, *raw, env),
        (Pat::ListEmpty(_), Val::List(vs)) if vs.is_empty() => Some(env.clone()),
        (Pat::ListSingle(p, _), Val::List(vs)) if vs.len() == 1 => match_pat(p, &vs[0], env),
        (Pat::ListCons { head, tail, .. }, Val::List(vs)) if !vs.is_empty() => {
            let e1 = match_pat(head, &vs[0], env)?;
            match_pat(tail, &Val::List(vs[1..].to_vec()), &e1)
        }
        _ => None,
    }
}

pub(super) fn match_var(name: &str, v: &Val, env: &Env) -> Option<Env> {
    if let Some(prev) = env.get(name) {
        val_eq(prev, v).then(|| env.clone())
    } else {
        let mut e2 = env.clone();
        e2.insert(name.to_owned(), v.clone());
        Some(e2)
    }
}

pub(super) fn match_bits_pat(bfs: &[BitField], raw: i128, env: &Env) -> Option<Env> {
    let total: u32 = bfs
        .iter()
        .map(|b| match b {
            BitField::Lit { width, .. } | BitField::Var { width, .. } => *width,
        })
        .sum();
    let mut rem = total;
    let mut cur = env.clone();
    for bf in bfs {
        match bf {
            BitField::Lit { value, width, .. } => {
                rem = rem.saturating_sub(*width);
                let extracted = (raw >> rem) & ((1i128 << *width) - 1);
                if extracted != *value {
                    return None;
                }
            }
            BitField::Var { name, width, .. } => {
                rem = rem.saturating_sub(*width);
                let extracted = (raw >> rem) & ((1i128 << *width) - 1);
                cur = match_pat(
                    &Pat::Var(name.clone(), SPAN_ZERO),
                    &Val::Int(IntWidth::U8, extracted),
                    &cur,
                )?;
            }
        }
    }
    Some(cur)
}

pub(super) fn match_field_pats(fps: &[FieldPat], map: &BTreeMap<String, Val>, env: &Env) -> Option<Env> {
    let mut cur = env.clone();
    for fp in fps {
        match fp {
            FieldPat::Rest => {}
            FieldPat::Named(f, p) => {
                let v = map.get(f)?;
                cur = match_pat(p, v, &cur)?;
            }
            FieldPat::Shorthand(f) => {
                let v = map.get(f)?;
                cur = match_pat(
                    &Pat::Var(f.clone(), crate::lang::span::Span::new(0, 0, 0, 0)),
                    v,
                    &cur,
                )?;
            }
        }
    }
    Some(cur)
}

pub(super) fn eval_query_clauses(clauses: &[QueryClause], env: &Env, w: &World<'_>) -> Option<Env> {
    let mut cur = env.clone();
    for c in clauses {
        match c {
            QueryClause::Requires(e, _) => {
                if !matches!(eval_expr(e, w, &cur), EvalFlow::Ok(Val::Bool(true))) {
                    return None;
                }
            }
            QueryClause::RequiresForall {
                var, list_id, pred, ..
            } => {
                let Some(Val::List(elems)) = cur.get(list_id).cloned() else {
                    return None;
                };
                for el in elems {
                    let mut e2 = cur.clone();
                    e2.insert(var.clone(), el);
                    if !matches!(eval_expr(pred, w, &e2), EvalFlow::Ok(Val::Bool(true))) {
                        return None;
                    }
                }
            }
            QueryClause::Let(p, e, _) => {
                let EvalFlow::Ok(v) = eval_expr(e, w, &cur) else {
                    return None;
                };
                cur = match_pat(p, &v, &cur)?;
            }
        }
    }
    Some(cur)
}
