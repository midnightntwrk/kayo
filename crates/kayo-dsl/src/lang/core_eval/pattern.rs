#![forbid(unsafe_code)]
//! Pattern matching (literals, constructors, structs, bit-fields, lists, OR-patterns) and
//! temporal query clause evaluation.

use super::expr::eval_expr;
use super::stdlib::val_eq;
use super::{Env, EvalFlow, Val, World};
use crate::lang::core_ir::IntWidth;
use crate::lang::core_ir::{BitField, FieldPat, Pat, QueryClause};
use crate::lang::u256::KayoU256;
use std::collections::BTreeMap;

pub(super) fn match_pat(pat: &Pat, val: &Val, env: &Env) -> Option<Env> {
    match_pat_inner(pat, val, env, None, None)
}

pub(super) fn match_pat_with_node(
    pat: &Pat,
    val: &Val,
    env: &Env,
    node_id: Option<u64>,
    w: &World<'_>,
) -> Option<Env> {
    match_pat_inner(pat, val, env, node_id, Some(w))
}

fn child_node(w: Option<&World<'_>>, node_id: Option<u64>, idx: usize) -> Option<u64> {
    let (w, nid) = (w?, node_id?);
    w.cst_nodes
        .borrow()
        .get(&nid)
        .and_then(|n| n.children.get(idx).copied())
}

fn match_pat_inner(
    pat: &Pat,
    val: &Val,
    env: &Env,
    node_id: Option<u64>,
    w: Option<&World<'_>>,
) -> Option<Env> {
    match (pat, val) {
        (Pat::Wild, _) | (Pat::None, Val::None) => Some(env.clone()),
        (Pat::Int(n), Val::Int(_, m)) => (*n == *m).then(|| env.clone()),
        (Pat::Int(n), Val::U256(u)) => (KayoU256::from_i128(*n) == Some(*u)).then(|| env.clone()),
        (Pat::Int(n), Val::Z(m)) => (*m == (*n).into()).then(|| env.clone()),
        (Pat::BigInt(u), Val::Z(m)) => (m.to_string() == *u).then(|| env.clone()),
        (Pat::BigInt(u), Val::U256(m)) => (m.to_dec_string() == *u).then(|| env.clone()),
        (Pat::Float(crate::lang::core_ir::FloatWidth::F32, bits), Val::F32(x)) => {
            (u64::from(x.to_bits()) == *bits).then(|| env.clone())
        }
        (Pat::Float(crate::lang::core_ir::FloatWidth::F64, bits), Val::F64(x)) => {
            (x.to_bits() == *bits).then(|| env.clone())
        }
        (Pat::Bool(b1), Val::Bool(b2)) => (*b1 == *b2).then(|| env.clone()),
        (Pat::Str(s1), Val::Str(s2)) => (s1 == s2).then(|| env.clone()),
        (Pat::Bind(x), v) => Some(bind_with_node(x.id, v, node_id, env)),
        (Pat::EqVar(x), v) => val_eq(env.get(x.id)?, v).then(|| env.clone()),
        (Pat::At(x, p), v) => {
            let e1 = bind_with_node(x.id, v, node_id, env);
            match_pat_inner(p, v, &e1, node_id, w)
        }
        (Pat::Or(p1, p2), v) => match_pat_inner(p1, v, env, node_id, w)
            .or_else(|| match_pat_inner(p2, v, env, node_id, w)),
        (Pat::Some(p), Val::Some(v)) | (Pat::Ok(p), Val::Ok(v)) | (Pat::Err(p), Val::Err(v)) => {
            match_pat_inner(p, v, env, child_node(w, node_id, 0), w)
        }
        (Pat::Tuple(p1, p2), Val::Tuple(v1, v2)) => {
            let e1 = match_pat_inner(p1, v1, env, child_node(w, node_id, 0), w)?;
            match_pat_inner(p2, v2, &e1, child_node(w, node_id, 1), w)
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
            for (idx, (p, v)) in ps.iter().zip(vs).enumerate() {
                cur = match_pat_inner(p, v, &cur, child_node(w, node_id, idx), w)?;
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
        (Pat::Bits(bfs), Val::Int(_, raw)) => match_bits_pat(bfs, *raw, env),
        (Pat::ListEmpty, Val::List(vs)) if vs.is_empty() => Some(env.clone()),
        (Pat::ListSingle(p), Val::List(vs)) if vs.len() == 1 => {
            match_pat_inner(p, &vs[0], env, child_node(w, node_id, 0), w)
        }
        (Pat::ListCons { head, tail, .. }, Val::List(vs)) if !vs.is_empty() => {
            let e1 = match_pat_inner(head, &vs[0], env, child_node(w, node_id, 0), w)?;
            match_pat_inner(tail, &Val::List(vs[1..].to_vec()), &e1, None, w)
        }
        _ => None,
    }
}

fn bind_with_node(id: u32, v: &Val, node_id: Option<u64>, env: &Env) -> Env {
    let mut out = env.clone();
    out.insert_with_node(id, v.clone(), node_id);
    out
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
                let mask = if *width >= 127 {
                    i128::MAX
                } else {
                    (1i128 << *width) - 1
                };
                let extracted = (raw >> rem) & mask;
                let w = IntWidth::for_bit_width(*width);
                let val = match w {
                    IntWidth::Int => Val::Z(kayo_native_rt::KayoInt::from(extracted)),
                    IntWidth::U256 => {
                        Val::U256(crate::lang::u256::KayoU256::from_u128(extracted.cast_unsigned()))
                    }
                    _ => Val::Int(w, extracted),
                };
                cur = match_pat(&Pat::Bind(name.clone()), &val, &cur)?;
            }
        }
    }
    Some(cur)
}

pub(super) fn match_field_pats(
    fps: &[FieldPat],
    map: &BTreeMap<String, Val>,
    env: &Env,
) -> Option<Env> {
    let mut cur = env.clone();
    for fp in fps {
        match fp {
            FieldPat::Rest => {}
            FieldPat::Named(f, p) => {
                let v = map.get(f)?;
                cur = match_pat(p, v, &cur)?;
            }
            FieldPat::Shorthand(f) => {
                let v = map.get(&f.name_hint)?;
                cur = match_pat(&Pat::Bind(f.clone()), v, &cur)?;
            }
        }
    }
    Some(cur)
}

pub(super) enum QueryClauseFlow {
    Matched(Env),
    Failed,
    Abort(EvalFlow),
}

pub(super) fn eval_query_clauses(
    clauses: &[QueryClause],
    env: &Env,
    w: &World<'_>,
) -> QueryClauseFlow {
    let mut cur = env.clone();
    for c in clauses {
        match c {
            QueryClause::Requires(e) => match eval_expr(e, w, &cur) {
                EvalFlow::Ok(Val::Bool(true)) => {}
                EvalFlow::Ok(_) => return QueryClauseFlow::Failed,
                other => return QueryClauseFlow::Abort(other),
            },
            QueryClause::RequiresForall {
                var, list_id, pred, ..
            } => {
                let Some(Val::List(elems)) = cur.get(list_id.id).cloned() else {
                    return QueryClauseFlow::Failed;
                };
                for el in elems {
                    let mut e2 = cur.clone();
                    e2.insert(var.id, el);
                    match eval_expr(pred, w, &e2) {
                        EvalFlow::Ok(Val::Bool(true)) => {}
                        EvalFlow::Ok(_) => return QueryClauseFlow::Failed,
                        other => return QueryClauseFlow::Abort(other),
                    }
                }
            }
            QueryClause::Let(p, e) => match eval_expr(e, w, &cur) {
                EvalFlow::Ok(v) => {
                    let Some(next) = match_pat(p, &v, &cur) else {
                        return QueryClauseFlow::Failed;
                    };
                    cur = next;
                }
                other => return QueryClauseFlow::Abort(other),
            },
        }
    }
    QueryClauseFlow::Matched(cur)
}
