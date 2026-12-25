#![forbid(unsafe_code)]
//! Pattern matching (literals, constructors, structs, bit-fields, lists, OR-patterns) and
//! temporal query clause evaluation.
//!
//! Matching binds directly into the caller's [`Env`] and undoes its own bindings on failure.

use super::expr::{eval_expr, resolve_quantified_list};
use super::stdlib::val_eq;
use super::{Env, EvalFlow, Val, World};
use crate::lang::val::StructVal;
use crate::lang::core_ir::IntWidth;
use crate::lang::core_ir::{BitField, FieldPat, Pat, QueryClause};
use crate::lang::u256::KayoU256;
use crate::lang::val::Mark;
use std::collections::BTreeMap;

/// Which earlier bindings a pattern observes for `EqVar`, repeated `x @ p` and bit-field names.
#[derive(Clone, Copy)]
pub(super) enum Scope {
    /// Every live binding: matching against an accumulated environment.
    All,
    /// Only bindings made after the mark: matching into a fresh environment that is then merged,
    /// so a binding without a CST node keeps the node the slot already had.
    Fresh(Mark),
}

impl Scope {
    pub(super) fn fresh(env: &Env) -> Self {
        Self::Fresh(env.mark())
    }

    fn lookup(self, env: &Env, id: u32) -> Option<&Val> {
        match self {
            Self::All => env.get(id),
            Self::Fresh(m) => env.get_since(m, id),
        }
    }

    fn bind(self, env: &mut Env, id: u32, v: Val, node: Option<u64>) {
        match self {
            Self::All => env.bind(id, v, node),
            Self::Fresh(_) => env.bind_keep_node(id, v, node),
        }
    }
}

/// Matches `pat` against `val` on a copy of `env`, returning the extended copy.
pub(super) fn match_pat(pat: &Pat, val: &Val, env: &Env) -> Option<Env> {
    let mut out = env.clone();
    match_into(pat, val, &mut out, Scope::All, None, None).then_some(out)
}

/// Matches `pat` against `val`, binding into `env`; on failure every binding it made is undone.
pub(super) fn match_into(
    pat: &Pat,
    val: &Val,
    env: &mut Env,
    scope: Scope,
    node_id: Option<u64>,
    w: Option<&World<'_>>,
) -> bool {
    let m = env.mark();
    let ok = match_rec(pat, val, env, scope, node_id, w);
    if !ok {
        env.undo_to(m);
    }
    ok
}

fn child_node(w: Option<&World<'_>>, node_id: Option<u64>, idx: usize) -> Option<u64> {
    w?.child_node_id(node_id, idx)
}

fn field_node(w: Option<&World<'_>>, node_id: Option<u64>, field: &str) -> Option<u64> {
    w?.field_node_id(node_id, field)
}

fn slice_tail_node(w: Option<&World<'_>>, node_id: Option<u64>) -> Option<u64> {
    let (w, nid) = (w?, node_id?);
    let (children_arc, next_offset, first_nz, last_nz) = {
        let nodes = w.cst_nodes.borrow();
        let node = nodes.get(&nid)?;
        let slice = node.child_slice();
        if slice.len() <= 1 {
            return None;
        }
        let rem = &slice[1..];
        let first_nz = rem.iter().copied().find(|&id| id != 0)?;
        let last_nz = rem
            .iter()
            .rev()
            .copied()
            .find(|&id| id != 0)
            .unwrap_or(first_nz);
        (
            std::sync::Arc::clone(&node.children),
            node.children_offset + 1,
            first_nz,
            last_nz,
        )
    };
    let span = w.merged_span([first_nz, last_nz]);
    Some(w.alloc_cst_node(crate::lang::cst::CstSpanNode {
        span,
        children: children_arc,
        children_offset: next_offset,
        fields: BTreeMap::new(),
    }))
}

fn match_rec(
    pat: &Pat,
    val: &Val,
    env: &mut Env,
    scope: Scope,
    node_id: Option<u64>,
    w: Option<&World<'_>>,
) -> bool {
    match (pat, val) {
        (Pat::Wild, _) | (Pat::None, Val::None) => true,
        (Pat::Int(n), Val::Int(_, m)) => *n == *m,
        (Pat::Int(n), Val::U256(u)) => KayoU256::from_i128(*n) == Some(*u),
        (Pat::Int(n), Val::Z(m)) => *m == (*n).into(),
        (Pat::BigZ(u), Val::Z(m)) => m == u,
        (Pat::U256(u), Val::U256(m)) => m == u,
        (Pat::Float(crate::lang::core_ir::FloatWidth::F32, bits), Val::F32(x)) => {
            u64::from(x.to_bits()) == *bits
        }
        (Pat::Float(crate::lang::core_ir::FloatWidth::F64, bits), Val::F64(x)) => {
            x.to_bits() == *bits
        }
        (Pat::Bool(b1), Val::Bool(b2)) => *b1 == *b2,
        (Pat::Str(s1), Val::Str(s2)) => *s1 == **s2,
        (Pat::Bind(x), v) => {
            scope.bind(env, x.id, v.clone(), node_id);
            true
        }
        (Pat::EqVar(x), v) => scope.lookup(env, x.id).is_some_and(|prev| val_eq(prev, v)),
        (Pat::At(x, p), v) => {
            bind_or_check(x.id, v, node_id, env, scope) && match_rec(p, v, env, scope, node_id, w)
        }
        (Pat::Or(p1, p2), v) => {
            let m = env.mark();
            if match_rec(p1, v, env, scope, node_id, w) {
                return true;
            }
            env.undo_to(m);
            match_rec(p2, v, env, scope, node_id, w)
        }
        (Pat::Some(p), Val::Some(v)) | (Pat::Ok(p), Val::Ok(v)) | (Pat::Err(p), Val::Err(v)) => {
            match_rec(p, v, env, scope, child_node(w, node_id, 0), w)
        }
        (Pat::Tuple(p1, p2), Val::Tuple(v1, v2)) => {
            match_rec(p1, v1, env, scope, child_node(w, node_id, 0), w)
                && match_rec(p2, v2, env, scope, child_node(w, node_id, 1), w)
        }
        (
            Pat::Ctor {
                enum_name: e1,
                variant: v1,
                args: ps,
                ..
            },
            Val::Ctor(cv),
        ) if e1 == &cv.enum_name && v1 == &cv.variant && ps.len() == cv.args.len() => {
            let vs = &cv.args;
            ps
                .iter()
                .zip(vs)
                .enumerate()
                .all(|(idx, (p, v))| match_rec(p, v, env, scope, child_node(w, node_id, idx), w))
        }
        (
            Pat::CtorStruct {
                enum_name: e1,
                variant: v1,
                fields: fps,
                ..
            },
            Val::CtorStruct(csv),
        ) if e1 == &csv.enum_name && v1 == &csv.variant => {
            let map = &csv.fields;
            match_field_pats_with_origin(fps, map, env, scope, node_id, w, None)
        }
        (
            Pat::Struct {
                name: opt_name,
                fields: fps,
                ..
            },
            Val::Struct(sv),
        ) if opt_name.as_deref().is_none_or(|n| *n == sv.name) => {
            let StructVal { name: s2, fields: map } = &**sv;
            match_field_pats_with_origin(fps, map, env, scope, node_id, w, Some(s2.as_str()))
        }
        (Pat::Bits(bfs), v @ (Val::Int(..) | Val::U256(_))) => match_bits_pat(bfs, v, env, scope),
        (Pat::ListEmpty, Val::List(vs)) => vs.is_empty(),
        (Pat::ListSingle(p), Val::List(vs)) if vs.len() == 1 => {
            match_rec(p, &vs[0], env, scope, child_node(w, node_id, 0), w)
        }
        (Pat::ListCons { head, tail, .. }, Val::List(vs)) if !vs.is_empty() => {
            if !match_rec(head, &vs[0], env, scope, child_node(w, node_id, 0), w) {
                return false;
            }
            let tail_nid = slice_tail_node(w, node_id);
            match_rec(tail, &Val::List(vs.tail_from(1)), env, scope, tail_nid, w)
        }
        _ => false,
    }
}

/// Lowering reuses an in-scope `VarId` for a repeated `x @ p` or bit-field name, which makes
/// the occurrence a non-linear equality constraint instead of a fresh binding.
fn bind_or_check(id: u32, v: &Val, node_id: Option<u64>, env: &mut Env, scope: Scope) -> bool {
    if let Some(prev) = scope.lookup(env, id) {
        return val_eq(prev, v);
    }
    scope.bind(env, id, v.clone(), node_id);
    true
}

/// Unsigned bit carrier of a `bits!` scrutinee (`I64` uses 64-bit two's-complement);
/// `None` for unbounded `Int` and non-integer values.
fn bits_carrier(val: &Val) -> Option<KayoU256> {
    match val {
        Val::Int(IntWidth::I64, raw) => {
            let bits = i64::try_from(*raw).ok()?.cast_unsigned();
            Some(KayoU256::from_u64(bits))
        }
        Val::Int(IntWidth::U8 | IntWidth::U16 | IntWidth::U32 | IntWidth::U64, raw) => {
            KayoU256::from_i128(*raw)
        }
        Val::U256(u) => Some(*u),
        _ => None,
    }
}

/// Bits `[shift, shift + width)` of `raw`, for any `width` in `0..=256`.
fn extract_bits(raw: KayoU256, shift: u32, width: u32) -> KayoU256 {
    let shifted = raw.shr(shift);
    if width >= 256 {
        shifted
    } else {
        shifted.bitand(KayoU256::ONE.shl(width).wrapping_sub(KayoU256::ONE))
    }
}

fn bits_field_val(bits: KayoU256, width: u32) -> Option<Val> {
    match IntWidth::for_bit_width(width) {
        IntWidth::U256 => Some(Val::U256(bits)),
        IntWidth::Int => Some(Val::Z(kayo_native_rt::KayoInt::from_words(bits.0))),
        w => bits.to_i128().map(|n| Val::Int(w, n)),
    }
}

pub(super) fn match_bits_pat(bfs: &[BitField], val: &Val, env: &mut Env, scope: Scope) -> bool {
    let Some(raw) = bits_carrier(val) else {
        return false;
    };
    let total: u32 = bfs
        .iter()
        .map(|b| match b {
            BitField::Lit { width, .. } | BitField::Var { width, .. } => *width,
        })
        .sum();
    let mut rem = total;
    for bf in bfs {
        match bf {
            BitField::Lit { value, width, .. } => {
                rem = rem.saturating_sub(*width);
                if KayoU256::from_i128(*value) != Some(extract_bits(raw, rem, *width)) {
                    return false;
                }
            }
            BitField::Var { name, width, .. } => {
                rem = rem.saturating_sub(*width);
                let Some(field) = bits_field_val(extract_bits(raw, rem, *width), *width) else {
                    return false;
                };
                if !bind_or_check(name.id, &field, None, env, scope) {
                    return false;
                }
            }
        }
    }
    true
}

pub(super) fn match_field_pats(
    fps: &[FieldPat],
    map: &BTreeMap<String, Val>,
    env: &mut Env,
    scope: Scope,
) -> bool {
    match_field_pats_with_origin(fps, map, env, scope, None, None, None)
}

fn match_field_pats_with_origin(
    fps: &[FieldPat],
    map: &BTreeMap<String, Val>,
    env: &mut Env,
    scope: Scope,
    node_id: Option<u64>,
    w: Option<&World<'_>>,
    struct_name: Option<&str>,
) -> bool {
    for fp in fps {
        let ok = match fp {
            FieldPat::Rest => true,
            FieldPat::Named(f, p) => {
                let fnid = field_node(w, node_id, f)
                    .or_else(|| (struct_name == Some("Cst") && f == "ast").then_some(node_id).flatten());
                map.get(f)
                    .is_some_and(|v| match_rec(p, v, env, scope, fnid, w))
            }
            FieldPat::Shorthand(f) => {
                let fnid = field_node(w, node_id, &f.name_hint).or_else(|| {
                    (struct_name == Some("Cst") && f.name_hint == "ast")
                        .then_some(node_id)
                        .flatten()
                });
                map.get(&f.name_hint).is_some_and(|v| {
                    scope.bind(env, f.id, v.clone(), fnid);
                    true
                })
            }
        };
        if !ok {
            return false;
        }
    }
    true
}

pub(super) enum QueryClauseFlow {
    Matched,
    Failed,
    Abort(EvalFlow),
}

/// Evaluates temporal `where` clauses, leaving their bindings in `env` on [`QueryClauseFlow::Matched`].
///
/// Callers scope `env` so that the bindings are undone afterwards on every outcome.
pub(super) fn eval_query_clauses(
    clauses: &[QueryClause],
    env: &mut Env,
    w: &World<'_>,
) -> QueryClauseFlow {
    for c in clauses {
        match c {
            QueryClause::Requires(e) => match eval_expr(e, w, env) {
                EvalFlow::Ok(Val::Bool(true)) => {}
                EvalFlow::Ok(_) => return QueryClauseFlow::Failed,
                other => return QueryClauseFlow::Abort(other),
            },
            QueryClause::RequiresForall {
                var, list_id, pred, ..
            } => {
                let elems = match resolve_quantified_list(list_id, w, env) {
                    EvalFlow::Ok(Val::List(elems)) => elems,
                    EvalFlow::Ok(_) => return QueryClauseFlow::Failed,
                    other => return QueryClauseFlow::Abort(other),
                };
                let elem_nids: Vec<Option<u64>> = env
                    .get_node_id(list_id.id)
                    .and_then(|nid| {
                        w.cst_nodes.borrow().get(&nid).map(|n| {
                            n.child_slice()
                                .iter()
                                .map(|&id| (id != 0).then_some(id))
                                .collect()
                        })
                    })
                    .unwrap_or_default();
                for (idx, el) in elems.iter().enumerate() {
                    let el_nid = elem_nids.get(idx).copied().flatten();
                    w.last_node_id.set(None);
                    let res = env.scoped(|env| {
                        env.insert_with_node(var.id, el.clone(), el_nid);
                        eval_expr(pred, w, env)
                    });
                    match res {
                        EvalFlow::Ok(Val::Bool(true)) => {}
                        EvalFlow::Ok(_) => return QueryClauseFlow::Failed,
                        other => return QueryClauseFlow::Abort(other),
                    }
                }
            }
            QueryClause::Let(p, e) => {
                w.last_node_id.set(None);
                match eval_expr(e, w, env) {
                    EvalFlow::Ok(v) => {
                        let nid = w.last_node_id.get();
                        if !match_into(p, &v, env, Scope::All, nid, Some(w)) {
                            return QueryClauseFlow::Failed;
                        }
                    }
                    other => return QueryClauseFlow::Abort(other),
                }
            }
        }
    }
    QueryClauseFlow::Matched
}

#[cfg(test)]
mod tests {
    use super::super::{EvalOutcome, Val, eval_program_all_tests};
    use super::{Env, Pat, Scope, match_into};
    use crate::lang::core_ir::VarId;

    fn outcomes(src: &str) -> Vec<EvalOutcome> {
        let core = crate::lang::elaborate_spec(src).expect("valid spec");
        eval_program_all_tests(&core)
            .into_iter()
            .map(|(_, o)| o)
            .collect()
    }

    fn var(id: u32) -> VarId {
        VarId {
            id,
            name_hint: format!("v{id}"),
        }
    }

    #[test]
    fn repeated_at_binder_is_an_equality_constraint() {
        let got = outcomes(
            "fn same(p: (U8, U8)) -> Bool { match (p) { (x, x @ _) => true, _ => false } }
             test eq { same((5, 5)) }
             test ne { same((5, 6)) }",
        );
        assert_eq!(
            got,
            vec![
                EvalOutcome::Finished(Val::Bool(true)),
                EvalOutcome::Finished(Val::Bool(false)),
            ]
        );
    }

    #[test]
    fn repeated_bit_field_is_an_equality_constraint() {
        let got = outcomes(
            "fn twin(x: U8) -> Bool { match x { bits![a:4, a:4] => true, _ => false } }
             test eq { twin(85) }
             test ne { twin(86) }",
        );
        assert_eq!(
            got,
            vec![
                EvalOutcome::Finished(Val::Bool(true)),
                EvalOutcome::Finished(Val::Bool(false)),
            ]
        );
    }

    #[test]
    fn failed_match_undoes_partial_bindings() {
        let mut env = Env::new();
        env.insert(0, Val::Bool(true));
        let pat = Pat::Tuple(Box::new(Pat::Bind(var(0))), Box::new(Pat::Bool(false)));
        let val = Val::Tuple(Box::new(Val::Unit), Box::new(Val::Bool(true)));
        let before = env.mark();
        assert!(!match_into(&pat, &val, &mut env, Scope::All, None, None));
        assert_eq!(env.mark(), before);
        assert_eq!(env.get(0), Some(&Val::Bool(true)));
    }

    #[test]
    fn or_pattern_undoes_the_failed_alternative() {
        let mut env = Env::new();
        let left = Pat::Tuple(Box::new(Pat::Bind(var(1))), Box::new(Pat::Bool(false)));
        let right = Pat::Tuple(Box::new(Pat::Wild), Box::new(Pat::Bind(var(2))));
        let pat = Pat::Or(Box::new(left), Box::new(right));
        let val = Val::Tuple(Box::new(Val::Unit), Box::new(Val::Bool(true)));
        assert!(match_into(&pat, &val, &mut env, Scope::All, None, None));
        assert_eq!(env.get(1), None);
        assert_eq!(env.get(2), Some(&Val::Bool(true)));
    }

    #[test]
    fn fresh_scope_hides_outer_bindings_from_eqvar() {
        let mut env = Env::new();
        env.insert(3, Val::Bool(true));
        let scope = Scope::fresh(&env);
        assert!(!match_into(&Pat::EqVar(var(3)), &Val::Bool(true), &mut env, scope, None, None));
        assert!(match_into(&Pat::EqVar(var(3)), &Val::Bool(true), &mut env, Scope::All, None, None));
    }

    #[test]
    fn fresh_scope_keeps_the_outer_node_when_binding_without_one() {
        let mut env = Env::new();
        env.insert_with_node(4, Val::Unit, Some(7));
        let scope = Scope::fresh(&env);
        assert!(match_into(&Pat::Bind(var(4)), &Val::Bool(false), &mut env, scope, None, None));
        assert_eq!(env.get_node_id(4), Some(7));
        assert!(match_into(&Pat::Bind(var(4)), &Val::Bool(false), &mut env, Scope::All, None, None));
        assert_eq!(env.get_node_id(4), None);
    }

    #[test]
    fn bigz_and_u256_patterns_never_cross_match() {
        let big = "340282366920938463463374607431768211456";
        let z: kayo_native_rt::KayoInt = big.parse().expect("decimal");
        let u = crate::lang::u256::KayoU256(z.checked_words().expect("fits U256"));
        let mut env = Env::new();
        let bigz = Pat::BigZ(z.clone());
        let u256 = Pat::U256(u);
        assert!(match_into(&bigz, &Val::Z(z.clone()), &mut env, Scope::All, None, None));
        assert!(match_into(&u256, &Val::U256(u), &mut env, Scope::All, None, None));
        assert!(!match_into(&bigz, &Val::U256(u), &mut env, Scope::All, None, None));
        assert!(!match_into(&u256, &Val::Z(z), &mut env, Scope::All, None, None));
    }

    #[test]
    fn bigint_literal_patterns_evaluate_by_type() {
        let got = outcomes(
            "fn z(n: Int) -> Bool { match n { 340282366920938463463374607431768211456 => true, _ => false } }
             fn u(n: U256) -> Bool { match n { 340282366920938463463374607431768211456 => true, _ => false } }
             test zt { z(340282366920938463463374607431768211456) }
             test zf { z(340282366920938463463374607431768211457) }
             test ut { u(340282366920938463463374607431768211456) }
             test uf { u(1) }",
        );
        assert_eq!(
            got,
            vec![
                EvalOutcome::Finished(Val::Bool(true)),
                EvalOutcome::Finished(Val::Bool(false)),
                EvalOutcome::Finished(Val::Bool(true)),
                EvalOutcome::Finished(Val::Bool(false)),
            ]
        );
    }

    #[test]
    fn origin_struct_and_ctor_struct_patterns_lookup_cst_fields() {
        use super::super::function_world;
        use crate::lang::core_ir::FieldPat;
        use crate::lang::cst::{CstSpanNode, NodeSpan};
        use std::collections::BTreeMap;

        let core = crate::lang::elaborate_spec("test t { 1 }").expect("valid spec");
        let w = function_world(&core, &BTreeMap::new());

        let left_id = w.alloc_cst_node(CstSpanNode::new(
            NodeSpan {
                start: 1,
                end: 4,
                line: 1,
                col: 2,
            },
            Vec::new(),
            BTreeMap::new(),
        ));
        let right_id = w.alloc_cst_node(CstSpanNode::new(
            NodeSpan {
                start: 7,
                end: 11,
                line: 1,
                col: 8,
            },
            Vec::new(),
            BTreeMap::new(),
        ));
        let mut fields = BTreeMap::new();
        fields.insert("left".to_owned(), left_id);
        fields.insert("right".to_owned(), right_id);
        let parent_id = w.alloc_cst_node(CstSpanNode::new(
            NodeSpan {
                start: 1,
                end: 11,
                line: 1,
                col: 2,
            },
            vec![left_id, right_id],
            fields,
        ));

        let mut val_map = BTreeMap::new();
        val_map.insert("left".to_owned(), Val::Z(10.into()));
        val_map.insert("right".to_owned(), Val::Z(20.into()));

        let struct_pat = Pat::Struct {
            name: Some("Pair".to_owned()),
            fields: vec![
                FieldPat::Shorthand(VarId {
                    id: 0,
                    name_hint: "left".to_owned(),
                }),
                FieldPat::Named("right".to_owned(), Pat::Bind(var(1))),
            ],
        };
        let mut env = Env::new();
        assert!(match_into(
            &struct_pat,
            &Val::structure("Pair", val_map.clone()),
            &mut env,
            Scope::All,
            Some(parent_id),
            Some(&w),
        ));
        assert_eq!(env.get_node_id(0), Some(left_id));
        assert_eq!(env.get_node_id(1), Some(right_id));

        let ctor_pat = Pat::CtorStruct {
            enum_name: "E".to_owned(),
            owner: crate::lang::core_ir::CtorOwner::Enum,
            variant: "Pair".to_owned(),
            fields: vec![
                FieldPat::Named("left".to_owned(), Pat::Bind(var(2))),
                FieldPat::Shorthand(VarId {
                    id: 3,
                    name_hint: "right".to_owned(),
                }),
            ],
        };
        assert!(match_into(
            &ctor_pat,
            &Val::ctor_struct("E", "Pair", val_map),
            &mut env,
            Scope::All,
            Some(parent_id),
            Some(&w),
        ));
        assert_eq!(env.get_node_id(2), Some(left_id));
        assert_eq!(env.get_node_id(3), Some(right_id));
    }

    #[test]
    fn list_tail_span_rule_is_consistent_above_and_below_eight_elements() {
        use super::super::function_world;
        use super::slice_tail_node;
        use crate::lang::cst::{CstSpanNode, NodeSpan};
        use std::collections::BTreeMap;

        let core = crate::lang::elaborate_spec("test t { 1 }").expect("valid spec");
        let w = function_world(&core, &BTreeMap::new());

        let mk_span = |start: usize, end: usize| NodeSpan {
            start,
            end,
            line: 1,
            col: start + 1,
        };

        // Helper that builds a list whose middle element has an out-of-order span `[0..100]`,
        // while the first tail element is `[10..15]` and the last tail element is `[20..25]`.
        let run_case = |middle_count: usize| -> (usize, usize) {
            let head = w.alloc_cst_node(CstSpanNode::new(
                mk_span(0, 5),
                Vec::new(),
                BTreeMap::new(),
            ));
            let first_tail = w.alloc_cst_node(CstSpanNode::new(
                mk_span(10, 15),
                Vec::new(),
                BTreeMap::new(),
            ));
            let mut kids = vec![head, first_tail];
            for _ in 0..middle_count {
                kids.push(w.alloc_cst_node(CstSpanNode::new(
                    mk_span(0, 100),
                    Vec::new(),
                    BTreeMap::new(),
                )));
            }
            let last_tail = w.alloc_cst_node(CstSpanNode::new(
                mk_span(20, 25),
                Vec::new(),
                BTreeMap::new(),
            ));
            kids.push(last_tail);
            let list_nid = w.alloc_cst_node(CstSpanNode::new(
                mk_span(0, 100),
                kids,
                BTreeMap::new(),
            ));
            let tail_nid = slice_tail_node(Some(&w), Some(list_nid)).expect("tail node");
            let nodes = w.cst_nodes.borrow();
            let sp = nodes[&tail_nid].span;
            (sp.start, sp.end)
        };

        // Both short tail (rem_len = 3 <= 8) and long tail (rem_len = 12 > 8) must agree.
        assert_eq!(run_case(1), (10, 25));
        assert_eq!(run_case(10), (10, 25));
        assert_eq!(run_case(1), run_case(10));
    }
}
