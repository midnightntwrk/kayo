#![forbid(unsafe_code)]
//! Hierarchical pure `machine` sub-machine & one-shot `effect` lowering, type-level
//! `linear`/`affine` static checker, finite-state typestate checking, and Futhark-style SOAC
//! desugaring.

mod linearity;
mod rewrite;

mod synth;
#[doc(hidden)]
pub use synth::specialization_name;

mod typestate;

pub(crate) use linearity::{
    check_body_linearity, check_fn_linearity, check_machine_linearity, check_test_linearity,
    data_linearities,
};
pub use linearity::{compute_struct_linearities, type_linearity};
pub(crate) use rewrite::rewrite_submachine_inits;

pub(crate) use typestate::elaborate_hierarchical_machine;

use crate::lang::ast::{
    BitField, EnumDecl, Expr, FieldPat, FnDecl, HookDecl, Pat, RuleDecl, StatePat, StructDecl,
    TypeExpr, WhereClause,
};
use crate::lang::stage::StageMachine as CoreMachine;
use std::collections::{BTreeMap, BTreeSet};

/// Classification of a tape or local variable inside a hierarchical `machine`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum TapeKind {
    Plain(TypeExpr),
    SubMachine(String),
    MapSubMachine(TypeExpr, String),
    PoolSubMachine(String),
    /// `Option<SubMachine>` returned by guarded sub-machine rules or `Map::get` on `Map<K, M>`.
    OptSubMachine(String),
    /// `(SubMachine, R)` or nested tuple containing sub-machines / plain values.
    Tuple(Vec<Self>),
    /// `Option<Tuple(...)>` (e.g. guarded rule returning `Option<(Vault, TransferAsset)>`).
    OptTuple(Vec<Self>),
}

/// Shared synthesis context across `check_and_elaborate` when sealing hierarchical `machine`s.
pub(crate) struct SubmachineContext<'a> {
    /// Synthesized & user structs.
    pub structs: &'a mut Vec<StructDecl>,
    /// Synthesized & user enums.
    pub enums: &'a mut Vec<EnumDecl>,
    /// Synthesized & user functions.
    pub fns: &'a mut Vec<FnDecl>,
    /// Already sealed machines available as sub-machines or effect handlers.
    pub machines: &'a BTreeMap<String, CoreMachine>,
    /// Declared one-shot `effect` interfaces (`Name -> EffectDecl`).
    pub effects: &'a BTreeMap<String, HookDecl>,
    /// Machines whose `M__Inst` / `M__State` / pure rule helpers have been synthesized.
    pub synthesized_machines: &'a mut BTreeSet<String>,
    /// Machines whose `Pool__M` struct + helpers have been synthesized.
    pub synthesized_pools: &'a mut BTreeSet<String>,
    /// `(sub_machine, rule, [(eff, handler_machine)])` effect-handled specializations synthesized.
    pub synthesized_handlers: &'a mut BTreeSet<String>,
    /// Fresh variable counter.
    pub fresh_counter: &'a mut usize,
    /// Checked types of the source expressions.
    pub types: &'a crate::lang::typed_ir::TypeTable,
}

impl SubmachineContext<'_> {
    pub(super) fn fresh(&mut self, prefix: &str) -> String {
        let id = *self.fresh_counter;
        *self.fresh_counter += 1;
        format!("__{prefix}_{id}")
    }
}

/// Returns `true` if a machine rule has a `requires` guard, refutable tape/state pattern,
/// non-linear repeated pattern variable (`Pat::EqVar`), or `?` inside its `where` block
/// (meaning calling it by name returns `Option<...>`).
#[must_use]
pub fn rule_is_guarded(r: &RuleDecl) -> bool {
    if r.where_clauses
        .iter()
        .any(|wc| {
            matches!(
                wc,
                WhereClause::Requires(..) | WhereClause::RequiresElse(..) | WhereClause::LetElse(..)
            )
        })
    {
        return true;
    }
    let mut seen_diff_vars = BTreeSet::new();
    for d in &r.diffs {
        if !matches!(d.pat, Pat::Var(_, _) | Pat::Wild(_)) {
            return true;
        }
        if !pat_vars_linear(&d.pat, &mut seen_diff_vars) {
            return true;
        }
    }
    if let Some(st) = &r.state_trans
        && !state_pat_payload_is_irrefutable(&st.from)
    {
        return true;
    }
    for wc in &r.where_clauses {
        match wc {
            WhereClause::Let(p, e, _) if !pat_is_irrefutable(p) || expr_contains_try(e) => {
                return true;
            }
            WhereClause::Emit(e, _) if expr_contains_try(e) => {
                return true;
            }
            WhereClause::Requires(..)
            | WhereClause::Let(..)
            | WhereClause::Emit(..)
            | WhereClause::RequiresElse(..)
            | WhereClause::LetElse(..) => {}
        }
    }
    false
}

/// Returns `true` if `p` introduces no repeated variable names (including against `seen`).
pub(super) fn pat_vars_linear(p: &Pat, seen: &mut BTreeSet<String>) -> bool {
    match p {
        Pat::Wild(_)
        | Pat::Int(..)
        | Pat::BigInt(..)
        | Pat::Float(..)
        | Pat::Bool(..)
        | Pat::Str(..)
        | Pat::None(_)
        | Pat::ListEmpty(_) => true,
        Pat::Var(n, _) => seen.insert(n.clone()),
        Pat::At(n, inner, _) => seen.insert(n.clone()) && pat_vars_linear(inner, seen),
        Pat::Tuple(a, b, _, _) => pat_vars_linear(a, seen) && pat_vars_linear(b, seen),
        Pat::TupleList(ps, _) | Pat::Ctor { args: ps, .. } => {
            ps.iter().all(|sub| pat_vars_linear(sub, seen))
        }
        Pat::Some(sub, _)
        | Pat::Ok(sub, _)
        | Pat::Err(sub, _)
        | Pat::Neg(sub, _)
        | Pat::ListSingle(sub, _) => pat_vars_linear(sub, seen),
        Pat::ListCons { head, tail, .. } => {
            pat_vars_linear(head, seen) && pat_vars_linear(tail, seen)
        }
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
            fields.iter().all(|f| match f {
                FieldPat::Named(_, sub) => pat_vars_linear(sub, seen),
                FieldPat::Shorthand(n) => seen.insert(n.clone()),
                FieldPat::Rest => true,
            })
        }
        Pat::Bits(bs, _) => bs.iter().all(|b| match b {
            BitField::Var { name, .. } => seen.insert(name.clone()),
            BitField::Lit { .. } => true,
        }),
        Pat::Or(a, b, _) => {
            let mut left = seen.clone();
            let mut right = seen.clone();
            let ok = pat_vars_linear(a, &mut left) && pat_vars_linear(b, &mut right);
            seen.extend(left);
            ok
        }
    }
}

pub(super) fn state_pat_payload_is_irrefutable(sp: &StatePat) -> bool {
    let mut seen = BTreeSet::new();
    match sp {
        StatePat::Unit(_) => true,
        StatePat::Tuple(_, ps) => ps
            .iter()
            .all(|p| pat_is_irrefutable_structurally(p) && pat_vars_linear(p, &mut seen)),
        StatePat::Struct(_, fps) => fps.iter().all(|f| match f {
            FieldPat::Named(_, sub) => {
                pat_is_irrefutable_structurally(sub) && pat_vars_linear(sub, &mut seen)
            }
            FieldPat::Shorthand(n) => seen.insert(n.clone()),
            FieldPat::Rest => true,
        }),
    }
}

fn pat_is_irrefutable_structurally(p: &Pat) -> bool {
    match p {
        Pat::Wild(_) | Pat::Var(_, _) => true,
        Pat::Tuple(a, b, _, _) => {
            pat_is_irrefutable_structurally(a) && pat_is_irrefutable_structurally(b)
        }
        Pat::TupleList(ps, _) => ps.iter().all(pat_is_irrefutable_structurally),
        Pat::At(_, inner, _) => pat_is_irrefutable_structurally(inner),
        Pat::Struct { fields, .. } => fields.iter().all(|f| match f {
            FieldPat::Named(_, sub) => pat_is_irrefutable_structurally(sub),
            FieldPat::Shorthand(_) | FieldPat::Rest => true,
        }),
        _ => false,
    }
}

pub(super) fn pat_is_irrefutable(p: &Pat) -> bool {
    pat_is_irrefutable_structurally(p) && pat_vars_linear(p, &mut BTreeSet::new())
}

fn expr_contains_try(e: &Expr) -> bool {
    match e {
        Expr::Try(_, _) => true,
        Expr::Tuple(a, b, _, _)
        | Expr::Binary { lhs: a, rhs: b, .. }
        | Expr::ListCons {
            head: a, tail: b, ..
        } => expr_contains_try(a) || expr_contains_try(b),
        Expr::Unary { expr: x, .. }
        | Expr::Some(x, _)
        | Expr::Ok(x, _)
        | Expr::Err(x, _)
        | Expr::Field { base: x, .. }
        | Expr::IsPat { expr: x, .. }
        | Expr::Discard(x, _) => expr_contains_try(x),
        Expr::Let { value, body, .. } => expr_contains_try(value) || expr_contains_try(body),
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => expr_contains_try(cond) || expr_contains_try(then_br) || expr_contains_try(else_br),
        Expr::Match {
            scrutinee, arms, ..
        } => expr_contains_try(scrutinee) || arms.iter().any(|(_, b)| expr_contains_try(b)),
        Expr::Call { args, .. }
        | Expr::List(args, _)
        | Expr::QualCall {
            args: Some(args), ..
        } => args.iter().any(expr_contains_try),
        Expr::MethodCall { base, args, .. } => {
            expr_contains_try(base) || args.iter().any(expr_contains_try)
        }
        Expr::HandleEffect { expr, handlers, .. } => {
            expr_contains_try(expr) || handlers.iter().any(|(_, h)| expr_contains_try(h))
        }
        Expr::CtorStruct { fields, .. } | Expr::StructLit { fields, .. } => {
            fields.iter().any(|(_, v)| expr_contains_try(v))
        }
        _ => false,
    }
}
