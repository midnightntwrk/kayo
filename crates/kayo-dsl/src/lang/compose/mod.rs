#![forbid(unsafe_code)]
//! Hierarchical pure `machine` sub-machine & one-shot `effect` lowering, type-level
//! `linear`/`affine` static checker, finite-state typestate checking, and Futhark-style SOAC
//! desugaring.

mod linearity;
mod rewrite;
mod soac;
mod synth;
mod typestate;

pub(crate) use linearity::{
    check_body_linearity, check_fn_linearity, check_machine_linearity, collect_pat_binders,
    data_linearities,
};
pub use linearity::{compute_struct_linearities, type_linearity};
pub use rewrite::rewrite_submachine_inits;
pub(crate) use rewrite::rewrite_with_decls;
pub use soac::desugar_expr;
pub(crate) use synth::state_pat_to_pat;
pub(crate) use typestate::elaborate_hierarchical_machine;

use crate::lang::ast::{
    EnumDecl, Expr, FnDecl, HookDecl, Pat, RuleDecl, StructDecl, TypeExpr, WhereClause,
};
use crate::lang::core_ir::CoreMachine;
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
}

impl SubmachineContext<'_> {
    pub(super) fn fresh(&mut self, prefix: &str) -> String {
        let id = *self.fresh_counter;
        *self.fresh_counter += 1;
        format!("__{prefix}_{id}")
    }
}

/// Returns `true` if a machine rule has a `requires` guard, refutable tape pattern, or `?` inside
/// its `where` block (meaning calling it by name returns `Option<...>`).
#[must_use]
pub fn rule_is_guarded(r: &RuleDecl) -> bool {
    if r.where_clauses
        .iter()
        .any(|wc| matches!(wc, WhereClause::Requires(_, _)))
    {
        return true;
    }
    if r.diffs
        .iter()
        .any(|d| !matches!(d.pat, Pat::Var(_, _) | Pat::Wild(_)))
    {
        return true;
    }
    for wc in &r.where_clauses {
        if let WhereClause::Let(p, e, _) = wc
            && (!pat_is_irrefutable(p) || expr_contains_try(e))
        {
            return true;
        }
    }
    false
}

pub(super) fn pat_is_irrefutable(p: &Pat) -> bool {
    match p {
        Pat::Wild(_) | Pat::Var(_, _) => true,
        Pat::Tuple(a, b, _) => pat_is_irrefutable(a) && pat_is_irrefutable(b),
        Pat::At(_, inner, _) => pat_is_irrefutable(inner),
        Pat::Struct { fields, .. } => fields.iter().all(|f| match f {
            crate::lang::ast::FieldPat::Named(_, sub) => pat_is_irrefutable(sub),
            crate::lang::ast::FieldPat::Shorthand(_) | crate::lang::ast::FieldPat::Rest => true,
        }),
        _ => false,
    }
}

fn expr_contains_try(e: &Expr) -> bool {
    match e {
        Expr::Try(_, _) => true,
        Expr::Tuple(a, b, _)
        | Expr::Binary { lhs: a, rhs: b, .. }
        | Expr::ListCons { head: a, tail: b, .. } => {
            expr_contains_try(a) || expr_contains_try(b)
        }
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
        Expr::Call { args, .. } | Expr::List(args, _) | Expr::QualCall { args: Some(args), .. } => {
            args.iter().any(expr_contains_try)
        }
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
