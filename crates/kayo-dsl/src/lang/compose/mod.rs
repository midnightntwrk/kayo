#![forbid(unsafe_code)]
//! Stateful multi-machine `compose` checker & Stage-0 elaborator, type-level `linear`/`affine`
//! static checker, finite-state typestate dataflow analysis, and Futhark-style SOAC desugaring.

mod linearity;
mod lower;
mod lower_expr;
mod rewrite;
mod soac;
mod synth;
mod typestate;

pub(crate) use linearity::{
    check_body_linearity, check_fn_linearity, check_machine_linearity, collect_pat_binders,
    data_linearities,
};
pub use linearity::{compute_struct_linearities, type_linearity};
pub use rewrite::rewrite_test_compose_inits;
pub(crate) use rewrite::rewrite_with_decls;
pub use soac::desugar_expr;
pub use synth::seal_compose;
pub(crate) use synth::state_pat_to_pat;

use crate::lang::ast::{
    ComposeStepDecl, ComposeStmt, EnumDecl, Expr, FnDecl, Linearity, Pat, RuleDecl, StructDecl,
    TypeExpr, WhereClause,
};
use crate::lang::core_ir::{CoreMachine, CoreTape};
use std::collections::{BTreeMap, BTreeSet};

/// Resolved representation of a `compose` declaration kept so child `compose ... refines Base`
/// declarations can inherit and override `tapes` / `step` / `run`.
#[derive(Debug, Clone)]
pub struct SealedCompose {
    /// Composition name.
    pub name: String,
    /// Allowed hook namespaces.
    pub hooks: Vec<String>,
    /// Optional `emits` event type.
    pub emits: Option<TypeExpr>,
    /// Sealed tapes (before `M -> M__Inst` / `Pool<M> -> Pool__M` rewriting).
    pub raw_tapes: Vec<CoreTape>,
    /// Named `step` declarations.
    pub steps: Vec<ComposeStepDecl>,
    /// Optional finite `run { ... }` lifecycle body.
    pub run_body: Option<Vec<ComposeStmt>>,
    event_dispatch: BTreeMap<String, (String, String)>,
}

/// Classification of a tape inside `compose { tapes { ... } }`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum TapeKind {
    Plain(TypeExpr),
    Event(TypeExpr),
    SubMachine(String),
    MapSubMachine(TypeExpr, String),
    PoolSubMachine(String),
}

/// Shared synthesis cache across a `check_and_elaborate` pass.
pub struct ComposeContext<'a> {
    /// Synthesized & user structs.
    pub structs: &'a mut Vec<StructDecl>,
    /// Synthesized & user enums.
    pub enums: &'a mut Vec<EnumDecl>,
    /// Synthesized & user functions.
    pub fns: &'a mut Vec<FnDecl>,
    /// Already sealed machines (including previously elaborated `compose` blocks).
    pub machines: &'a BTreeMap<String, CoreMachine>,
    /// Previously sealed `compose` blocks (for `compose Child refines Base`).
    pub composes: &'a BTreeMap<String, SealedCompose>,
    /// Tape groups (`tapes Group { ... }`).
    pub tape_groups: &'a BTreeMap<String, Vec<CoreTape>>,
    /// Struct linearity map (`StructName -> Linearity`).
    pub struct_linearity: &'a BTreeMap<String, Linearity>,
    pub(crate) decls: &'a crate::lang::usefulness::PatternDecls<'a>,
    /// Machines whose `M__Inst` / `M__State` / helper functions have been synthesized.
    pub synthesized_machines: &'a mut BTreeSet<String>,
    /// Machines whose `Pool__M` struct + helpers have been synthesized.
    pub synthesized_pools: &'a mut BTreeSet<String>,
    /// Fresh variable counter.
    pub fresh_counter: &'a mut usize,
}

impl ComposeContext<'_> {
    pub(super) fn fresh(&mut self, prefix: &str) -> String {
        let id = *self.fresh_counter;
        *self.fresh_counter += 1;
        format!("__{prefix}_{id}")
    }
}

/// Returns `true` if a machine rule has a `requires` guard, refutable tape pattern, or `?` inside
/// its `where` block (meaning calling it by name returns `Option<T>` instead of `T`).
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
        _ => false,
    }
}

fn expr_contains_try(e: &Expr) -> bool {
    match e {
        Expr::Try(_, _) => true,
        Expr::Tuple(a, b, _) | Expr::Binary { lhs: a, rhs: b, .. } | Expr::ListCons { head: a, tail: b, .. } => {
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
        Expr::If { cond, then_br, else_br, .. } => {
            expr_contains_try(cond) || expr_contains_try(then_br) || expr_contains_try(else_br)
        }
        Expr::Match { scrutinee, arms, .. } => {
            expr_contains_try(scrutinee) || arms.iter().any(|(_, b)| expr_contains_try(b))
        }
        Expr::Call { args, .. } | Expr::List(args, _) | Expr::QualCall { args: Some(args), .. } => {
            args.iter().any(expr_contains_try)
        }
        Expr::MethodCall { base, args, .. } => {
            expr_contains_try(base) || args.iter().any(expr_contains_try)
        }
        Expr::CtorStruct { fields, .. } | Expr::StructLit { fields, .. } => {
            fields.iter().any(|(_, v)| expr_contains_try(v))
        }
        _ => false,
    }
}
