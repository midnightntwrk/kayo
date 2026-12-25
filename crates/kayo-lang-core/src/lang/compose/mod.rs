#![forbid(unsafe_code)]
//! Hierarchical pure `machine` sub-machine & one-shot `effect` lowering, type-level
//! `linear`/`affine` static checker, finite-state typestate checking, and Futhark-style SOAC
//! desugaring.

mod instances;
mod linearity;
mod rewrite;

mod synth;
#[doc(hidden)]
pub use synth::specialization_name;

mod typestate;

pub(crate) use instances::bounded::specialize_bounded;
pub(crate) use instances::{Held, InstanceArgs, InstanceScope, Templates};
pub(crate) use linearity::{
    check_body_linearity, check_fn_linearity, check_machine_instances, check_machine_linearity, check_pool_members,
    check_test_linearity, data_linearities, in_instance,
};
pub use linearity::{compute_struct_linearities, type_linearity};
pub(crate) use rewrite::{operates_on_machines, rewrite_submachine_inits};

pub(crate) use synth::{ensure_machine_synthesized, ensure_pool_synthesized};
pub(crate) use typestate::{call_targets, elaborate_hierarchical_machine};

use crate::lang::ast::{
    BitField, ElseItem, EnumDecl, Expr, FieldPat, FnDecl, HookDecl, Pat, RuleDecl, StateExpr,
    StatePat, StructDecl, TypeExpr, WhereClause, expr_any,
};
use crate::lang::core_ir::CoreOrigins;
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
    /// ⊤: a value the typestate pass does not track. It may hold a sub-machine instance in any
    /// state, so joining it with a sub-machine abstraction widens that abstraction to all states.
    Unknown,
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
    /// Effect row (`[Eff, ...]`) of the machine being elaborated. Every effect a sub-machine call
    /// can still perform after its `handle` bindings must belong to this row.
    pub parent_hooks: &'a BTreeSet<String>,
    /// Transitive effect summary of every user `fn` (see [`fn_effect_summaries`]).
    pub fn_effects: &'a BTreeMap<String, BTreeSet<String>>,
    /// What each synthesized function stands for.
    pub origins: &'a mut CoreOrigins,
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
    /// Arguments of the instance being elaborated, whose expressions have the types of its
    /// template.
    pub own_args: InstanceArgs,
}

/// Name of the synthesized state enum of sub-machine `mname`: `{mname}__State`.
///
/// Every machine owns its state enum; `machines` is accepted for call-site stability.
pub(crate) fn state_enum_name(mname: &str, _machines: &BTreeMap<String, CoreMachine>) -> String {
    format!("{mname}{STATE_ENUM_SUFFIX}")
}

const STATE_ENUM_SUFFIX: &str = "__State";

/// Inverse of [`state_enum_name`].
pub(super) fn machine_of_state_enum(name: &str) -> Option<&str> {
    name.strip_suffix(STATE_ENUM_SUFFIX)
}

/// Effects each `fn` performs directly or through any `fn` it calls, closed over the call graph
/// (so every function of a recursive SCC shares the SCC's summary).
pub(crate) fn fn_effect_summaries<'f>(
    fns: impl IntoIterator<Item = &'f FnDecl>,
    effects: &BTreeSet<&str>,
) -> BTreeMap<String, BTreeSet<String>> {
    fn scan(
        e: &Expr,
        effects: &BTreeSet<&str>,
        direct: &mut BTreeSet<String>,
        calls: &mut BTreeSet<String>,
    ) {
        match e {
            Expr::QualCall { ns, .. } if effects.contains(ns.as_str()) => {
                direct.insert(ns.clone());
            }
            Expr::Call { callee, .. } => {
                calls.insert(callee.clone());
            }
            _ => {}
        }
        crate::lang::ast::for_each_expr_child(e, &mut |c| scan(c, effects, direct, calls));
    }
    let mut summary: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut graph: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for f in fns {
        let (mut direct, mut calls) = (BTreeSet::new(), BTreeSet::new());
        for e in f.requires.iter().chain(&f.decreases).chain([&f.body]) {
            scan(e, effects, &mut direct, &mut calls);
        }
        summary.insert(f.name.clone(), direct);
        graph.insert(f.name.clone(), calls);
    }
    loop {
        let mut changed = false;
        for (f, callees) in &graph {
            let inherited: BTreeSet<String> = callees
                .iter()
                .filter_map(|c| summary.get(c))
                .flatten()
                .cloned()
                .collect();
            if let Some(own) = summary.get_mut(f) {
                let before = own.len();
                own.extend(inherited);
                changed |= own.len() != before;
            }
        }
        if !changed {
            break summary;
        }
    }
}

/// Refuse a call inside effect-handled code to a `fn` that (transitively) performs one of the
/// `handled` effects: the handler cannot intercept effects performed inside another function.
pub(crate) fn check_effects_stay_handled(
    rule: &RuleDecl,
    handled: &BTreeSet<&str>,
    fn_effects: &BTreeMap<String, BTreeSet<String>>,
    span: crate::lang::span::Span,
) -> Result<(), crate::lang::span::LangError> {
    let escaping = std::cell::RefCell::new(None);
    rule_any_expr(rule, &|e| {
        if let Expr::Call { callee, .. } = e
            && let Some(eff) = fn_effects
                .get(callee)
                .and_then(|effs| effs.iter().find(|x| handled.contains(x.as_str())))
        {
            *escaping.borrow_mut() = Some((callee.clone(), eff.clone()));
            return true;
        }
        false
    });
    match escaping.into_inner() {
        Some((callee, eff)) => Err(crate::lang::span::LangError::refusal(
            "effect-escapes-handler",
            span,
            format!(
                "rule `{}` calls `{callee}`, which performs effect `{eff}` outside the `handle` that intercepts it",
                rule.name
            ),
        )),
        None => Ok(()),
    }
}

impl SubmachineContext<'_> {
    pub(super) fn fresh(&mut self, prefix: &str) -> String {
        let id = *self.fresh_counter;
        *self.fresh_counter += 1;
        format!("__{prefix}_{id}")
    }
}

/// `true` when `pred` holds at some subexpression a rule evaluates: every `where` clause and
/// else-arm item, every tape-diff right-hand side, the return expression, and every payload,
/// condition and scrutinee of the target state.
pub(crate) fn rule_any_expr(r: &RuleDecl, pred: &dyn Fn(&Expr) -> bool) -> bool {
    let any = |e: &Expr| expr_any(e, pred);
    r.where_clauses.iter().any(|wc| match wc {
        WhereClause::Requires(e, _) | WhereClause::Let(_, e, _) | WhereClause::Emit(e, _) => any(e),
        WhereClause::RequiresElse(e, arm, _) | WhereClause::LetElse(_, e, arm, _) => {
            any(e)
                || arm.items.iter().any(|item| match item {
                    ElseItem::Let(_, x, _) | ElseItem::Emit(x, _) | ElseItem::Update(_, x, _) => {
                        any(x)
                    }
                    ElseItem::Goto(st, _) => state_expr_any(st, &any),
                })
        }
    }) || r.diffs.iter().filter_map(|d| d.after.as_ref()).any(any)
        || r.ret_expr.as_ref().is_some_and(any)
        || r.state_trans
            .as_ref()
            .is_some_and(|st| state_expr_any(&st.to, &any))
}

/// `true` when `check` holds for a payload, condition or scrutinee of `se`.
pub(crate) fn state_expr_any(se: &StateExpr, check: &dyn Fn(&Expr) -> bool) -> bool {
    match se {
        StateExpr::Unit(_) => false,
        StateExpr::Tuple(_, es) => es.iter().any(check),
        StateExpr::Struct(_, fs) => fs.iter().any(|(_, e)| check(e)),
        StateExpr::If {
            cond,
            then_st,
            else_st,
        } => check(cond) || state_expr_any(then_st, check) || state_expr_any(else_st, check),
        StateExpr::Match { scrutinee, arms } => {
            check(scrutinee) || arms.iter().any(|(_, st)| state_expr_any(st, check))
        }
    }
}

/// Binders of a rule's `From` state pattern, which share one pattern group with its tape-diff
/// patterns: `None` when the state pattern itself repeats a binder.
pub(super) fn state_pat_binders(sp: &StatePat) -> Option<BTreeSet<String>> {
    let mut seen = BTreeSet::new();
    let linear = match sp {
        StatePat::Unit(_) => true,
        StatePat::Tuple(_, ps) => ps.iter().all(|p| pat_vars_linear(p, &mut seen)),
        StatePat::Struct(_, fps) => fps.iter().all(|f| match f {
            FieldPat::Named(_, sub) => pat_vars_linear(sub, &mut seen),
            FieldPat::Shorthand(n) => seen.insert(n.clone()),
            FieldPat::Rest => true,
        }),
    };
    linear.then_some(seen)
}

/// The single guardedness oracle: `true` if a machine rule can fail without firing, i.e. it has a
/// `requires` guard (with or without an else twin), a refutable tape or state pattern, a binder
/// repeated across its head patterns (`Pat::EqVar`), a refutable `let`, or a `?` anywhere it
/// evaluates. Calling such a rule by name returns `Option<...>`.
#[must_use]
pub fn rule_is_guarded(r: &RuleDecl) -> bool {
    rule_can_fail(r, true)
}

/// `true` if on some input neither the rule nor any of its else twins fires: like
/// [`rule_is_guarded`], except that a `requires … else` / `let … else` clause hands its failure to
/// the twin instead of skipping the step. A rule that may skip cannot own its inputs.
pub(crate) fn rule_may_skip(r: &RuleDecl) -> bool {
    rule_can_fail(r, false)
}

fn rule_can_fail(r: &RuleDecl, else_clauses_guard: bool) -> bool {
    if r.where_clauses.iter().any(|wc| {
        matches!(wc, WhereClause::Requires(..))
            || (else_clauses_guard
                && matches!(wc, WhereClause::RequiresElse(..) | WhereClause::LetElse(..)))
            || matches!(wc, WhereClause::Let(p, _, _) if !pat_is_irrefutable(p))
    }) {
        return true;
    }
    let mut seen_head_vars = match &r.state_trans {
        Some(st) => {
            if !state_pat_payload_is_irrefutable(&st.from) {
                return true;
            }
            let Some(binders) = state_pat_binders(&st.from) else {
                return true;
            };
            binders
        }
        None => BTreeSet::new(),
    };
    for d in &r.diffs {
        if !matches!(d.pat, Pat::Var(_, _) | Pat::Wild(_)) {
            return true;
        }
        if !pat_vars_linear(&d.pat, &mut seen_head_vars) {
            return true;
        }
    }
    rule_any_expr(r, &|x| matches!(x, Expr::Try(..)))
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

pub(crate) fn state_pat_payload_is_irrefutable(sp: &StatePat) -> bool {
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
