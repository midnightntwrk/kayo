#![forbid(unsafe_code)]
//! Normative `?` propagation targets and the abrupt-completion table.
//!
//! Every expression position belongs to exactly one [`Boundary`]. A `?` that fails completes the
//! innermost boundary abruptly according to [`absorb`]; boundaries without a [`PropTarget`] refuse
//! `?` statically with `try-without-target`.
//!
//! Lambda and fold callback bodies are not boundaries: core inlines them into a `ListFold` step, so
//! a failing `?` there completes the enclosing boundary. The typechecker additionally requires the
//! callback's own result to be the matching `Option` or `Result`.

use super::ast::{
    ElseItem, Expr, LawBody, LawDecl, MachineItem, Program, RuleDecl, StateExpr, TopItem,
    WhereClause, for_each_expr_child,
};
use super::span::{LangError, Span};

/// Where a failing `?` transfers control.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PropTarget {
    /// The enclosing `fn` returns the `None`/`Err` residual.
    FnReturn,
    /// The enclosing `query` returns the `None`/`Err` residual.
    QueryReturn,
    /// The enclosing machine rule does not fire (rollback-owned step).
    RuleStep,
}

/// Syntactic region that owns `?` propagation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Boundary {
    /// `fn` body.
    Fn,
    /// `query` body.
    Query,
    /// Machine rule `where` clauses, diffs, return expression and target state.
    Rule,
    /// `test` block body.
    Test,
    /// `law` body.
    Law,
    /// `fn` contract (`requires` / `#[decreases]`).
    Contract,
    /// `const` initializer.
    Const,
    /// `Machine::run(..) handle { .. }` arm argument.
    HandleArm,
    /// `refinement` `map = expr;` state abstraction.
    RefinementMap,
}

/// Outcome of a failing `?` at a boundary.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Abrupt {
    /// The residual propagates to the caller as the boundary's own result.
    Propagate(PropTarget),
    /// The boundary has no target; the program is refused before evaluation.
    Refused,
}

impl Boundary {
    /// The propagation target of this boundary, if any.
    #[must_use]
    pub const fn target(self) -> Option<PropTarget> {
        match self {
            Self::Fn => Some(PropTarget::FnReturn),
            Self::Query => Some(PropTarget::QueryReturn),
            Self::Rule => Some(PropTarget::RuleStep),
            Self::Test
            | Self::Law
            | Self::Contract
            | Self::Const
            | Self::HandleArm
            | Self::RefinementMap => None,
        }
    }

    /// Human-readable boundary name used in refusal messages.
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::Fn => "function body",
            Self::Query => "query body",
            Self::Rule => "machine rule",
            Self::Test => "test",
            Self::Law => "law",
            Self::Contract => "contract",
            Self::Const => "const initializer",
            Self::HandleArm => "handle arm",
            Self::RefinementMap => "refinement map",
        }
    }
}

/// The abrupt-completion table: what a failing `?` does at `boundary`.
#[must_use]
pub const fn absorb(boundary: Boundary) -> Abrupt {
    match boundary.target() {
        Some(t) => Abrupt::Propagate(t),
        None => Abrupt::Refused,
    }
}

/// Refuse every `?` whose innermost boundary has no propagation target.
///
/// # Errors
///
/// Returns `try-without-target` at the first offending `?`.
pub fn check_program(program: &Program) -> Result<(), LangError> {
    for item in &program.items {
        match item {
            TopItem::Fn(f) => {
                for c in f.requires.iter().chain(&f.decreases) {
                    check_expr(c, Boundary::Contract)?;
                }
                check_expr(&f.body, Boundary::Fn)?;
            }
            TopItem::Query(q) => check_expr(&q.body, Boundary::Query)?,
            TopItem::Const { value, .. } => check_expr(value, Boundary::Const)?,
            TopItem::Law(l) => check_law(l)?,
            TopItem::Effect(h) | TopItem::Abi(h) => {
                for l in &h.laws {
                    check_law(l)?;
                }
            }
            TopItem::LawGroup(g) => {
                for l in &g.laws {
                    check_law(l)?;
                }
            }
            TopItem::Refinement(r) => {
                if let Some(map) = &r.map_expr {
                    check_expr(map, Boundary::RefinementMap)?;
                }
            }
            TopItem::Machine(m) => {
                for mi in &m.items {
                    if let MachineItem::Rule(r) = mi {
                        check_rule(r)?;
                    }
                }
            }
            TopItem::Import { .. }
            | TopItem::Struct(_)
            | TopItem::Enum(_)
            | TopItem::TapesGroup { .. }
            | TopItem::TokensGroup { .. }
            | TopItem::Mapping(_)
            | TopItem::Grammar(_)
            | TopItem::UseLawGroup(_)
            | TopItem::Relation(_) => {}
        }
    }
    for t in &program.tests {
        for hb in &t.hook_binds {
            for e in hb.args.iter().chain([&hb.result]) {
                check_expr(e, Boundary::Test)?;
            }
        }
        check_expr(&t.body, Boundary::Test)?;
    }
    Ok(())
}

fn check_law(l: &LawDecl) -> Result<(), LangError> {
    match &l.body {
        LawBody::Expr(e)
        | LawBody::ForallVal { body: e, .. }
        | LawBody::Steps { body: e, .. }
        | LawBody::Runs { body: e, .. } => check_expr(e, Boundary::Law),
    }
}

fn check_rule(r: &RuleDecl) -> Result<(), LangError> {
    let b = Boundary::Rule;
    for wc in &r.where_clauses {
        match wc {
            WhereClause::Requires(e, _) | WhereClause::Let(_, e, _) | WhereClause::Emit(e, _) => {
                check_expr(e, b)?;
            }
            WhereClause::RequiresElse(e, arm, _) | WhereClause::LetElse(_, e, arm, _) => {
                check_expr(e, b)?;
                for item in &arm.items {
                    match item {
                        ElseItem::Let(_, x, _) | ElseItem::Emit(x, _) | ElseItem::Update(_, x, _) => {
                            check_expr(x, b)?;
                        }
                        ElseItem::Goto(st, _) => check_state(st, b)?,
                    }
                }
            }
        }
    }
    for d in &r.diffs {
        if let Some(e) = &d.after {
            check_expr(e, b)?;
        }
    }
    if let Some(e) = &r.ret_expr {
        check_expr(e, b)?;
    }
    if let Some(st) = &r.state_trans {
        check_state(&st.to, b)?;
    }
    Ok(())
}

fn check_state(se: &StateExpr, b: Boundary) -> Result<(), LangError> {
    match se {
        StateExpr::Unit(_) => Ok(()),
        StateExpr::Tuple(_, es) => es.iter().try_for_each(|e| check_expr(e, b)),
        StateExpr::Struct(_, fs) => fs.iter().try_for_each(|(_, e)| check_expr(e, b)),
        StateExpr::If {
            cond,
            then_st,
            else_st,
        } => {
            check_expr(cond, b)?;
            check_state(then_st, b)?;
            check_state(else_st, b)
        }
        StateExpr::Match { scrutinee, arms } => {
            check_expr(scrutinee, b)?;
            arms.iter().try_for_each(|(_, st)| check_state(st, b))
        }
    }
}

fn refuse(sp: Span, b: Boundary) -> LangError {
    LangError::refusal(
        "try-without-target",
        sp,
        format!(
            "`?` inside a {} has no propagation target (match on the value instead)",
            b.label()
        ),
    )
}

/// Check `e` whose innermost enclosing boundary is `b`.
///
/// # Errors
///
/// Returns `try-without-target` at the first `?` without a propagation target.
pub fn check_expr(e: &Expr, b: Boundary) -> Result<(), LangError> {
    match e {
        Expr::Try(x, sp) => {
            if matches!(absorb(b), Abrupt::Refused) {
                return Err(refuse(*sp, b));
            }
            check_expr(x, b)
        }
        Expr::MachineRun {
            fields,
            handle_arms,
            hook_binds,
            ..
        } => {
            for (_, v) in fields {
                check_expr(v, b)?;
            }
            for arm in handle_arms {
                check_expr(&arm.arg, Boundary::HandleArm)?;
            }
            for hb in hook_binds {
                for a in &hb.args {
                    check_expr(a, b)?;
                }
                check_expr(&hb.result, b)?;
            }
            Ok(())
        }
        _ => {
            let mut res = Ok(());
            for_each_expr_child(e, &mut |child| {
                if res.is_ok() {
                    res = check_expr(child, b);
                }
            });
            res
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Abrupt, Boundary, PropTarget, absorb};
    use crate::lang::elaborate_spec;

    fn refused_code(src: &str) -> Option<&'static str> {
        elaborate_spec(src).err().and_then(|e| e.refusal_code())
    }

    #[test]
    fn table_targets() {
        assert_eq!(absorb(Boundary::Fn), Abrupt::Propagate(PropTarget::FnReturn));
        assert_eq!(absorb(Boundary::Query), Abrupt::Propagate(PropTarget::QueryReturn));
        assert_eq!(absorb(Boundary::Rule), Abrupt::Propagate(PropTarget::RuleStep));
        for b in [
            Boundary::Test,
            Boundary::Law,
            Boundary::Contract,
            Boundary::Const,
            Boundary::HandleArm,
            Boundary::RefinementMap,
        ] {
            assert_eq!(absorb(b), Abrupt::Refused);
        }
    }

    #[test]
    fn try_in_closure_refused() {
        for src in [
            "fn f(xs: List<Option<Int>>) -> Option<List<Int>> { Option::Some(List::map(xs, |x| x? + 1)) }",
            "fn f(xs: List<Option<Int>>) -> Option<List<Option<Int>>> { Option::Some(List::filter(xs, |x| x? > 0)) }",
            "fn f(xs: List<Int>, o: Option<Int>) -> Option<Result<Int, Str>> { Option::Some(List::fold(xs, Result::Ok(0), |acc, x| Result::Ok(o? + x))) }",
        ] {
            assert_eq!(refused_code(src), Some("try-without-target"), "{src}");
        }
    }

    #[test]
    fn try_in_closure_returning_matching_carrier_accepted() {
        let src = "fn f(xs: List<Int>) -> Result<Int, Str> { List::fold(xs, Result::Ok(0), |acc, x| { let a = acc?; Result::Ok(a + x) }) }";
        assert_eq!(elaborate_spec(src).err(), None);
    }

    #[test]
    fn try_in_closure_inside_test_refused() {
        let src = "test t { List::fold([1], Option::Some(0), |acc, x| Option::Some(acc? + x)) == Option::Some(1) }";
        assert_eq!(refused_code(src), Some("try-without-target"));
    }

    #[test]
    fn try_in_contract_refused() {
        let src = "fn f(x: Option<Int>) -> Option<Int> requires x? > 0 { x }";
        assert_eq!(refused_code(src), Some("try-without-target"));
    }

    #[test]
    fn try_in_const_refused() {
        let src = "const K: Int = Option::Some(1)?;";
        assert_eq!(refused_code(src), Some("try-without-target"));
    }

    #[test]
    fn try_in_law_refused() {
        let src = "law l: Option::Some(1)? == 1;";
        assert_eq!(refused_code(src), Some("try-without-target"));
    }

    #[test]
    fn try_in_fn_body_accepted() {
        let src = "fn f(x: Option<Int>) -> Option<Int> { Option::Some(x? + 1) }";
        assert_ne!(refused_code(src), Some("try-without-target"));
    }

    #[test]
    fn try_in_test_hook_bind_refused() {
        for bind in ["H::op(Option::Some(1)?) => 1", "H::op(1) => Option::Some(1)?"] {
            let src = format!(
                "effect H {{ fn op(x: Int) -> Int; }} test t with {{ {bind} }} {{ 1 == 1 }}"
            );
            assert_eq!(refused_code(&src), Some("try-without-target"), "{src}");
        }
        let src = "effect H { fn op(x: Int) -> Int; } test t with { H::op(1) => 1 } { 1 == 1 }";
        assert_eq!(elaborate_spec(src).err(), None);
    }
}
