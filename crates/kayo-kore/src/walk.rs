//! Iterative non-monomorphizing AST walkers using `&mut dyn FnMut`.

use std::ops::ControlFlow;

use crate::ast::{Pattern, Sort};

/// Visits every node of `pattern` in pre-order using an explicit work stack.
///
/// Stops immediately when `visitor` returns [`ControlFlow::Break`].
pub fn visit_pattern(
    pattern: &Pattern,
    visitor: &mut dyn FnMut(&Pattern) -> ControlFlow<()>,
) -> ControlFlow<()> {
    let mut stack = vec![pattern];
    let mut children = Vec::new();
    while let Some(node) = stack.pop() {
        visitor(node)?;
        children.clear();
        node.direct_children(&mut children);
        for &child in children.iter().rev() {
            stack.push(child);
        }
    }
    ControlFlow::Continue(())
}

/// Visits every node of `pattern` in post-order using an explicit work stack.
///
/// Stops immediately when `visitor` returns [`ControlFlow::Break`].
pub fn visit_pattern_post_order(
    pattern: &Pattern,
    visitor: &mut dyn FnMut(&Pattern) -> ControlFlow<()>,
) -> ControlFlow<()> {
    let mut stack = vec![(pattern, false)];
    let mut children = Vec::new();
    while let Some((node, expanded)) = stack.pop() {
        if expanded {
            visitor(node)?;
            continue;
        }
        stack.push((node, true));
        children.clear();
        node.direct_children(&mut children);
        for &child in children.iter().rev() {
            stack.push((child, false));
        }
    }
    ControlFlow::Continue(())
}

/// Visits every node of `sort` in pre-order using an explicit work stack.
///
/// Stops immediately when `visitor` returns [`ControlFlow::Break`].
pub fn visit_sort(
    sort: &Sort,
    visitor: &mut dyn FnMut(&Sort) -> ControlFlow<()>,
) -> ControlFlow<()> {
    let mut stack = vec![sort];
    while let Some(node) = stack.pop() {
        visitor(node)?;
        if let Sort::Actual { args, .. } = node {
            for arg in args.iter().rev() {
                stack.push(arg);
            }
        }
    }
    ControlFlow::Continue(())
}

/// Visits every [`Sort`] annotation carried by nodes in `pattern` (including nested sort arguments).
///
/// Stops immediately when `visitor` returns [`ControlFlow::Break`].
pub fn visit_pattern_sorts(
    pattern: &Pattern,
    visitor: &mut dyn FnMut(&Sort) -> ControlFlow<()>,
) -> ControlFlow<()> {
    visit_pattern(pattern, &mut |node| match node {
        Pattern::StringLiteral(_) => ControlFlow::Continue(()),
        Pattern::ElementVariable { sort, .. }
        | Pattern::SetVariable { sort, .. }
        | Pattern::DomainValue { sort, .. }
        | Pattern::Top { sort }
        | Pattern::Bottom { sort }
        | Pattern::Not { sort, .. }
        | Pattern::And { sort, .. }
        | Pattern::Or { sort, .. }
        | Pattern::Implies { sort, .. }
        | Pattern::Iff { sort, .. }
        | Pattern::Next { sort, .. }
        | Pattern::Rewrites { sort, .. } => visit_sort(sort, visitor),
        Pattern::Application { sort_args, .. }
        | Pattern::LeftAssoc { sort_args, .. }
        | Pattern::RightAssoc { sort_args, .. } => {
            for sort in sort_args {
                visit_sort(sort, visitor)?;
            }
            ControlFlow::Continue(())
        }
        Pattern::Exists { sort, variable, .. } | Pattern::Forall { sort, variable, .. } => {
            visit_sort(sort, visitor)?;
            visit_sort(&variable.sort, visitor)
        }
        Pattern::Mu { variable, .. } | Pattern::Nu { variable, .. } => {
            visit_sort(&variable.sort, visitor)
        }
        Pattern::Ceil {
            operand_sort,
            result_sort,
            ..
        }
        | Pattern::Floor {
            operand_sort,
            result_sort,
            ..
        }
        | Pattern::Equals {
            operand_sort,
            result_sort,
            ..
        }
        | Pattern::In {
            operand_sort,
            result_sort,
            ..
        } => {
            visit_sort(operand_sort, visitor)?;
            visit_sort(result_sort, visitor)
        }
    })
}
