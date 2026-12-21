#![forbid(unsafe_code)]
//! Sibling code-generation backends consuming [`crate::lang::core_ir::CoreProgram`].

pub mod lean;
pub mod native;
pub use kayo_lang_kore as symbolic;
pub mod tooling;

pub use kayo_lang_core::lang::backend_api::{Backend, BackendOutput, EmittedFile};

use crate::lang::core_ir::CoreProgram;
use crate::lang::span::LangError;

/// Runs lightweight dry-run backend refusal checks (Lean, Native, Tooling) without materializing
/// full emitted Lean/Rust source text.
///
/// # Errors
/// Returns [`LangError::Backend`] if any sibling backend would refuse `core` (for example Tier
/// B/C grammars unsupported by Native/Lean, or invalid const evaluation for Lean).
pub fn dry_check_backends(core: &CoreProgram) -> Result<(), LangError> {
    if !core.consts.is_empty() {
        crate::lang::core_eval::check_constants(core).map_err(|detail| LangError::Backend {
            backend: "lean",
            detail,
        })?;
    }
    for g in &core.grammars {
        if g.scanner_machine().is_some() || g.is_data_dependent() {
            return Err(LangError::Backend {
                backend: "native",
                detail: format!(
                    "grammar `{}` requires Tier B/C runtime support unsupported by NativeBackend",
                    g.name
                ),
            });
        }
    }
    check_backend_call_targets(core, "native", true)?;
    check_backend_call_targets(core, "lean", false)?;
    Ok(())
}

/// Checks that every `Expr::Call` target in `core` is supported by `backend` (returning a clean
/// [`LangError::Backend`] instead of letting unsupported operations emit broken target code).
#[expect(clippy::too_many_lines, reason = "exhaustive CalleeTarget check across all CoreProgram bodies")]
pub(crate) fn check_backend_call_targets(
    core: &CoreProgram,
    backend: &'static str,
    allow_unparse_and_cst: bool,
) -> Result<(), LangError> {
    use crate::lang::core_ir::{CalleeTarget, Expr, GrammarOp, LawBody, for_each_child};

    fn walk(
        e: &Expr,
        backend: &'static str,
        allow_unparse_and_cst: bool,
        err: &mut Option<LangError>,
    ) {
        if err.is_some() {
            return;
        }
        if let Expr::Call {
            callee, target, ..
        } = e
        {
            match target {
                CalleeTarget::Fn(_)
                | CalleeTarget::Query(_)
                | CalleeTarget::Law(_)
                | CalleeTarget::Mapping { .. } => {}
                CalleeTarget::Grammar { op, .. } => match op {
                    GrammarOp::Parse
                    | GrammarOp::ParseStr
                    | GrammarOp::Lex
                    | GrammarOp::Highlight => {}
                    GrammarOp::Unparse
                    | GrammarOp::ParseCst
                    | GrammarOp::UnparseCst
                    | GrammarOp::ParseBytes
                    | GrammarOp::UnparseBytes => {
                        if !allow_unparse_and_cst {
                            *err = Some(LangError::Backend {
                                backend,
                                detail: format!(
                                    "grammar operation `{callee}` is unsupported by `{backend}` backend"
                                ),
                            });
                            return;
                        }
                    }
                },
                CalleeTarget::Builtin(op) => {
                    *err = Some(LangError::Backend {
                        backend,
                        detail: format!(
                            "unqualified intrinsic `{callee}` ({op:?}) is unsupported by `{backend}` backend"
                        ),
                    });
                    return;
                }
            }
        }
        for_each_child(e, &mut |child| walk(child, backend, allow_unparse_and_cst, err));
    }

    let mut err = None;
    for c in &core.consts {
        walk(&c.value, backend, allow_unparse_and_cst, &mut err);
    }
    for f in &core.fns {
        walk(&f.body, backend, allow_unparse_and_cst, &mut err);
    }
    for q in &core.queries {
        walk(&q.body, backend, allow_unparse_and_cst, &mut err);
    }
    for l in &core.laws {
        match &l.body {
            LawBody::Expr(e) | LawBody::ForallVal { body: e, .. } => {
                walk(e, backend, allow_unparse_and_cst, &mut err);
            }
            LawBody::Steps { body, .. } | LawBody::Runs { body, .. } => {
                walk(body, backend, allow_unparse_and_cst, &mut err);
            }
        }
    }
    for t in &core.tests {
        walk(&t.body, backend, allow_unparse_and_cst, &mut err);
    }
    for m in &core.machines {
        for r in &m.rules {
            for d in &r.diffs {
                if let Some(after) = &d.after {
                    walk(after, backend, allow_unparse_and_cst, &mut err);
                }
            }
            for wc in &r.where_clauses {
                match wc {
                    crate::lang::core_ir::WhereClause::Requires(e)
                    | crate::lang::core_ir::WhereClause::Let(_, e)
                    | crate::lang::core_ir::WhereClause::Emit(e) => {
                        walk(e, backend, allow_unparse_and_cst, &mut err);
                    }
                }
            }
            if let Some(st) = &r.state_trans {
                walk(&st.to, backend, allow_unparse_and_cst, &mut err);
            }
            if let Some(out) = &r.ret_expr {
                walk(out, backend, allow_unparse_and_cst, &mut err);
            }
        }
    }
    if let Some(e) = err {
        return Err(e);
    }
    Ok(())
}

use std::collections::BTreeSet;

fn rule_arg_prefix(
    m: &crate::lang::core_ir::CoreMachine,
    rule: &crate::lang::core_ir::RuleDecl,
) -> String {
    let mut used: BTreeSet<_> = m.tapes.iter().map(|t| t.name.clone()).collect();
    used.extend(
        rule.input
            .iter()
            .chain(&rule.extra_inputs)
            .map(|(n, _)| n.clone()),
    );
    for diff in &rule.diffs {
        collect_pat_vars(&diff.pat, &mut used);
    }
    if let Some(st) = &rule.state_trans {
        collect_pat_vars(
            &crate::lang::backend::native::expr::state_pat_to_pat(&m.name, &st.from),
            &mut used,
        );
    }
    let mut prefix = "__kayo_arg_".to_owned();
    while used.iter().any(|n| n.starts_with(&prefix)) {
        prefix.push('_');
    }
    prefix
}

pub(crate) fn collect_pat_vars(pat: &crate::lang::core_ir::Pat, out: &mut BTreeSet<String>) {
    use crate::lang::core_ir::{BitField, FieldPat, Pat};
    match pat {
        Pat::Bind(x) | Pat::EqVar(x) => {
            out.insert(x.name_hint.clone());
        }
        Pat::At(x, inner) => {
            out.insert(x.name_hint.clone());
            collect_pat_vars(inner, out);
        }
        Pat::Or(a, b) | Pat::Tuple(a, b) => {
            collect_pat_vars(a, out);
            collect_pat_vars(b, out);
        }
        Pat::Some(p) | Pat::Ok(p) | Pat::Err(p) | Pat::ListSingle(p) => {
            collect_pat_vars(p, out);
        }
        Pat::ListCons { head, tail, .. } => {
            collect_pat_vars(head, out);
            collect_pat_vars(tail, out);
        }
        Pat::Bits(bfs) => {
            for bf in bfs {
                if let BitField::Var { name, .. } = bf {
                    out.insert(name.name_hint.clone());
                }
            }
        }
        Pat::Ctor { args, .. } => {
            for a in args {
                collect_pat_vars(a, out);
            }
        }
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
            for fp in fields {
                match fp {
                    FieldPat::Shorthand(f) => {
                        out.insert(f.name_hint.clone());
                    }
                    FieldPat::Named(_, p) => collect_pat_vars(p, out),
                    FieldPat::Rest => {}
                }
            }
        }
        Pat::Wild
        | Pat::Int(_)
        | Pat::BigZ(_)
        | Pat::U256(_)
        | Pat::Float(_, _)
        | Pat::Bool(_)
        | Pat::Str(_)
        | Pat::None
        | Pat::ListEmpty => {}
    }
}
