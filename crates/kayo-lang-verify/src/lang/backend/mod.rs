#![forbid(unsafe_code)]
//! Sibling code-generation backends consuming [`crate::lang::core_ir::CoreProgram`].

pub mod lean;
pub mod native;
pub use kayo_lang_kore as symbolic;
pub mod tooling;

pub use kayo_lang_core::lang::backend_api::{Backend, BackendOutput, EmittedFile};

use crate::lang::core_ir::CoreProgram;
use crate::lang::span::LangError;

/// Ensures every grammar in `core` is supported by an explicit-DFA Tier A AOT backend
/// (`NativeBackend` or `LeanBackend`), failing closed on Tier B/C grammars and tokens whose
/// explicit DFA exceeds `MAX_TOKEN_DFA_STATES`.
pub(crate) fn check_tier_a_explicit_grammars(
    core: &CoreProgram,
    backend: &'static str,
    backend_label: &'static str,
) -> Result<(), LangError> {
    for g in &core.grammars {
        if g.scanner_machine().is_some() || g.is_data_dependent() {
            return Err(LangError::Backend {
                backend,
                detail: format!(
                    "grammar `{}` requires Tier B/C runtime support unsupported by {backend_label}",
                    g.name
                ),
            });
        }
        for tok in &g.tokens {
            if !g.token_dfas.contains_key(&tok.name) {
                return Err(LangError::Backend {
                    backend,
                    detail: format!(
                        "grammar `{}` token `{}` exceeds explicit DFA state limit ({}) unsupported by {backend_label}",
                        g.name,
                        tok.name,
                        crate::lang::grammar_lr::MAX_TOKEN_DFA_STATES
                    ),
                });
            }
        }
    }
    Ok(())
}

/// Checks that `core` can be accepted by the native/Lean constant and call-target checks
/// without materializing full emitted Lean/Rust source text.
/// Lean-specific call-target checks run inside [`lean::LeanBackend::emit`] whenever Lean is active.
///
/// # Errors
/// Returns [`LangError::Backend`] if `core` would be refused by Native/const checks (for example
/// Tier B/C grammars unsupported by `NativeBackend`, unqualified intrinsics, or invalid const eval).
pub fn dry_check_backends(core: &CoreProgram) -> Result<(), LangError> {
    if !core.consts.is_empty() {
        crate::lang::core_eval::check_constants(core).map_err(|detail| LangError::Backend {
            backend: "lean",
            detail,
        })?;
    }
    check_tier_a_explicit_grammars(core, "native", "NativeBackend")?;
    check_backend_call_targets(core, "native", true)?;
    Ok(())
}

/// Checks that every `Expr::Call` target in `core` is supported by `backend` (returning a clean
/// [`LangError::Backend`] instead of letting unsupported operations emit broken target code).
pub(crate) fn check_backend_call_targets(
    core: &CoreProgram,
    backend: &'static str,
    allow_unparse_and_cst: bool,
) -> Result<(), LangError> {
    use crate::lang::core_ir::{CalleeTarget, Expr, GrammarOp, GrammarSourceKind, for_each_child};

    fn walk(
        core: &CoreProgram,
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
                CalleeTarget::Grammar { grammar, op } => match op {
                    GrammarOp::Parse
                    | GrammarOp::ParseStr
                    | GrammarOp::Lex
                    | GrammarOp::Highlight => {}
                    GrammarOp::Unparse
                    | GrammarOp::ParseCst
                    | GrammarOp::ParseArena
                    | GrammarOp::UnparseCst => {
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
                    GrammarOp::ParseBytes | GrammarOp::UnparseBytes => {
                        let is_bytes_grammar = core
                            .grammars
                            .iter()
                            .find(|g| g.name == *grammar)
                            .is_some_and(|g| g.source_kind == GrammarSourceKind::Bytes);
                        if !allow_unparse_and_cst || !is_bytes_grammar {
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
        for_each_child(e, &mut |child| {
            walk(core, child, backend, allow_unparse_and_cst, err);
        });
    }

    let mut err = None;
    core.for_each_expr(|e| walk(core, e, backend, allow_unparse_and_cst, &mut err));
    if let Some(e) = err {
        return Err(e);
    }
    Ok(())
}

/// Ensures no generic `effect<T>` is silently dropped during backend lowering.
///
/// A generic `effect<T>` is valid only when it serves as a machine-header contract implemented by
/// at least one concrete machine (whose methods are lowered via synthesized `__tool__*` functions)
/// and is never referenced as an external hook slot. Any uninstantiated or external-hook generic
/// `effect<T>` is explicitly refused instead of silently filtered out.
pub(crate) fn check_generic_effects(
    core: &CoreProgram,
    backend: &'static str,
) -> Result<(), LangError> {
    use crate::lang::core_ir::{Expr, QualTarget, TypeExpr, for_each_child};

    fn mentions_hook(e: &Expr, target_hook: &str, found: &mut bool) {
        if *found {
            return;
        }
        if let Expr::QualCall {
            target: QualTarget::Hook { effect, .. },
            ..
        } = e
            && effect == target_hook
        {
            *found = true;
            return;
        }
        for_each_child(e, &mut |child| mentions_hook(child, target_hook, found));
    }

    for h in &core.hooks {
        if h.generic_params.is_empty() {
            continue;
        }
        let used_as_ext_hook = core
            .machines
            .iter()
            .any(|m| m.hooks.iter().any(|name| name == &h.name))
            || core
                .tests
                .iter()
                .any(|t| t.hook_binds.iter().any(|hb| hb.hook == h.name))
            || {
                let mut found = false;
                core.for_each_expr(|e| mentions_hook(e, &h.name, &mut found));
                found
            };
        let has_concrete_impl = core.machines.iter().any(|m| {
            m.generic_params.is_empty()
                && m.ifaces
                    .iter()
                    .any(|iface| matches!(iface, TypeExpr::Named(name, _) if name == &h.name))
        });
        if used_as_ext_hook || !has_concrete_impl {
            let params = h
                .generic_params
                .iter()
                .map(|p| p.name())
                .collect::<Vec<_>>()
                .join(", ");
            return Err(LangError::Backend {
                backend,
                detail: format!(
                    "generic-effect-unsupported: generic effect `{}<{params}>` cannot be lowered as an external hook without a concrete machine implementation",
                    h.name
                ),
            });
        }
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
