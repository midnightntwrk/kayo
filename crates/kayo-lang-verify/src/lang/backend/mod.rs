#![forbid(unsafe_code)]
//! Sibling code-generation backends consuming [`crate::lang::core_ir::CoreProgram`].

pub mod lean;
pub mod native;
pub mod symbolic;
pub mod tooling;

use crate::lang::core_ir::CoreProgram;
use crate::lang::span::LangError;

/// Relative file path + UTF-8 source contents emitted by a backend.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EmittedFile {
    /// Relative path inside the backend's output directory.
    pub path: String,
    /// Emitted source contents.
    pub contents: String,
}

/// Collection of files emitted by a single backend.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct BackendOutput {
    /// Generated files in deterministic order.
    pub files: Vec<EmittedFile>,
}

/// Uniform interface implemented by all 4 sibling backends (`SymbolicLayer`, `NativeLayer`,
/// `LeanLayer`, `ToolingLayer`).
pub trait Backend {
    /// Emit files for a sealed [`CoreProgram`].
    ///
    /// # Errors
    ///
    /// Returns [`LangError::Backend`] if emission fails.
    fn emit(&self, core: &CoreProgram) -> Result<BackendOutput, LangError>;
}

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
        | Pat::BigInt(_)
        | Pat::Float(_, _)
        | Pat::Bool(_)
        | Pat::Str(_)
        | Pat::None
        | Pat::ListEmpty => {}
    }
}
