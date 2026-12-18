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

use std::collections::BTreeSet;

fn rule_arg_prefix(
    m: &crate::lang::core_ir::CoreMachine,
    rule: &crate::lang::ast::RuleDecl,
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
            &crate::lang::compose::state_pat_to_pat(&m.name, &st.from, rule.span),
            &mut used,
        );
    }
    let mut prefix = "__kayo_arg_".to_owned();
    while used.iter().any(|n| n.starts_with(&prefix)) {
        prefix.push('_');
    }
    prefix
}

fn collect_pat_vars(pat: &crate::lang::ast::Pat, out: &mut BTreeSet<String>) {
    use crate::lang::ast::{BitField, FieldPat, Pat};
    match pat {
        Pat::Var(x, _) => {
            out.insert(x.clone());
        }
        Pat::At(x, inner, _) => {
            out.insert(x.clone());
            collect_pat_vars(inner, out);
        }
        Pat::Or(a, b, _) | Pat::Tuple(a, b, _) => {
            collect_pat_vars(a, out);
            collect_pat_vars(b, out);
        }
        Pat::Some(p, _) | Pat::Ok(p, _) | Pat::Err(p, _) | Pat::ListSingle(p, _) => {
            collect_pat_vars(p, out);
        }
        Pat::ListCons { head, tail, .. } => {
            collect_pat_vars(head, out);
            collect_pat_vars(tail, out);
        }
        Pat::Bits(bfs, _) => {
            for bf in bfs {
                if let BitField::Var { name, .. } = bf {
                    out.insert(name.clone());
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
                        out.insert(f.clone());
                    }
                    FieldPat::Named(_, p) => collect_pat_vars(p, out),
                    FieldPat::Rest => {}
                }
            }
        }
        Pat::Wild(_)
        | Pat::Int(_, _)
        | Pat::BigInt(_, _)
        | Pat::Bool(_, _)
        | Pat::Str(_, _)
        | Pat::None(_)
        | Pat::ListEmpty(_) => {}
    }
}
