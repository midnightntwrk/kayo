//! Exercise compiler diagnostics that do not have a source evaluator outcome.
use crate::lang::{
    LangError,
    backend::native::native_program,
    check::check_and_elaborate,
    core_ir::{CoreTy, Expr},
    load_program_with_imports,
    lower::verify_core,
    transform::alpha_rename_fn_locals,
};
use serde::{Deserialize, Serialize};
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
};

/// A negative compiler fixture with an exact expected diagnostic.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CompilerCase {
    file: PathBuf,
    expect: String,
    #[serde(default)]
    action: Action,
}

impl CompilerCase {
    /// Path to this compiler fixture relative to the manifest directory.
    #[must_use]
    pub fn file(&self) -> &Path {
        &self.file
    }

    /// Expected diagnostic or refusal code for this fixture.
    #[must_use]
    pub fn expect(&self) -> &str {
        &self.expect
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
enum Action {
    #[default]
    Elaborate,
    StrictCompile,
    /// Elaborate, then monomorphize as the Native backend does. The fixture MUST elaborate.
    Monomorphize,
    RenameMissing,
    DuplicateFunction,
    MistypeInteger,
    /// Negative syntax fixture: BOTH `parse_program` AND `syntax.kayo` (`parse_kayo_cst`) MUST reject (`FMT-29a`).
    ParseError,
}

fn error(detail: String) -> LangError {
    LangError::Backend {
        backend: "compiler-diagnostics",
        detail,
    }
}

fn exercise(path: &Path, action: Action) -> Result<(), LangError> {
    let elaborate = || check_and_elaborate(&load_program_with_imports(path)?);
    let core = match action {
        Action::Elaborate => return elaborate().map(|_| ()),
        Action::ParseError => return Ok(()),
        Action::StrictCompile => return elaborate()?.overlaps.check(false).map(|_| ()),
        Action::RenameMissing => {
            let src = std::fs::read_to_string(path).map_err(|e| LangError::Io {
                context: path.display().to_string(),
                detail: e.to_string(),
            })?;
            return alpha_rename_fn_locals(&src, "__missing", "_renamed").map(|_| ());
        }
        Action::Monomorphize | Action::DuplicateFunction | Action::MistypeInteger => elaborate()
            .map_err(|e| error(format!("invalid verifier fixture {}: {e}", path.display())))?,
    };
    if action == Action::Monomorphize {
        return native_program(&core).map(|_| ());
    }
    let mut draft = core.into_data();
    let f = draft
        .fns
        .first_mut()
        .ok_or_else(|| error("expected a function".into()))?;
    if action == Action::DuplicateFunction {
        let duplicate = f.clone();
        draft.fns.push(duplicate);
    } else if let Expr::Int(_, ty) | Expr::BigInt(_, ty) = &mut f.body {
        *ty = CoreTy::Bool;
    } else {
        return Err(error(
            "expected a function returning an integer literal".into(),
        ));
    }
    verify_core(&draft)
}

/// Canonical paths of the fixtures that `[hillclimb] compiler_cases` pins, resolved against
/// the same base directory as [`check`].
///
/// A path that cannot be canonicalized is kept as joined, so a missing fixture never matches an
/// existing corpus file.
#[must_use]
pub fn pinned_files(target: &Path, cases: &[CompilerCase]) -> std::collections::BTreeSet<PathBuf> {
    let base = target.parent().unwrap_or(Path::new("."));
    cases
        .iter()
        .map(|case| canonical_or_joined(&base.join(&case.file)))
        .collect()
}

/// Returns the canonical form of `path`, or `path` itself when it cannot be canonicalized.
#[must_use]
pub fn canonical_or_joined(path: &Path) -> PathBuf {
    std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

/// Run every declared `[hillclimb] compiler_cases` entry and return the map from observed
/// refusal code to exercising fixture paths.
///
/// # Errors
///
/// Returns [`LangError`] if any fixture fails to produce its expected refusal code.
pub fn check(
    target: &Path,
    cases: &[CompilerCase],
) -> Result<BTreeMap<String, Vec<String>>, LangError> {
    let base = target.parent().unwrap_or(Path::new("."));
    let mut hits = BTreeMap::<String, Vec<String>>::new();
    for case in cases {
        if case.action == Action::ParseError {
            if case.expect != "parse-error" {
                return Err(error(format!(
                    "{} (ParseError) must expect `parse-error`, got `{}`",
                    case.file.display(),
                    case.expect
                )));
            }
            let path = base.join(&case.file);
            let src = std::fs::read_to_string(&path).map_err(|e| LangError::Io {
                context: path.display().to_string(),
                detail: e.to_string(),
            })?;
            let rust_rejected = crate::lang::parser::parse_program(&src).is_err();
            let syntax_kayo_rejected = !crate::lang::fmt::parse_kayo_cst(&src).is_ok();
            if !rust_rejected || !syntax_kayo_rejected {
                return Err(error(format!(
                    "{} (ParseError) bidirectional syntax mismatch: rust_parser_rejected={rust_rejected}, syntax_kayo_rejected={syntax_kayo_rejected}",
                    case.file.display()
                )));
            }
            hits.entry(case.expect.clone()).or_default().push(format!(
                "compiler:{}:{:?}",
                case.file.display(),
                case.action
            ));
            continue;
        }
        let result = exercise(&base.join(&case.file), case.action);
        let observed = result.as_ref().err().and_then(LangError::refusal_code);
        if observed != Some(case.expect.as_str()) {
            return Err(error(format!(
                "{} ({:?}) expected {}, got {result:?}",
                case.file.display(),
                case.action,
                case.expect
            )));
        }
        hits.entry(case.expect.clone()).or_default().push(format!(
            "compiler:{}:{:?}",
            case.file.display(),
            case.action
        ));
    }
    Ok(hits)
}
