#![forbid(unsafe_code)]
//! `kayo-lang` operational evaluation layer built atop [`kayo_lang_core`].

pub use kayo_lang_core::lang::*;
pub use kayo_lang_fmt as fmt;

pub mod core_eval;
pub mod ide;
pub mod ide_contract;
pub mod ide_provider;
pub mod project;
pub mod reduce;
pub mod tool_registry;

use core_eval::{EvalOutcome, eval_program};

/// Parse, validate, elaborate, and evaluate a `.kayo` source string using [`core_eval`].
///
/// # Errors
///
/// Returns [`LangError`] on parse or static refusal.
pub fn eval_spec(source: &str) -> Result<EvalOutcome, LangError> {
    let core = elaborate_spec(source)?;
    Ok(eval_program(&core))
}
