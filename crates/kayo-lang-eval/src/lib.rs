#![forbid(unsafe_code)]
//! Operational `CoreEval` evaluator, project loader, bisector, and optional Wasm hook adapter.

pub mod lang;

pub use lang::{core_eval, eval_spec, project};
