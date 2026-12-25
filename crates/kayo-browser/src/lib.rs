#![forbid(unsafe_code)]
//! Dependency-free JSON facade for browser (`wasm32-unknown-unknown`) and embedded playgrounds.
//!
//! Exposes string-in, JSON-out entry points that parse and statically check finalized `kayo-lang`
//! `.kayo` source text, lower and validate KORE via [`SymbolicBackend`],
//! and execute either [`eval_program`] or [`NativeSymbolicEngine`] without
//! requiring filesystem access, threads, or subprocesses.

use kayo_kore::{
    Pattern, digest_definition, parse_definition, parse_pattern, validate_definition,
    validate_pattern,
};
use kayo_lang_core::lang::backend_api::Backend as _;
use kayo_lang_core::lang::canonical::canonicalize_val_for;
use kayo_lang_core::lang::elaborate_spec;
use kayo_lang_eval::lang::core_eval::{EvalOutcome, eval_program};
use kayo_lang_kore::SymbolicBackend;
use kayo_symbolic::{
    ExecutionBudget, NativeSymbolicEngine, RunRequest, RuntimeConfig, StopReason, SymbolicEngine,
};
use kayo_telemetry::NullTelemetrySink;
use serde::Serialize;

/// Default maximum rewrite steps for browser playground snippets.
pub const BROWSER_DEFAULT_MAX_STEPS: u64 = 10_000;

/// Default maximum simplification/matching polls for browser playground snippets.
pub const BROWSER_DEFAULT_MAX_POLLS: u64 = 500_000;

/// Structured JSON payload returned by [`check_kayo_source_json`].
#[derive(Clone, Debug, Serialize)]
pub struct BrowserCheckReport {
    /// `true` when parsing, static checking, KORE lowering, and validation succeeded.
    pub ok: bool,
    /// Diagnostic error message when `ok` is `false`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
    /// Lowered KORE main module name.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub main_module: Option<String>,
    /// Deterministic World-1 BLAKE3 digest of the sealed Core-IR program.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub world1_digest: Option<String>,
    /// Deterministic BLAKE3 digest of the lowered KORE definition.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub kore_digest: Option<String>,
    /// Number of declared types (`struct` + `enum`).
    pub type_count: usize,
    /// Number of declared functions.
    pub function_count: usize,
    /// Number of declared machines.
    pub machine_count: usize,
    /// Total number of rules across all machines.
    pub rule_count: usize,
    /// `true` when no unresolved overlapping rule pairs were found.
    pub overlaps_clean: bool,
    /// Human-readable descriptions of unresolved overlapping rule pairs.
    pub unresolved_overlaps: Vec<String>,
    /// Number of rule pairs statically proven disjoint.
    pub proven_disjoint_count: usize,
    /// Canonical textual KORE definition lowered from the `.kayo` source.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub kore: Option<String>,
}

/// Structured JSON payload returned by [`run_kayo_snippet_json`].
#[derive(Clone, Debug, Serialize)]
pub struct BrowserRunReport {
    /// `true` when parsing, lowering, and execution succeeded.
    pub ok: bool,
    /// Diagnostic error message when `ok` is `false`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
    /// Lowered KORE main module name.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub main_module: Option<String>,
    /// Deterministic World-1 BLAKE3 digest of the sealed Core-IR program.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub world1_digest: Option<String>,
    /// Deterministic BLAKE3 digest of the lowered KORE definition.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub kore_digest: Option<String>,
    /// `true` when no unresolved overlapping rule pairs were found.
    pub overlaps_clean: bool,
    /// Canonical outcome string when evaluated via `core_eval` (when `init_kore` is empty).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub eval_result: Option<String>,
    /// Reason symbolic execution halted (when `init_kore` is non-empty).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub stop_reason: Option<StopReason>,
    /// Number of rewrite steps executed.
    pub steps: u64,
    /// Number of simplification/matching polls executed.
    pub polls: u64,
    /// Canonical KORE strings for all resulting states (or single `eval_result` entry).
    pub results: Vec<String>,
}

fn main_module(definition: &kayo_kore::Definition) -> String {
    definition
        .modules
        .iter()
        .find(|m| m.attributes.find_by_symbol("main").is_some())
        .or_else(|| definition.modules.last())
        .map_or_else(String::new, |m| m.name.as_str().to_owned())
}

fn serialize_json<T: Serialize>(value: &T) -> String {
    serde_json::to_string(value)
        .unwrap_or_else(|err| format!(r#"{{"ok":false,"error":"JSON serialization failed: {err}"}}"#))
}

fn check_error_report(message: impl Into<String>) -> BrowserCheckReport {
    BrowserCheckReport {
        ok: false,
        error: Some(message.into()),
        main_module: None,
        world1_digest: None,
        kore_digest: None,
        type_count: 0,
        function_count: 0,
        machine_count: 0,
        rule_count: 0,
        overlaps_clean: false,
        unresolved_overlaps: Vec::new(),
        proven_disjoint_count: 0,
        kore: None,
    }
}

fn run_error_report(message: impl Into<String>) -> BrowserRunReport {
    BrowserRunReport {
        ok: false,
        error: Some(message.into()),
        main_module: None,
        world1_digest: None,
        kore_digest: None,
        overlaps_clean: false,
        eval_result: None,
        stop_reason: None,
        steps: 0,
        polls: 0,
        results: Vec::new(),
    }
}

/// Parses and statically checks `.kayo` `source`, lowers to validated KORE via `SymbolicBackend`,
/// and returns a JSON-encoded [`BrowserCheckReport`].
#[must_use]
pub fn check_kayo_source_json(source: &str) -> String {
    let core = match elaborate_spec(source) {
        Ok(core) => core,
        Err(err) => return serialize_json(&check_error_report(err.to_string())),
    };
    let closed = match core.executable() {
        Ok(closed) => closed,
        Err(err) => return serialize_json(&check_error_report(err.to_string())),
    };

    let symbolic = match SymbolicBackend.emit(closed) {
        Ok(out) => out,
        Err(err) => return serialize_json(&check_error_report(err.to_string())),
    };
    let Some(kore_file) = symbolic.files.iter().find(|f| f.path == "definition.kore") else {
        return serialize_json(&check_error_report(
            "SymbolicBackend did not emit definition.kore",
        ));
    };
    let parsed_def = match parse_definition(&kore_file.contents) {
        Ok(def) => def,
        Err(err) => return serialize_json(&check_error_report(err.to_string())),
    };
    if let Err(err) = validate_definition(&parsed_def) {
        return serialize_json(&check_error_report(err.to_string()));
    }
    let main_module = main_module(&parsed_def);
    let rule_count = core.machines.iter().map(|m| m.rules.len()).sum();

    let report = BrowserCheckReport {
        ok: true,
        error: None,
        main_module: Some(main_module),
        world1_digest: Some(core.semantic_digest.clone()),
        kore_digest: Some(digest_definition(&parsed_def).to_string()),
        type_count: core.structs.len() + core.enums.len(),
        function_count: core.fns.len(),
        machine_count: core.machines.len(),
        rule_count,
        overlaps_clean: core.overlaps.unresolved.is_empty(),
        unresolved_overlaps: core.overlaps.unresolved.clone(),
        proven_disjoint_count: core.overlaps.proven_disjoint,
        kore: Some(kore_file.contents.clone()),
    };
    serialize_json(&report)
}

/// Parses `.kayo` `source`, lowers to validated KORE, and executes either `core_eval` (when
/// `init_kore` is empty) or [`NativeSymbolicEngine`] on `init_kore` with deterministic
/// browser-safe budgets, returning a JSON-encoded [`BrowserRunReport`].
#[must_use]
pub fn run_kayo_snippet_json(source: &str, init_kore: &str) -> String {
    let budget = ExecutionBudget::unbounded()
        .with_max_steps(BROWSER_DEFAULT_MAX_STEPS)
        .with_max_polls(BROWSER_DEFAULT_MAX_POLLS);
    run_kayo_snippet_json_with_budget(source, init_kore, budget)
}

/// Same as [`run_kayo_snippet_json`] with an explicit deterministic [`ExecutionBudget`].
#[must_use]
pub fn run_kayo_snippet_json_with_budget(
    source: &str,
    init_kore: &str,
    budget: ExecutionBudget,
) -> String {
    let core = match elaborate_spec(source) {
        Ok(core) => core,
        Err(err) => return serialize_json(&run_error_report(err.to_string())),
    };
    let closed = match core.executable() {
        Ok(closed) => closed,
        Err(err) => return serialize_json(&run_error_report(err.to_string())),
    };

    let symbolic = match SymbolicBackend.emit(closed) {
        Ok(out) => out,
        Err(err) => return serialize_json(&run_error_report(err.to_string())),
    };
    let Some(kore_file) = symbolic.files.iter().find(|f| f.path == "definition.kore") else {
        return serialize_json(&run_error_report(
            "SymbolicBackend did not emit definition.kore",
        ));
    };
    let parsed_def = match parse_definition(&kore_file.contents) {
        Ok(def) => def,
        Err(err) => return serialize_json(&run_error_report(err.to_string())),
    };
    if let Err(err) = validate_definition(&parsed_def) {
        return serialize_json(&run_error_report(err.to_string()));
    }
    let main_module = main_module(&parsed_def);
    let kore_digest = digest_definition(&parsed_def).to_string();
    let overlaps_clean = core.overlaps.unresolved.is_empty();

    if init_kore.trim().is_empty() {
        let outcome = eval_program(closed);
        let rendered = match outcome {
            EvalOutcome::Finished(val) => format!("finished:{}", canonicalize_val_for(&val, Some(closed))),
            EvalOutcome::Refused(reason) => format!("refused:{reason}"),
            EvalOutcome::Incomplete { reason } => format!("incomplete:{reason}"),
            EvalOutcome::SoundnessFault { reason } => {
                return serialize_json(&run_error_report(format!("soundness fault: {reason}")));
            }
        };
        let report = BrowserRunReport {
            ok: true,
            error: None,
            main_module: Some(main_module),
            world1_digest: Some(core.semantic_digest.clone()),
            kore_digest: Some(kore_digest),
            overlaps_clean,
            eval_result: Some(rendered.clone()),
            stop_reason: Some(StopReason::Finished),
            steps: 0,
            polls: 0,
            results: vec![rendered],
        };
        return serialize_json(&report);
    }

    let init_pattern = match parse_pattern(init_kore) {
        Ok(pat) => pat,
        Err(err) => return serialize_json(&run_error_report(err.to_string())),
    };
    if let Err(err) = validate_pattern(&init_pattern) {
        return serialize_json(&run_error_report(err.to_string()));
    }

    let config = RuntimeConfig::new().with_budget(budget).into_arc();
    let engine = match NativeSymbolicEngine::from_kore_definition(&parsed_def, &main_module, config)
    {
        Ok(engine) => engine,
        Err(err) => return serialize_json(&run_error_report(err.to_string())),
    };

    let request = RunRequest::single_path(init_pattern).with_budget(budget);
    let outcome = match engine.run(&request, &NullTelemetrySink) {
        Ok(outcome) => outcome,
        Err(err) => return serialize_json(&run_error_report(err.to_string())),
    };

    let report = BrowserRunReport {
        ok: true,
        error: None,
        main_module: Some(main_module),
        world1_digest: Some(core.semantic_digest.clone()),
        kore_digest: Some(kore_digest),
        overlaps_clean,
        eval_result: None,
        stop_reason: Some(outcome.stop_reason),
        steps: outcome.steps,
        polls: outcome.polls,
        results: outcome.states.iter().map(Pattern::to_kore_string).collect(),
    };
    serialize_json(&report)
}

#[cfg(test)]
mod tests {
    use super::{check_kayo_source_json, run_kayo_snippet_json};

    const BOOL_NOT_SPEC: &str = r"
        enum MyBool {
            MyTrue,
            MyFalse,
        }

        fn flip(b: MyBool) -> MyBool {
            match b {
                MyBool::MyTrue => MyBool::MyFalse,
                MyBool::MyFalse => MyBool::MyTrue,
            }
        }

        test flip_true {
            flip(MyBool::MyTrue)
        }
    ";

    #[test]
    fn browser_check_kayo_source_json_reports_clean_spec_and_errors() {
        let json_str = check_kayo_source_json(BOOL_NOT_SPEC);
        let parsed: serde_json::Value =
            serde_json::from_str(&json_str).expect("valid JSON report");
        assert_eq!(parsed["ok"], true, "unexpected check failure: {json_str}");
        assert_eq!(parsed["main_module"], "KAYO-SPEC");
        assert_eq!(parsed["overlaps_clean"], true);
        assert_eq!(parsed["type_count"], 1);
        assert_eq!(parsed["function_count"], 1);
        assert!(parsed["kore"].as_str().is_some_and(|k| k.contains("module")));

        let bad_json = check_kayo_source_json("enum BROKEN { syntax error !!!");
        let parsed_bad: serde_json::Value =
            serde_json::from_str(&bad_json).expect("valid JSON error report");
        assert_eq!(parsed_bad["ok"], false);
        assert!(parsed_bad["error"].as_str().is_some_and(|e| !e.is_empty()));
    }

    #[test]
    fn browser_run_kayo_snippet_json_executes_both_core_eval_and_symbolic_kore() {
        let eval_json = run_kayo_snippet_json(BOOL_NOT_SPEC, "");
        let parsed_eval: serde_json::Value =
            serde_json::from_str(&eval_json).expect("valid JSON eval report");
        assert_eq!(parsed_eval["ok"], true, "unexpected eval failure: {eval_json}");
        assert_eq!(parsed_eval["eval_result"], "finished:ctor(MyBool::MyFalse)");

        let kore_json = run_kayo_snippet_json(BOOL_NOT_SPEC, "LblTestMain{}()");
        let parsed_kore: serde_json::Value =
            serde_json::from_str(&kore_json).expect("valid JSON kore run report");
        assert_eq!(parsed_kore["ok"], true, "unexpected kore run failure: {kore_json}");
        assert_eq!(parsed_kore["main_module"], "KAYO-SPEC");
        assert_eq!(parsed_kore["stop_reason"], "Finished");
        let results = parsed_kore["results"].as_array().expect("results array");
        assert_eq!(results.len(), 1);
        assert!(
            results[0]
                .as_str()
                .is_some_and(|s| s.contains("MyFalse")),
            "expected MyFalse result, got: {:?}",
            results[0]
        );

        let bad_pat_json = run_kayo_snippet_json(BOOL_NOT_SPEC, "not valid kore {{");
        let parsed_bad: serde_json::Value =
            serde_json::from_str(&bad_pat_json).expect("valid error JSON");
        assert_eq!(parsed_bad["ok"], false);
        assert!(parsed_bad["error"].is_string());
    }
}
