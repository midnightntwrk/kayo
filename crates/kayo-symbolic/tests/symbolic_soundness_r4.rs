//! End-to-end soundness regressions for the round-4 symbolic fixes:
//! 1. Symbolic collection frames keep `[owise]` equations blocked in candidate mode.
//! 2. Rewrite RHS `\exists` binders that reuse an LHS variable name are alpha-renamed.
//! 3. Legal K `#as` rewrite LHSs (`\and(X, t)`) load and fire.
//! 4. Strict hooks (`t30-hooks-strict`) keep `\ceil` of short-circuited arguments.
//! 5. Dropped axioms make runs stop with `StopReason::Incomplete` instead of `Finished`.

use std::sync::Arc;

use kayo_kore::{Pattern, parse_definition, parse_pattern};
use kayo_symbolic::native::native_engine::NativeSymbolicEngine;
use kayo_symbolic::{
    ExecutionBudget, ReadingPolicy, RunRequest, RuntimeConfig, SmtMode, StopReason,
    SymbolicEngine,
};
use kayo_telemetry::NullTelemetrySink;

fn config() -> Arc<RuntimeConfig> {
    Arc::new(RuntimeConfig {
        smt_mode: SmtMode::Disabled,
        ..RuntimeConfig::default()
    })
}

fn engine(kore: &str, module: &str) -> NativeSymbolicEngine {
    let def = parse_definition(kore).expect("definition should parse");
    NativeSymbolicEngine::from_kore_definition(&def, module, config()).expect("engine builds")
}

fn run_with(
    engine: &NativeSymbolicEngine,
    start: &str,
    policy: ReadingPolicy,
) -> (Vec<String>, StopReason) {
    let start_pat = parse_pattern(start).expect("start pattern should parse");
    let req = RunRequest::final_states(start_pat)
        .with_reading_policy(policy)
        .with_budget(ExecutionBudget {
            max_steps: Some(100),
            max_polls: Some(50_000),
            ..ExecutionBudget::unbounded()
        });
    let outcome = engine.run(&req, &NullTelemetrySink).expect("run succeeds");
    let finals = outcome.states.iter().map(ToString::to_string).collect();
    (finals, outcome.stop_reason)
}

fn run(engine: &NativeSymbolicEngine, start: &str) -> (Vec<String>, StopReason) {
    run_with(engine, start, ReadingPolicy::strict())
}

const COLLECTIONS: &str = r#"[]
module FRAME-OWISE
  sort SortKItem{} []
  hooked-sort SortBool{} [hook{}("BOOL.Bool")]
  hooked-sort SortInt{} [hook{}("INT.Int")]
  hooked-sort SortSet{} [hook{}("SET.Set"), unit{}(Lbl'Stop'Set{}()), element{}(LblSetItem{}()), concat{}(Lbl'Unds'Set'Unds'{}())]
  hooked-sort SortMap{} [hook{}("MAP.Map"), unit{}(Lbl'Stop'Map{}()), element{}(Lbl'UndsPipe'-'-GT-Unds'{}()), concat{}(Lbl'Unds'Map'Unds'{}())]

  symbol inj{From, To}(From) : To [sortInjection{}()]
  axiom{R} \exists{R}(Val:SortKItem{}, \equals{SortKItem{}, R}(Val:SortKItem{}, inj{SortInt{}, SortKItem{}}(From:SortInt{}))) [subsort{SortInt{}, SortKItem{}}()]

  hooked-symbol Lbl'Stop'Set{}() : SortSet{} [function{}(), functional{}(), total{}(), hook{}("SET.unit")]
  hooked-symbol LblSetItem{}(SortKItem{}) : SortSet{} [function{}(), functional{}(), total{}(), injective{}(), hook{}("SET.element")]
  hooked-symbol Lbl'Unds'Set'Unds'{}(SortSet{}, SortSet{}) : SortSet{} [function{}(), functional{}(), assoc{}(), comm{}(), idem{}(), unit{}("Lbl'Stop'Set"), element{}("LblSetItem"), hook{}("SET.concat")]

  hooked-symbol Lbl'Stop'Map{}() : SortMap{} [function{}(), functional{}(), total{}(), hook{}("MAP.unit")]
  hooked-symbol Lbl'UndsPipe'-'-GT-Unds'{}(SortKItem{}, SortKItem{}) : SortMap{} [function{}(), functional{}(), total{}(), injective{}(), hook{}("MAP.element")]
  hooked-symbol Lbl'Unds'Map'Unds'{}(SortMap{}, SortMap{}) : SortMap{} [function{}(), assoc{}(), comm{}(), unit{}("Lbl'Stop'Map"), element{}("Lbl'UndsPipe'-'-GT-Unds'"), hook{}("MAP.concat")]

  symbol LblhasThree{}(SortSet{}) : SortBool{} [function{}(), functional{}(), total{}()]
  symbol LblhasKeyThree{}(SortMap{}) : SortBool{} [function{}(), functional{}(), total{}()]

  // hasThree(SetItem(3) Rest) = true
  axiom{R} \implies{R}(
    \and{R}(\top{R}(), \in{SortSet{}, R}(X0:SortSet{}, Lbl'Unds'Set'Unds'{}(LblSetItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("3"))), VarRest:SortSet{}))),
    \equals{SortBool{}, R}(LblhasThree{}(X0:SortSet{}), \and{SortBool{}}(\dv{SortBool{}}("true"), \top{SortBool{}}()))
  ) []
  // hasThree(_) = false [owise]
  axiom{R} \implies{R}(
    \top{R}(),
    \equals{SortBool{}, R}(LblhasThree{}(VarS:SortSet{}), \and{SortBool{}}(\dv{SortBool{}}("false"), \top{SortBool{}}()))
  ) [owise{}()]

  // hasKeyThree((3 |-> _) Rest) = true
  axiom{R} \implies{R}(
    \and{R}(\top{R}(), \in{SortMap{}, R}(X0:SortMap{}, Lbl'Unds'Map'Unds'{}(Lbl'UndsPipe'-'-GT-Unds'{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("3")), VarV:SortKItem{}), VarRest:SortMap{}))),
    \equals{SortBool{}, R}(LblhasKeyThree{}(X0:SortMap{}), \and{SortBool{}}(\dv{SortBool{}}("true"), \top{SortBool{}}()))
  ) []
  // hasKeyThree(_) = false [owise]
  axiom{R} \implies{R}(
    \top{R}(),
    \equals{SortBool{}, R}(LblhasKeyThree{}(VarM:SortMap{}), \and{SortBool{}}(\dv{SortBool{}}("false"), \top{SortBool{}}()))
  ) [owise{}()]
endmodule []
"#;

const FALSE: &str = r#"\dv{SortBool{}}("false")"#;
const TRUE: &str = r#"\dv{SortBool{}}("true")"#;

#[test]
fn symbolic_set_frame_blocks_owise_equation() {
    let engine = engine(COLLECTIONS, "FRAME-OWISE");
    let frame_miss = r#"LblhasThree{}(Lbl'Unds'Set'Unds'{}(LblSetItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("2"))), VarS:SortSet{}))"#;

    let (finals, stop) = run(&engine, frame_miss);
    assert_eq!(stop, StopReason::Finished);
    assert_eq!(finals.len(), 1);
    assert_ne!(finals[0], FALSE, "3 may live in the symbolic frame `S`; owise must not fire");
    assert!(finals[0].contains("LblhasThree"), "got {}", finals[0]);

    let (_, strict_stop) = run_with(&engine, frame_miss, ReadingPolicy::strict_abort_open());
    assert_eq!(strict_stop, StopReason::OpenReading);

    let (hit, _) = run(
        &engine,
        r#"LblhasThree{}(Lbl'Unds'Set'Unds'{}(LblSetItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("3"))), VarS:SortSet{}))"#,
    );
    assert_eq!(hit, vec![TRUE], "a concrete element hit still fires before the frame branch");

    let (closed, _) = run(
        &engine,
        r#"LblhasThree{}(LblSetItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("2"))))"#,
    );
    assert_eq!(closed, vec![FALSE], "without a frame the owise equation applies");
}

#[test]
fn symbolic_map_frame_blocks_owise_equation() {
    let engine = engine(COLLECTIONS, "FRAME-OWISE");
    let (finals, stop) = run(
        &engine,
        r#"LblhasKeyThree{}(Lbl'Unds'Map'Unds'{}(Lbl'UndsPipe'-'-GT-Unds'{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("2")), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("20"))), VarM:SortMap{}))"#,
    );
    assert_eq!(stop, StopReason::Finished);
    assert_eq!(finals.len(), 1);
    assert_ne!(finals[0], FALSE, "key 3 may live in the symbolic frame `M`");
    assert!(finals[0].contains("LblhasKeyThree"), "got {}", finals[0]);
}

#[test]
fn rewrite_rhs_exists_binder_shadowing_an_lhs_variable_is_fresh() {
    let kore = r"[]
module EXISTS-CAPTURE
  sort SortS{} []
  symbol Lbla{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblb{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblc{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  axiom{} \rewrites{SortS{}}(Lbla{}(X:SortS{}), \exists{SortS{}}(X:SortS{}, Lblb{}(X:SortS{}))) []
endmodule []
";
    let engine = engine(kore, "EXISTS-CAPTURE");
    assert!(engine.theory().unsupported_axioms().is_empty());
    let (finals, stop) = run(&engine, "Lbla{}(Lblc{}())");
    assert_eq!(stop, StopReason::Finished);
    assert_eq!(finals.len(), 1);
    let parsed = parse_pattern(&finals[0]).expect("parses");
    let Pattern::Application { symbol, args, .. } = &parsed else {
        panic!("expected an application, got {}", finals[0]);
    };
    assert_eq!(symbol.as_str(), "Lblb");
    assert!(
        matches!(args.first(), Some(Pattern::ElementVariable { .. })),
        "the existential witness must be fresh, not the LHS binding `c()`: {}",
        finals[0]
    );
}

#[test]
fn as_pattern_rewrite_lhs_loads_and_binds_the_alias() {
    let kore = r"[]
module AS-LHS
  sort SortS{} []
  symbol Lbla{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblwrap{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  axiom{} \rewrites{SortS{}}(\and{SortS{}}(X:SortS{}, Lbla{}()), Lblwrap{}(X:SortS{})) []
endmodule []
";
    let engine = engine(kore, "AS-LHS");
    let unsupported = engine.theory().unsupported_axioms();
    assert!(unsupported.is_empty(), "`#as` LHS must compile: {unsupported:?}");
    assert!(!engine.theory().rewrites_incomplete());
    let (finals, stop) = run(&engine, "Lbla{}()");
    assert_eq!(stop, StopReason::Finished);
    assert_eq!(finals, vec!["Lblwrap{}(Lbla{}())"]);
}

#[test]
fn short_circuit_hooks_keep_definedness_of_the_skipped_operand() {
    let kore = r#"[]
module STRICT-HOOKS
  hooked-sort SortBool{} [hook{}("BOOL.Bool")]
  hooked-sort SortInt{} [hook{}("INT.Int")]
  hooked-symbol LblandThenBool{}(SortBool{}, SortBool{}) : SortBool{} [function{}(), functional{}(), total{}(), hook{}("BOOL.andThen")]
  hooked-symbol LblorElseBool{}(SortBool{}, SortBool{}) : SortBool{} [function{}(), functional{}(), total{}(), hook{}("BOOL.orElse")]
  hooked-symbol LblimpliesBool{}(SortBool{}, SortBool{}) : SortBool{} [function{}(), functional{}(), total{}(), hook{}("BOOL.implies")]
  symbol Lblpartial{}(SortInt{}) : SortBool{} [function{}()]
endmodule []
"#;
    let engine = engine(kore, "STRICT-HOOKS");
    for (hook, short) in [
        ("LblandThenBool", FALSE),
        ("LblorElseBool", TRUE),
        ("LblimpliesBool", FALSE),
    ] {
        let start = format!("{hook}{{}}({short}, Lblpartial{{}}(VarX:SortInt{{}}))");
        let (finals, stop) = run(&engine, &start);
        assert_eq!(stop, StopReason::Finished, "{hook}");
        assert_eq!(finals.len(), 1, "{hook}");
        assert!(
            finals[0].contains("Lblpartial"),
            "{hook} must keep `\\ceil` of the skipped operand, got {}",
            finals[0]
        );
    }
}

#[test]
fn dropped_rewrite_rule_reports_incomplete_instead_of_finished() {
    let kore = r"[]
module DROPPED-REWRITE
  sort SortS{} []
  symbol Lbla{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblb{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  axiom{} \rewrites{SortS{}}(Lbla{}(), Lblb{}()) []
  // A structural attribute on a rewrite body drops the rule.
  axiom{} \rewrites{SortS{}}(Lblb{}(), Lbla{}()) [functional{}()]
endmodule []
";
    let engine = engine(kore, "DROPPED-REWRITE");
    assert!(engine.theory().rewrites_incomplete());
    let (finals, stop) = run(&engine, "Lbla{}()");
    assert_eq!(finals, vec!["Lblb{}()"]);
    assert_eq!(
        stop,
        StopReason::Incomplete,
        "the dropped rule could rewrite `b()`; the run must not claim to be finished"
    );
}

#[test]
fn dropped_function_equation_blocks_owise_and_reports_incomplete() {
    let kore = r"[]
module DROPPED-EQUATION
  sort SortS{} []
  symbol Lbla{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblb{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblc{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lbld{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblf{}(SortS{}) : SortS{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortS{}, R}(Lblf{}(Lbla{}()), \and{SortS{}}(Lblb{}(), \top{SortS{}}()))) []
  // Unsupported: the RHS is neither a term nor a pure predicate.
  axiom{R} \implies{R}(\top{R}(), \equals{SortS{}, R}(Lblf{}(Lblc{}()), \top{SortS{}}())) []
  axiom{R} \implies{R}(\top{R}(), \equals{SortS{}, R}(Lblf{}(VarX:SortS{}), \and{SortS{}}(Lbld{}(), \top{SortS{}}()))) [owise{}()]
endmodule []
";
    let engine = engine(kore, "DROPPED-EQUATION");
    assert!(!engine.theory().unsupported_axioms().is_empty());
    assert!(engine.theory().incomplete_head_priority("Lblf").is_some());
    assert!(!engine.theory().rewrites_incomplete());

    let (fired, fired_stop) = run(&engine, "Lblf{}(Lbla{}())");
    assert_eq!(fired_stop, StopReason::Finished);
    assert_eq!(fired, vec!["Lblb{}()"]);

    let (_, stop) = run(&engine, "Lblf{}(Lblc{}())");
    assert_eq!(
        stop,
        StopReason::Incomplete,
        "the dropped equation outranks `[owise]`; `f(c())` must not silently become `d()`"
    );
}
