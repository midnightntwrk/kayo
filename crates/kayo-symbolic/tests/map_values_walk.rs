//! End-to-end regression tests for Item 48 (`MAP.values` walked by a K function).
//!
//! Verifies that `MAP.values` on an empty map (`.Map`, or `idxIn(At, hookIdx)` when `hookIdx` is
//! absent or empty in an attribute map/cell) evaluates to an empty `BuiltinList` and fires the
//! walking function's `.List` rule; that single-entry and equal-value maps evaluate to a concrete
//! `BuiltinList` whose elements match `ListItem(V) L`; and that maps with 2+ distinct values stay
//! symbolic under collection member-order nondeterminism.

use std::sync::Arc;

use kayo_kore::{parse_definition, parse_pattern};
use kayo_symbolic::native::native_engine::NativeSymbolicEngine;
use kayo_symbolic::{
    ExecutionBudget, ReadingPolicy, RunRequest, RuntimeConfig, SearchMode, SmtMode, StopReason,
    SymbolicEngine,
};
use kayo_telemetry::NullTelemetrySink;

const MAP_VALUES_WALK_KORE: &str = r#"[]
module MAP-VALUES-WALK
  sort SortK{} []
  sort SortKItem{} []
  sort SortGeneratedTopCell{} []
  sort SortKCell{} []
  sort SortAtCell{} []
  sort SortAttrFact{} []

  hooked-sort SortBool{} [hook{}("BOOL.Bool")]
  hooked-sort SortString{} [hook{}("STRING.String")]
  hooked-sort SortList{} [hook{}("LIST.List")]
  hooked-sort SortMap{} [hook{}("MAP.Map")]

  symbol inj{From, To}(From) : To [sortInjection{}()]
  symbol kseq{}(SortKItem{}, SortK{}) : SortK{} [constructor{}(), functional{}(), injective{}()]
  symbol dotk{}() : SortK{} [constructor{}(), functional{}(), injective{}()]

  symbol Lbl'-LT-'generatedTop'-GT-'{}(SortKCell{}, SortAtCell{}) : SortGeneratedTopCell{} [constructor{}(), functional{}(), injective{}()]
  symbol Lbl'-LT-'k'-GT-'{}(SortK{}) : SortKCell{} [constructor{}(), functional{}(), injective{}()]
  symbol Lbl'-LT-'at'-GT-'{}(SortMap{}) : SortAtCell{} [constructor{}(), functional{}(), injective{}()]

  symbol LblbareIdx{}() : SortAttrFact{} [constructor{}(), functional{}(), injective{}()]
  symbol LblhookIdx{}() : SortAttrFact{} [constructor{}(), functional{}(), injective{}()]
  symbol LblattrIdx{}(SortAttrFact{}) : SortKItem{} [constructor{}(), functional{}(), injective{}()]
  symbol LblsymKey{}(SortString{}) : SortKItem{} [constructor{}(), functional{}(), injective{}()]
  symbol LbltestDirectEmpty{}() : SortKItem{} [constructor{}(), functional{}(), injective{}()]
  symbol LbltestCellIdx{}() : SortKItem{} [constructor{}(), functional{}(), injective{}()]
  symbol Lbldone{}(SortBool{}) : SortKItem{} [constructor{}(), functional{}(), injective{}()]

  hooked-symbol Lbl'UndsEqlsEqls'String'Unds'{}(SortString{}, SortString{}) : SortBool{} [function{}(), functional{}(), total{}(), hook{}("STRING.eq")]
  hooked-symbol Lbl'Unds'orBool'Unds'{}(SortBool{}, SortBool{}) : SortBool{} [function{}(), functional{}(), total{}(), hook{}("BOOL.or")]

  hooked-symbol Lbl'Stop'List{}() : SortList{} [function{}(), functional{}(), total{}(), hook{}("LIST.unit")]
  hooked-symbol LblListItem{}(SortKItem{}) : SortList{} [function{}(), functional{}(), total{}(), injective{}(), hook{}("LIST.element")]
  hooked-symbol Lbl'Unds'List'Unds'{}(SortList{}, SortList{}) : SortList{} [function{}(), functional{}(), total{}(), assoc{}(), unit{}("Lbl'Stop'List"), element{}("LblListItem"), hook{}("LIST.concat")]

  hooked-symbol Lbl'Stop'Map{}() : SortMap{} [function{}(), functional{}(), total{}(), hook{}("MAP.unit")]
  hooked-symbol Lbl'UndsPipe'-'-GT-Unds'{}(SortKItem{}, SortKItem{}) : SortMap{} [function{}(), functional{}(), total{}(), injective{}(), hook{}("MAP.element")]
  hooked-symbol Lbl'Unds'Map'Unds'{}(SortMap{}, SortMap{}) : SortMap{} [function{}(), assoc{}(), comm{}(), unit{}("Lbl'Stop'Map"), element{}("Lbl'UndsPipe'-'-GT-Unds'"), hook{}("MAP.concat")]
  hooked-symbol LblMap'Coln'lookupOrDefault{}(SortMap{}, SortKItem{}, SortKItem{}) : SortKItem{} [function{}(), functional{}(), total{}(), hook{}("MAP.lookupOrDefault")]
  hooked-symbol Lblvalues{}(SortMap{}) : SortList{} [function{}(), hook{}("MAP.values")]

  symbol LblmapOr{}(SortKItem{}, SortMap{}) : SortMap{} [function{}(), functional{}(), total{}()]
  symbol LblidxIn{}(SortMap{}, SortAttrFact{}) : SortMap{} [function{}(), functional{}(), total{}()]
  symbol LbljsonHookIn{}(SortList{}) : SortBool{} [function{}(), functional{}(), total{}()]

  // idxIn(At, X) => mapOr(At [ attrIdx(X) ] orDefault .Map, .Map)
  axiom{R} \implies{R}(
    \top{R}(),
    \equals{SortMap{}, R}(
      LblidxIn{}(VarAt:SortMap{}, VarX:SortAttrFact{}),
      \and{SortMap{}}(
        LblmapOr{}(
          LblMap'Coln'lookupOrDefault{}(
            VarAt:SortMap{},
            LblattrIdx{}(VarX:SortAttrFact{}),
            inj{SortMap{}, SortKItem{}}(Lbl'Stop'Map{}())
          ),
          Lbl'Stop'Map{}()
        ),
        \top{SortMap{}}()
      )
    )
  ) []

  // mapOr(M:Map, _) => M
  axiom{R} \implies{R}(
    \and{R}(
      \top{R}(),
      \and{R}(
        \in{SortKItem{}, R}(X0:SortKItem{}, inj{SortMap{}, SortKItem{}}(VarM:SortMap{})),
        \in{SortMap{}, R}(X1:SortMap{}, VarD:SortMap{})
      )
    ),
    \equals{SortMap{}, R}(
      LblmapOr{}(X0:SortKItem{}, X1:SortMap{}),
      \and{SortMap{}}(VarM:SortMap{}, \top{SortMap{}}())
    )
  ) []

  // mapOr(_, D) => D [owise]
  axiom{R} \implies{R}(
    \top{R}(),
    \equals{SortMap{}, R}(
      LblmapOr{}(VarX:SortKItem{}, VarD:SortMap{}),
      \and{SortMap{}}(VarD:SortMap{}, \top{SortMap{}}())
    )
  ) [owise{}()]

  // jsonHookIn(.List) => false
  axiom{R} \implies{R}(
    \and{R}(
      \top{R}(),
      \in{SortList{}, R}(X0:SortList{}, Lbl'Stop'List{}())
    ),
    \equals{SortBool{}, R}(
      LbljsonHookIn{}(X0:SortList{}),
      \and{SortBool{}}(\dv{SortBool{}}("false"), \top{SortBool{}}())
    )
  ) []

  // jsonHookIn(ListItem(S:String) L) => (S ==String "JSON.json2string") orBool jsonHookIn(L)
  axiom{R} \implies{R}(
    \and{R}(
      \top{R}(),
      \in{SortList{}, R}(
        X0:SortList{},
        Lbl'Unds'List'Unds'{}(
          LblListItem{}(inj{SortString{}, SortKItem{}}(VarS:SortString{})),
          VarL:SortList{}
        )
      )
    ),
    \equals{SortBool{}, R}(
      LbljsonHookIn{}(X0:SortList{}),
      \and{SortBool{}}(
        Lbl'Unds'orBool'Unds'{}(
          Lbl'UndsEqlsEqls'String'Unds'{}(VarS:SortString{}, \dv{SortString{}}("JSON.json2string")),
          LbljsonHookIn{}(VarL:SortList{})
        ),
        \top{SortBool{}}()
      )
    )
  ) []

  // jsonHookIn(ListItem(_) L) => jsonHookIn(L) [owise]
  axiom{R} \implies{R}(
    \and{R}(
      \top{R}(),
      \in{SortList{}, R}(
        X0:SortList{},
        Lbl'Unds'List'Unds'{}(LblListItem{}(VarItem:SortKItem{}), VarL:SortList{})
      )
    ),
    \equals{SortBool{}, R}(
      LbljsonHookIn{}(X0:SortList{}),
      \and{SortBool{}}(LbljsonHookIn{}(VarL:SortList{}), \top{SortBool{}}())
    )
  ) [owise{}()]

  // Direct test: <k> testDirectEmpty() => done(jsonHookIn(values(.Map))) </k>
  axiom{} \rewrites{SortGeneratedTopCell{}}(
    Lbl'-LT-'generatedTop'-GT-'{}(
      Lbl'-LT-'k'-GT-'{}(kseq{}(LbltestDirectEmpty{}(), dotk{}())),
      VarAtCell:SortAtCell{}
    ),
    Lbl'-LT-'generatedTop'-GT-'{}(
      Lbl'-LT-'k'-GT-'{}(kseq{}(Lbldone{}(LbljsonHookIn{}(Lblvalues{}(Lbl'Stop'Map{}()))), dotk{}())),
      VarAtCell:SortAtCell{}
    )
  ) []

  // Cell attribute-map test: <k> testCellIdx() => done(jsonHookIn(values(idxIn(At, hookIdx)))) </k> <at> At </at>
  axiom{} \rewrites{SortGeneratedTopCell{}}(
    Lbl'-LT-'generatedTop'-GT-'{}(
      Lbl'-LT-'k'-GT-'{}(kseq{}(LbltestCellIdx{}(), dotk{}())),
      Lbl'-LT-'at'-GT-'{}(VarAt:SortMap{})
    ),
    Lbl'-LT-'generatedTop'-GT-'{}(
      Lbl'-LT-'k'-GT-'{}(kseq{}(Lbldone{}(LbljsonHookIn{}(Lblvalues{}(LblidxIn{}(VarAt:SortMap{}, LblhookIdx{}())))), dotk{}())),
      Lbl'-LT-'at'-GT-'{}(VarAt:SortMap{})
    )
  ) []
endmodule
[]
"#;

fn run_case(engine: &NativeSymbolicEngine, init_kore: &str) -> String {
    let init = parse_pattern(init_kore).expect("valid initial KORE pattern");
    let request = RunRequest {
        initial: init,
        search_mode: SearchMode::SinglePath,
        budget: ExecutionBudget {
            max_steps: Some(16),
            max_polls: Some(10_000),
            ..ExecutionBudget::default()
        },
        reading_policy: ReadingPolicy::default(),
        coverage: None,
        state_matches: Vec::new(),
    };
    let telemetry = NullTelemetrySink;
    let outcome = engine
        .run(&request, &telemetry)
        .expect("execution must succeed");
    assert_eq!(outcome.stop_reason, StopReason::Finished);
    assert_eq!(outcome.states.len(), 1);
    outcome.states[0].to_string()
}

#[test]
fn map_values_walk_reaches_dot_list_and_respects_t451_order() {
    let def = parse_definition(MAP_VALUES_WALK_KORE).expect("definition parses");
    let engine = NativeSymbolicEngine::from_kore_definition(
        &def,
        "MAP-VALUES-WALK",
        Arc::new(RuntimeConfig {
            smt_mode: SmtMode::Disabled,
            ..RuntimeConfig::default()
        }),
    )
    .expect("engine initializes");

    // 1. Direct values(.Map) walked by jsonHookIn reaches its `.List` rule -> false.
    let direct_empty = run_case(
        &engine,
        r"Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(LbltestDirectEmpty{}(), dotk{}())), Lbl'-LT-'at'-GT-'{}(Lbl'Stop'Map{}()))",
    );
    assert!(
        direct_empty.contains(r#"Lbldone{}(\dv{SortBool{}}("false"))"#),
        "values(.Map) must reach .List rule and return false, got: {direct_empty}"
    );

    // 2. Empty <at> cell (attrIdx(hookIdx) absent): idxIn(At, hookIdx) -> .Map -> .List -> false.
    let absent_idx = run_case(
        &engine,
        r"Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(LbltestCellIdx{}(), dotk{}())), Lbl'-LT-'at'-GT-'{}(Lbl'UndsPipe'-'-GT-Unds'{}(LblattrIdx{}(LblbareIdx{}()), inj{SortMap{}, SortKItem{}}(Lbl'Stop'Map{}()))))",
    );
    assert!(
        absent_idx.contains(r#"Lbldone{}(\dv{SortBool{}}("false"))"#),
        "values(idxIn(At, hookIdx)) with absent hookIdx must reach .List rule, got: {absent_idx}"
    );

    // 3. Explicit empty hookIdx stored in <at> alongside another index entry -> .List -> false.
    let explicit_empty_idx = run_case(
        &engine,
        r"Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(LbltestCellIdx{}(), dotk{}())), Lbl'-LT-'at'-GT-'{}(Lbl'Unds'Map'Unds'{}(Lbl'UndsPipe'-'-GT-Unds'{}(LblattrIdx{}(LblbareIdx{}()), inj{SortMap{}, SortKItem{}}(Lbl'Stop'Map{}())), Lbl'UndsPipe'-'-GT-Unds'{}(LblattrIdx{}(LblhookIdx{}()), inj{SortMap{}, SortKItem{}}(Lbl'Stop'Map{}())))))",
    );
    assert!(
        explicit_empty_idx.contains(r#"Lbldone{}(\dv{SortBool{}}("false"))"#),
        "values(idxIn(At, hookIdx)) with explicit .Map must reach .List rule, got: {explicit_empty_idx}"
    );

    // 4. Non-empty singleton map with matching hook -> ListItem("JSON.json2string") .List -> true.
    let single_json = run_case(
        &engine,
        r#"Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(LbltestCellIdx{}(), dotk{}())), Lbl'-LT-'at'-GT-'{}(Lbl'UndsPipe'-'-GT-Unds'{}(LblattrIdx{}(LblhookIdx{}()), inj{SortMap{}, SortKItem{}}(Lbl'UndsPipe'-'-GT-Unds'{}(LblsymKey{}(\dv{SortString{}}("j2s")), inj{SortString{}, SortKItem{}}(\dv{SortString{}}("JSON.json2string")))))))"#,
    );
    assert!(
        single_json.contains(r#"Lbldone{}(\dv{SortBool{}}("true"))"#),
        "values(singleton JSON hook) must evaluate to true, got: {single_json}"
    );

    // 5. Non-empty singleton map with non-JSON hook -> walks ListItem("INT.Int"), recurses to .List -> false.
    let single_int = run_case(
        &engine,
        r#"Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(LbltestCellIdx{}(), dotk{}())), Lbl'-LT-'at'-GT-'{}(Lbl'UndsPipe'-'-GT-Unds'{}(LblattrIdx{}(LblhookIdx{}()), inj{SortMap{}, SortKItem{}}(Lbl'UndsPipe'-'-GT-Unds'{}(LblsymKey{}(\dv{SortString{}}("i")), inj{SortString{}, SortKItem{}}(\dv{SortString{}}("INT.Int")))))))"#,
    );
    assert!(
        single_int.contains(r#"Lbldone{}(\dv{SortBool{}}("false"))"#),
        "values(singleton INT hook) must recurse to .List and return false, got: {single_int}"
    );

    // 6. Non-empty 2-entry map with identical values -> order uniquely determined -> walks to .List -> false.
    let two_same = run_case(
        &engine,
        r#"Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(LbltestCellIdx{}(), dotk{}())), Lbl'-LT-'at'-GT-'{}(Lbl'UndsPipe'-'-GT-Unds'{}(LblattrIdx{}(LblhookIdx{}()), inj{SortMap{}, SortKItem{}}(Lbl'Unds'Map'Unds'{}(Lbl'UndsPipe'-'-GT-Unds'{}(LblsymKey{}(\dv{SortString{}}("a")), inj{SortString{}, SortKItem{}}(\dv{SortString{}}("INT.Int"))), Lbl'UndsPipe'-'-GT-Unds'{}(LblsymKey{}(\dv{SortString{}}("b")), inj{SortString{}, SortKItem{}}(\dv{SortString{}}("INT.Int"))))))))"#,
    );
    assert!(
        two_same.contains(r#"Lbldone{}(\dv{SortBool{}}("false"))"#),
        "values(two entries with equal values) must evaluate to false, got: {two_same}"
    );

    // 7. Non-empty 2-entry map with distinct values -> MAP.values stays symbolic because
    //    collection member iteration order is unspecified, leaving jsonHookIn(values(...)) unevaluated.
    let two_diff = run_case(
        &engine,
        r#"Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(LbltestCellIdx{}(), dotk{}())), Lbl'-LT-'at'-GT-'{}(Lbl'UndsPipe'-'-GT-Unds'{}(LblattrIdx{}(LblhookIdx{}()), inj{SortMap{}, SortKItem{}}(Lbl'Unds'Map'Unds'{}(Lbl'UndsPipe'-'-GT-Unds'{}(LblsymKey{}(\dv{SortString{}}("a")), inj{SortString{}, SortKItem{}}(\dv{SortString{}}("JSON.json2string"))), Lbl'UndsPipe'-'-GT-Unds'{}(LblsymKey{}(\dv{SortString{}}("b")), inj{SortString{}, SortKItem{}}(\dv{SortString{}}("INT.add"))))))))"#,
    );
    assert!(
        two_diff.contains("Lbldone{}(LbljsonHookIn{}(Lblvalues{"),
        "values(two entries with distinct values) must stay symbolic per t451, got: {two_diff}"
    );
}
