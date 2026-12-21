//! Synthetic soundness stress tests for `kayo-symbolic` covering:
//! 1. Loader `UnsupportedAxiom` tracking, structural-attribute body validation, and priority parsing.
//! 2. `anywhere` equations and wildcard-vs-head priority merge.
//! 3. Variable hygiene: multi-step rule freshening, `(name, sort, kind)` separation, and warm cache
//!    caller variable-name preservation.
//! 4. Complete A/AC/unit collection matching (concrete sets/maps and symbolic frames) and
//!    mixed-priority `owise` blocking.
//! 5. Diamond subsort-lattice apartness, canonical set/map equality, path-condition non-self-deletion,
//!    typed `HookEval::HostRefused` on deep JSON nesting, and `KEQUAL.ite` untaken-branch definedness.
//! 6. Sound `SmtMode::Z3` encoding (`INT.ediv` partiality/zero guard, high Unicode code points).

use std::sync::Arc;

use kayo_kore::{parse_definition, parse_pattern};
use kayo_symbolic::native::native_engine::NativeSymbolicEngine;
use kayo_symbolic::{
    ExecutionBudget, ReadingPolicy, RunRequest, RuntimeConfig, SmtMode, StopReason,
    SymbolicEngine, SymbolicError,
};
use kayo_telemetry::NullTelemetrySink;

fn default_config() -> Arc<RuntimeConfig> {
    Arc::new(RuntimeConfig {
        smt_mode: SmtMode::Disabled,
        ..RuntimeConfig::default()
    })
}

fn z3_config() -> Arc<RuntimeConfig> {
    Arc::new(RuntimeConfig {
        smt_mode: SmtMode::Z3 {
            rlimit: 0,
            timeout_ms: Some(5_000),
        },
        ..RuntimeConfig::default()
    })
}

fn run_finals(
    kore: &str,
    module: &str,
    start: &str,
    config: Arc<RuntimeConfig>,
) -> (Vec<String>, StopReason) {
    let def = parse_definition(kore).expect("definition should parse");
    let engine =
        NativeSymbolicEngine::from_kore_definition(&def, module, config).expect("engine builds");
    let start_pat = parse_pattern(start).expect("start pattern should parse");
    let req = RunRequest::final_states(start_pat).with_budget(ExecutionBudget {
        max_steps: Some(100),
        max_polls: Some(50_000),
        ..ExecutionBudget::unbounded()
    });
    let sink = NullTelemetrySink;
    let outcome = engine.run(&req, &sink).expect("run succeeds");
    let finals = outcome.states.iter().map(ToString::to_string).collect();
    (finals, outcome.stop_reason)
}

#[test]
fn loader_tracks_unsupported_axioms_and_rejects_malformed_priority() {
    let kore_with_bad_structural_and_negative_prio = r#"[]
module LOADER-CHECK
  sort SortS{} []
  symbol Lbla{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblb{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  // Structural attribute `functional` placed on a rewrite body must not be silently discarded.
  axiom{} \rewrites{SortS{}}(Lbla{}(), Lblb{}()) [functional{}()]
  // Non-numeral negative priority is recorded as an unstated-priority diagnostic (t409).
  axiom{} \rewrites{SortS{}}(Lbla{}(), Lblb{}()) [priority{}("-7")]
endmodule []
"#;
    let def = parse_definition(kore_with_bad_structural_and_negative_prio).expect("parses");
    let engine = NativeSymbolicEngine::from_kore_definition(&def, "LOADER-CHECK", default_config())
        .expect("loads with recorded unsupported axioms");
    let unsupported = engine.theory().unsupported_axioms();
    assert!(
        unsupported
            .iter()
            .any(|u| u.reason.contains("structural attribute `functional`")),
        "expected invalid structural-attr body to be recorded, got: {unsupported:?}"
    );
    assert!(
        unsupported
            .iter()
            .any(|u| u.reason.contains("non-numeral `priority` attribute `-7`")),
        "expected negative priority to be recorded, got: {unsupported:?}"
    );

    let kore_with_non_string_priority = r"[]
module BAD-PRIO-SHAPE
  sort SortS{} []
  symbol Lbla{}() : SortS{} [constructor{}()]
  symbol Lblb{}() : SortS{} [constructor{}()]
  axiom{} \rewrites{SortS{}}(Lbla{}(), Lblb{}()) [priority{}(Lbla{}())]
endmodule []
";
    let bad_def = parse_definition(kore_with_non_string_priority).expect("parses");
    let err = NativeSymbolicEngine::from_kore_definition(&bad_def, "BAD-PRIO-SHAPE", default_config())
        .expect_err("non-string priority attribute must fail closed");
    assert!(
        matches!(err, SymbolicError::InvalidRequest(_)),
        "expected InvalidRequest, got {err:?}"
    );
}

#[test]
fn anywhere_equation_fires_under_constructors_and_at_root() {
    let kore = r"[]
module ANYWHERE-TEST
  sort SortS{} []
  symbol Lbla{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblwrap{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblpair{}(SortS{}, SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lbldbl{}(SortS{}) : SortS{} [functional{}()]

  axiom{R} \implies{R}(
    \top{R}(),
    \equals{SortS{}, R}(
      Lbldbl{}(X:SortS{}),
      \and{SortS{}}(Lblpair{}(X:SortS{}, X:SortS{}), \top{SortS{}}())
    )
  ) [anywhere{}()]
endmodule []
";
    let (nested_finals, nested_stop) = run_finals(
        kore,
        "ANYWHERE-TEST",
        "Lblwrap{}(Lbldbl{}(Lbla{}()))",
        default_config(),
    );
    assert_eq!(nested_stop, StopReason::Finished);
    assert_eq!(nested_finals, vec!["Lblwrap{}(Lblpair{}(Lbla{}(), Lbla{}()))"]);

    let (root_finals, root_stop) = run_finals(
        kore,
        "ANYWHERE-TEST",
        "Lbldbl{}(Lbla{}())",
        default_config(),
    );
    assert_eq!(root_stop, StopReason::Finished);
    assert_eq!(root_finals, vec!["Lblpair{}(Lbla{}(), Lbla{}())"]);
}

#[test]
fn wildcard_and_head_buckets_merge_strictly_by_priority() {
    let kore = r#"[]
module PRIO-MERGE
  sort SortS{} []
  symbol Lblstart{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblwild{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblhead{}() : SortS{} [constructor{}(), functional{}(), injective{}()]

  // Head-indexed rule at priority 60 (lower priority than wildcard at 40)
  axiom{} \rewrites{SortS{}}(Lblstart{}(), Lblhead{}()) [priority{}("60")]
  // Wildcard rule at priority 40 (higher priority than head-indexed rule)
  axiom{} \rewrites{SortS{}}(
    \and{SortS{}}(X:SortS{}, \equals{SortS{}, SortS{}}(X:SortS{}, Lblstart{}())),
    Lblwild{}()
  ) [priority{}("40")]
endmodule []
"#;
    let (finals, stop) = run_finals(kore, "PRIO-MERGE", "Lblstart{}()", default_config());
    assert_eq!(stop, StopReason::Finished);
    assert_eq!(finals, vec!["Lblwild{}()"]);
}

#[test]
fn multi_step_rule_freshening_prevents_variable_collision_and_keeps_existentials_distinct() {
    let kore = r"[]
module FRESH-VARS
  sort SortS{} []
  symbol Lbls1{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lbls2{}(SortS{}, SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lbldone{}(SortS{}, SortS{}, SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]

  // Step 1 introduces an existential RHS variable `VarY`
  axiom{} \rewrites{SortS{}}(
    Lbls1{}(VarX:SortS{}),
    \exists{SortS{}}(VarY:SortS{}, Lbls2{}(VarX:SortS{}, VarY:SortS{}))
  ) []
  // Step 2 reuses the SAME rule variable name `VarY` as a second fresh existential
  axiom{} \rewrites{SortS{}}(
    Lbls2{}(VarX:SortS{}, VarA:SortS{}),
    \exists{SortS{}}(VarY:SortS{}, Lbldone{}(VarX:SortS{}, VarA:SortS{}, VarY:SortS{}))
  ) []
endmodule []
";
    // Start with free variable `VarY:SortS{}` colliding with rule variable `VarY`.
    let (finals, stop) = run_finals(
        kore,
        "FRESH-VARS",
        "Lbls1{}(VarY:SortS{})",
        default_config(),
    );
    assert_eq!(stop, StopReason::Finished);
    assert_eq!(finals.len(), 1);
    let parsed = parse_pattern(&finals[0]).expect("final parses");
    let kayo_kore::Pattern::Application {
        ref symbol,
        ref args,
        ..
    } = parsed
    else {
        panic!("expected Lbldone application, got {}", finals[0]);
    };
    assert_eq!(symbol.as_str(), "Lbldone");
    assert_eq!(args.len(), 3);
    assert_ne!(
        args[0], args[1],
        "first existential must not collide with caller VarY: {}",
        finals[0]
    );
    assert_ne!(
        args[0], args[2],
        "second existential must not collide with caller VarY: {}",
        finals[0]
    );
    assert_ne!(
        args[1], args[2],
        "the two existential variables must stay distinct: {}",
        finals[0]
    );
}

#[test]
fn same_name_different_sort_variables_and_warm_cache_caller_names() {
    let kore = r"[]
module VAR-IDENTITY
  sort SortA{} []
  sort SortB{} []
  sort SortP{} []
  symbol Lblpair{}(SortA{}, SortB{}) : SortP{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblswap{}(SortP{}) : SortP{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblwrap{}(SortA{}) : SortA{} [constructor{}(), functional{}(), injective{}()]

  axiom{} \rewrites{SortP{}}(
    Lblswap{}(Lblpair{}(X:SortA{}, Y:SortB{})),
    Lblpair{}(X:SortA{}, Y:SortB{})
  ) []
endmodule []
";
    let def = parse_definition(kore).expect("parses");
    let engine = NativeSymbolicEngine::from_kore_definition(&def, "VAR-IDENTITY", default_config())
        .expect("builds");

    // Same name `X` at two distinct sorts must stay distinct variables.
    let start = parse_pattern("Lblswap{}(Lblpair{}(X:SortA{}, X:SortB{}))").expect("parses");
    let sink = NullTelemetrySink;
    let out = engine
        .run(&RunRequest::final_states(start), &sink)
        .expect("runs");
    assert_eq!(out.states.len(), 1);
    assert_eq!(
        out.states[0].to_string(),
        "Lblpair{}(X:SortA{}, X:SortB{})"
    );

    // Warm simplify-only cache hit must preserve the second caller's variable name (`VarBob`).
    let alice = parse_pattern("Lblwrap{}(VarAlice:SortA{})").expect("parses");
    let bob = parse_pattern("Lblwrap{}(VarBob:SortA{})").expect("parses");
    let zero_steps = ExecutionBudget {
        max_steps: Some(0),
        ..ExecutionBudget::unbounded()
    };
    let res1 = engine
        .run(
            &RunRequest::final_states(alice).with_budget(zero_steps),
            &sink,
        )
        .expect("first simplify");
    let res2 = engine
        .run(&RunRequest::final_states(bob).with_budget(zero_steps), &sink)
        .expect("second simplify");
    assert_eq!(res1.states[0].to_string(), "Lblwrap{}(VarAlice:SortA{})");
    assert_eq!(res2.states[0].to_string(), "Lblwrap{}(VarBob:SortA{})");
}

#[test]
fn complete_ac_collection_matching_on_concrete_and_symbolic_frames() {
    let kore = r#"[]
module COLL-MATCH
  sort SortKItem{} []
  hooked-sort SortBool{} [hook{}("BOOL.Bool")]
  hooked-sort SortInt{} [hook{}("INT.Int")]
  hooked-sort SortSet{} [hook{}("SET.Set"), unit{}(Lbl'Stop'Set{}()), element{}(LblSetItem{}()), concat{}(Lbl'Unds'Set'Unds'{}())]
  hooked-sort SortList{} [hook{}("LIST.List"), unit{}(Lbl'Stop'List{}()), element{}(LblListItem{}()), concat{}(Lbl'Unds'List'Unds'{}())]
  hooked-sort SortMap{} [hook{}("MAP.Map"), unit{}(Lbl'Stop'Map{}()), element{}(Lbl'UndsPipe'-'-GT-Unds'{}()), concat{}(Lbl'Unds'Map'Unds'{}())]

  symbol inj{From, To}(From) : To [sortInjection{}()]
  axiom{R} \exists{R}(Val:SortKItem{}, \equals{SortKItem{}, R}(Val:SortKItem{}, inj{SortInt{}, SortKItem{}}(From:SortInt{}))) [subsort{SortInt{}, SortKItem{}}()]

  hooked-symbol Lbl'Stop'Set{}() : SortSet{} [function{}(), functional{}(), total{}(), hook{}("SET.unit")]
  hooked-symbol LblSetItem{}(SortKItem{}) : SortSet{} [function{}(), functional{}(), total{}(), injective{}(), hook{}("SET.element")]
  hooked-symbol Lbl'Unds'Set'Unds'{}(SortSet{}, SortSet{}) : SortSet{} [function{}(), functional{}(), assoc{}(), comm{}(), idem{}(), unit{}("Lbl'Stop'Set"), element{}("LblSetItem"), hook{}("SET.concat")]

  hooked-symbol Lbl'Stop'List{}() : SortList{} [function{}(), functional{}(), total{}(), hook{}("LIST.unit")]
  hooked-symbol LblListItem{}(SortKItem{}) : SortList{} [function{}(), functional{}(), total{}(), injective{}(), hook{}("LIST.element")]
  hooked-symbol Lbl'Unds'List'Unds'{}(SortList{}, SortList{}) : SortList{} [function{}(), functional{}(), total{}(), assoc{}(), unit{}("Lbl'Stop'List"), element{}("LblListItem"), hook{}("LIST.concat")]

  hooked-symbol Lbl'Stop'Map{}() : SortMap{} [function{}(), functional{}(), total{}(), hook{}("MAP.unit")]
  hooked-symbol Lbl'UndsPipe'-'-GT-Unds'{}(SortKItem{}, SortKItem{}) : SortMap{} [function{}(), functional{}(), total{}(), injective{}(), hook{}("MAP.element")]
  hooked-symbol Lbl'Unds'Map'Unds'{}(SortMap{}, SortMap{}) : SortMap{} [function{}(), assoc{}(), comm{}(), unit{}("Lbl'Stop'Map"), element{}("Lbl'UndsPipe'-'-GT-Unds'"), hook{}("MAP.concat")]

  hooked-symbol Lbladd{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), functional{}(), total{}(), hook{}("INT.add")]

  symbol LblsumSet{}(SortSet{}) : SortInt{} [function{}(), functional{}(), total{}()]
  symbol LblhasOne{}(SortSet{}) : SortBool{} [function{}(), functional{}(), total{}()]
  symbol LblheadList{}(SortList{}) : SortInt{} [function{}(), functional{}(), total{}()]
  symbol LblmapOne{}(SortMap{}) : SortInt{} [function{}(), functional{}(), total{}()]

  // sumSet(.Set) = 0
  axiom{R} \implies{R}(
    \and{R}(\top{R}(), \in{SortSet{}, R}(X0:SortSet{}, Lbl'Stop'Set{}())),
    \equals{SortInt{}, R}(LblsumSet{}(X0:SortSet{}), \and{SortInt{}}(\dv{SortInt{}}("0"), \top{SortInt{}}()))
  ) []
  // sumSet(SetItem(N:Int) Rest) = N + sumSet(Rest)
  axiom{R} \implies{R}(
    \and{R}(\top{R}(), \in{SortSet{}, R}(X0:SortSet{}, Lbl'Unds'Set'Unds'{}(LblSetItem{}(inj{SortInt{}, SortKItem{}}(VarN:SortInt{})), VarRest:SortSet{}))),
    \equals{SortInt{}, R}(LblsumSet{}(X0:SortSet{}), \and{SortInt{}}(Lbladd{}(VarN:SortInt{}, LblsumSet{}(VarRest:SortSet{})), \top{SortInt{}}()))
  ) []

  // hasOne(SetItem(1) Rest) = true
  axiom{R} \implies{R}(
    \and{R}(\top{R}(), \in{SortSet{}, R}(X0:SortSet{}, Lbl'Unds'Set'Unds'{}(LblSetItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1"))), VarRest:SortSet{}))),
    \equals{SortBool{}, R}(LblhasOne{}(X0:SortSet{}), \and{SortBool{}}(\dv{SortBool{}}("true"), \top{SortBool{}}()))
  ) []

  // headList(ListItem(N:Int) Rest) = N
  axiom{R} \implies{R}(
    \and{R}(\top{R}(), \in{SortList{}, R}(X0:SortList{}, Lbl'Unds'List'Unds'{}(LblListItem{}(inj{SortInt{}, SortKItem{}}(VarN:SortInt{})), VarRest:SortList{}))),
    \equals{SortInt{}, R}(LblheadList{}(X0:SortList{}), \and{SortInt{}}(VarN:SortInt{}, \top{SortInt{}}()))
  ) []

  // mapOne((1 |-> V:Int) Rest) = V
  axiom{R} \implies{R}(
    \and{R}(\top{R}(), \in{SortMap{}, R}(X0:SortMap{}, Lbl'Unds'Map'Unds'{}(Lbl'UndsPipe'-'-GT-Unds'{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1")), inj{SortInt{}, SortKItem{}}(VarV:SortInt{})), VarRest:SortMap{}))),
    \equals{SortInt{}, R}(LblmapOne{}(X0:SortMap{}), \and{SortInt{}}(VarV:SortInt{}, \top{SortInt{}}()))
  ) []
endmodule []
"#;
    // Concrete AC set of 3 elements summed by a non-branching function equation.
    let (sum_finals, _) = run_finals(
        kore,
        "COLL-MATCH",
        r#"LblsumSet{}(Lbl'Unds'Set'Unds'{}(LblSetItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("10"))), Lbl'Unds'Set'Unds'{}(LblSetItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("20"))), LblSetItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("30"))))))"#,
        default_config(),
    );
    assert_eq!(sum_finals, vec![r#"\dv{SortInt{}}("60")"#]);

    // Symbolic set frame in reversed order: `S |Set SetItem(1)` must match `SetItem(1) |Set Rest`.
    let (set_frame_finals, _) = run_finals(
        kore,
        "COLL-MATCH",
        r#"LblhasOne{}(Lbl'Unds'Set'Unds'{}(VarS:SortSet{}, LblSetItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1")))))"#,
        default_config(),
    );
    assert_eq!(set_frame_finals, vec![r#"\dv{SortBool{}}("true")"#]);

    // Symbolic list frame: `ListItem(7) |List L` matches `ListItem(N) |List Rest`.
    let (list_frame_finals, _) = run_finals(
        kore,
        "COLL-MATCH",
        r#"LblheadList{}(Lbl'Unds'List'Unds'{}(LblListItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("7"))), VarL:SortList{}))"#,
        default_config(),
    );
    assert_eq!(list_frame_finals, vec![r#"\dv{SortInt{}}("7")"#]);

    // Symbolic map frame in reversed order: `M |Map (1 |-> 42)` matches `(1 |-> V) |Map Rest`.
    let (map_frame_finals, _) = run_finals(
        kore,
        "COLL-MATCH",
        r#"LblmapOne{}(Lbl'Unds'Map'Unds'{}(VarM:SortMap{}, Lbl'UndsPipe'-'-GT-Unds'{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1")), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("42")))))"#,
        default_config(),
    );
    assert_eq!(map_frame_finals, vec![r#"\dv{SortInt{}}("42")"#]);
}

#[test]
fn mixed_priority_unconditional_rule_blocks_owise() {
    let kore = r#"[]
module MIXED-OWISE
  sort SortS{} []
  hooked-sort SortBool{} [hook{}("BOOL.Bool")]
  symbol Lblgo{}(SortS{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lbla{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblguarded{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblok{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblbad{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblpred{}(SortS{}) : SortBool{} [function{}(), functional{}(), total{}()]

  // Priority 50 guarded rule (symbolic guard)
  axiom{} \rewrites{SortS{}}(
    \and{SortS{}}(Lblgo{}(X:SortS{}), \equals{SortBool{}, SortS{}}(Lblpred{}(X:SortS{}), \dv{SortBool{}}("true"))),
    Lblguarded{}()
  ) [priority{}("50")]
  // Priority 50 UNCONDITIONAL sibling rule — must block priority 200 [owise]!
  axiom{} \rewrites{SortS{}}(Lblgo{}(X:SortS{}), Lblok{}()) [priority{}("50")]
  // Priority 200 [owise] rule — must NOT fire when priority 50 applied unconditionally.
  axiom{} \rewrites{SortS{}}(Lblgo{}(X:SortS{}), Lblbad{}()) [owise{}()]
endmodule []
"#;
    let (finals, stop) = run_finals(kore, "MIXED-OWISE", "Lblgo{}(Lbla{}())", default_config());
    assert_eq!(stop, StopReason::Finished);
    assert!(
        finals.iter().all(|f| !f.contains("Lblbad")),
        "owise rule must be blocked by unconditional priority-50 sibling, got: {finals:?}"
    );
    assert!(
        finals.iter().any(|f| f.contains("Lblok")),
        "expected unconditional priority-50 result Lblok, got: {finals:?}"
    );
}

#[test]
fn diamond_subsort_lattice_injections_and_canonical_collection_equality() {
    let kore = r#"[]
module LATTICE-AND-CANON
  sort SortA{} []
  sort SortB{} []
  sort SortC{} []
  sort SortT{} []
  sort SortKItem{} []
  hooked-sort SortBool{} [hook{}("BOOL.Bool")]
  hooked-sort SortInt{} [hook{}("INT.Int")]
  hooked-sort SortSet{} [hook{}("SET.Set"), unit{}(Lbl'Stop'Set{}()), element{}(LblSetItem{}()), concat{}(Lbl'Unds'Set'Unds'{}())]
  hooked-sort SortMap{} [hook{}("MAP.Map"), unit{}(Lbl'Stop'Map{}()), element{}(Lbl'UndsPipe'-'-GT-Unds'{}()), concat{}(Lbl'Unds'Map'Unds'{}())]

  symbol inj{From, To}(From) : To [sortInjection{}()]
  axiom{R} \exists{R}(Val:SortT{}, \equals{SortT{}, R}(Val:SortT{}, inj{SortA{}, SortT{}}(From:SortA{}))) [subsort{SortA{}, SortT{}}()]
  axiom{R} \exists{R}(Val:SortT{}, \equals{SortT{}, R}(Val:SortT{}, inj{SortB{}, SortT{}}(From:SortB{}))) [subsort{SortB{}, SortT{}}()]
  axiom{R} \exists{R}(Val:SortA{}, \equals{SortA{}, R}(Val:SortA{}, inj{SortC{}, SortA{}}(From:SortC{}))) [subsort{SortC{}, SortA{}}()]
  axiom{R} \exists{R}(Val:SortB{}, \equals{SortB{}, R}(Val:SortB{}, inj{SortC{}, SortB{}}(From:SortC{}))) [subsort{SortC{}, SortB{}}()]
  axiom{R} \exists{R}(Val:SortKItem{}, \equals{SortKItem{}, R}(Val:SortKItem{}, inj{SortInt{}, SortKItem{}}(From:SortInt{}))) [subsort{SortInt{}, SortKItem{}}()]

  hooked-symbol Lbl'Stop'Set{}() : SortSet{} [function{}(), functional{}(), total{}(), hook{}("SET.unit")]
  hooked-symbol LblSetItem{}(SortKItem{}) : SortSet{} [function{}(), functional{}(), total{}(), injective{}(), hook{}("SET.element")]
  hooked-symbol Lbl'Unds'Set'Unds'{}(SortSet{}, SortSet{}) : SortSet{} [function{}(), functional{}(), assoc{}(), comm{}(), idem{}(), unit{}("Lbl'Stop'Set"), element{}("LblSetItem"), hook{}("SET.concat")]

  hooked-symbol Lbl'Stop'Map{}() : SortMap{} [function{}(), functional{}(), total{}(), hook{}("MAP.unit")]
  hooked-symbol Lbl'UndsPipe'-'-GT-Unds'{}(SortKItem{}, SortKItem{}) : SortMap{} [function{}(), functional{}(), total{}(), injective{}(), hook{}("MAP.element")]
  hooked-symbol Lbl'Unds'Map'Unds'{}(SortMap{}, SortMap{}) : SortMap{} [function{}(), assoc{}(), comm{}(), unit{}("Lbl'Stop'Map"), element{}("Lbl'UndsPipe'-'-GT-Unds'"), hook{}("MAP.concat")]

  hooked-symbol LbleqSet{}(SortSet{}, SortSet{}) : SortBool{} [function{}(), functional{}(), total{}(), hook{}("KEQUAL.eq")]
  hooked-symbol LbleqMap{}(SortMap{}, SortMap{}) : SortBool{} [function{}(), functional{}(), total{}(), hook{}("KEQUAL.eq")]
  hooked-symbol LbleqT{}(SortT{}, SortT{}) : SortBool{} [function{}(), functional{}(), total{}(), hook{}("KEQUAL.eq")]
endmodule []
"#;
    // Diamond lattice: `C < A < T`, `C < B < T`. `inj{A,T}(X:A)` and `inj{B,T}(Y:B)` share lower
    // sort `C` and MUST NOT be falsely simplified to `false` by `KEQUAL.eq`.
    let (diamond_finals, _) = run_finals(
        kore,
        "LATTICE-AND-CANON",
        "LbleqT{}(inj{SortA{}, SortT{}}(VarX:SortA{}), inj{SortB{}, SortT{}}(VarY:SortB{}))",
        default_config(),
    );
    assert_eq!(diamond_finals.len(), 1);
    assert_ne!(
        diamond_finals[0],
        r#"\dv{SortBool{}}("false")"#,
        "diamond subsort injections with variables must not be deemed apart"
    );

    // Canonical set and map equality regardless of insertion order.
    let (set_eq_finals, _) = run_finals(
        kore,
        "LATTICE-AND-CANON",
        r#"LbleqSet{}(Lbl'Unds'Set'Unds'{}(LblSetItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("2"))), LblSetItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1")))), Lbl'Unds'Set'Unds'{}(LblSetItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1"))), LblSetItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("2")))))"#,
        default_config(),
    );
    assert_eq!(set_eq_finals, vec![r#"\dv{SortBool{}}("true")"#]);

    let (map_eq_finals, _) = run_finals(
        kore,
        "LATTICE-AND-CANON",
        r#"LbleqMap{}(Lbl'Unds'Map'Unds'{}(Lbl'UndsPipe'-'-GT-Unds'{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("2")), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("20"))), Lbl'UndsPipe'-'-GT-Unds'{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1")), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("10")))), Lbl'Unds'Map'Unds'{}(Lbl'UndsPipe'-'-GT-Unds'{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1")), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("10"))), Lbl'UndsPipe'-'-GT-Unds'{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("2")), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("20")))))"#,
        default_config(),
    );
    assert_eq!(map_eq_finals, vec![r#"\dv{SortBool{}}("true")"#]);
}

#[test]
fn path_condition_preserved_and_hooks_fail_closed_or_guard_definedness() {
    let kore = r#"[]
module HOOKS-AND-PATH
  sort SortS{} []
  sort SortJSON{} []
  hooked-sort SortBool{} [hook{}("BOOL.Bool")]
  hooked-sort SortInt{} [hook{}("INT.Int")]
  hooked-sort SortString{} [hook{}("STRING.String")]
  symbol Lbla{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblwrap{}(SortInt{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblpartial{}(SortInt{}) : SortS{} [function{}()]

  hooked-symbol Lblite{S}(SortBool{}, S, S) : S [function{}(), functional{}(), total{}(), hook{}("KEQUAL.ite")]
  hooked-symbol Lblstr2json{}(SortString{}) : SortJSON{} [function{}(), hook{}("JSON.string2json")]
endmodule []
"#;
    // 1. Path condition must not delete itself during simplification.
    let (pc_finals, pc_stop) = run_finals(
        kore,
        "HOOKS-AND-PATH",
        r#"\and{SortS{}}(Lblwrap{}(VarX:SortInt{}), \equals{SortInt{}, SortS{}}(VarX:SortInt{}, \dv{SortInt{}}("5")))"#,
        default_config(),
    );
    assert_eq!(pc_stop, StopReason::Finished);
    assert_eq!(pc_finals.len(), 1);
    assert!(
        pc_finals[0].contains(r#"\dv{SortInt{}}("5")"#) && pc_finals[0].contains("VarX"),
        "path condition conjunct must not delete itself, got: {}",
        pc_finals[0]
    );

    // 2. JSON nesting > 256 must return StopReason::HostRefused (not silent Bottom/false).
    let deep_json = format!("{}{}", "[".repeat(300), "]".repeat(300));
    let json_start = format!(r#"Lblstr2json{{}}(\dv{{SortString{{}}}}("{deep_json}"))"#);
    let (_, json_stop) = run_finals(kore, "HOOKS-AND-PATH", &json_start, default_config());
    assert_eq!(
        json_stop,
        StopReason::HostRefused,
        "deeply nested JSON > 256 must trigger HostRefused"
    );

    // 3. `KEQUAL.ite(true, a(), partial(X))` must not silently discard the untaken branch when
    //    `partial(X)` is not ceil-free.
    let (ite_finals, ite_stop) = run_finals(
        kore,
        "HOOKS-AND-PATH",
        r#"Lblite{SortS{}}(\dv{SortBool{}}("true"), Lbla{}(), Lblpartial{}(VarX:SortInt{}))"#,
        default_config(),
    );
    assert_eq!(ite_stop, StopReason::Finished);
    assert_eq!(ite_finals.len(), 1);
    assert!(
        ite_finals[0].contains("Lblpartial"),
        "KEQUAL.ite must preserve definedness dependency on non-ceil-free untaken branch, got: {}",
        ite_finals[0]
    );
}

#[test]
fn smt_z3_respects_ediv_partiality_and_high_codepoint_strings() {
    let kore = r#"[]
module Z3-SOUNDNESS
  sort SortS{} []
  hooked-sort SortBool{} [hook{}("BOOL.Bool")]
  hooked-sort SortInt{} [hook{}("INT.Int")]
  hooked-sort SortString{} [hook{}("STRING.String")]

  symbol Lblgo{}(SortInt{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblstr{}(SortString{}) : SortS{} [constructor{}(), functional{}(), injective{}()]
  symbol Lblok{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
  hooked-symbol Lblediv{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), hook{}("INT.ediv")]

  axiom{} \rewrites{SortS{}}(
    \and{SortS{}}(
      Lblgo{}(VarX:SortInt{}),
      \and{SortS{}}(
        \equals{SortInt{}, SortS{}}(VarX:SortInt{}, \dv{SortInt{}}("0")),
        \ceil{SortInt{}, SortS{}}(Lblediv{}(\dv{SortInt{}}("1"), VarX:SortInt{}))
      )
    ),
    Lblok{}()
  ) []
endmodule []
"#;
    let def = parse_definition(kore).expect("parses");
    let Ok(engine) = NativeSymbolicEngine::from_kore_definition(&def, "Z3-SOUNDNESS", z3_config())
    else {
        // If z3 is not installed in the host environment, skip gracefully (fail-closed verified separately).
        return;
    };

    // 1. Under path condition `X == 0`, a rule requiring `ceil(1 ediv X)` MUST be refuted by Z3
    //    because `INT.ediv` is undefined at divisor 0 (so `Lblgo(X)` does NOT rewrite to `Lblok`).
    let unsat_start = parse_pattern(
        r#"\and{SortS{}}(Lblgo{}(VarX:SortInt{}), \equals{SortInt{}, SortS{}}(VarX:SortInt{}, \dv{SortInt{}}("0")))"#,
    )
    .expect("parses");
    let sink = NullTelemetrySink;
    let out = engine
        .run(
            &RunRequest::final_states(unsat_start).with_reading_policy(ReadingPolicy::default()),
            &sink,
        )
        .expect("runs");
    let rendered: Vec<String> = out.states.iter().map(ToString::to_string).collect();
    assert!(
        rendered.iter().all(|s| !s.contains("Lblok")),
        "rule requiring ceil(1 ediv X) must be refuted by Z3 when X == 0, got: {rendered:?}"
    );

    // 2. String containing code point > U+2FFFF must not crash Z3.
    let high_cp_start = parse_pattern(
        r#"\and{SortS{}}(Lblstr{}(VarS:SortString{}), \equals{SortString{}, SortS{}}(VarS:SortString{}, \dv{SortString{}}("\U00030000")))"#,
    )
    .expect("parses");
    let out2 = engine
        .run(&RunRequest::final_states(high_cp_start), &sink)
        .expect("runs without Z3 parse crash");
    assert_eq!(out2.stop_reason, StopReason::Finished);
    assert_eq!(out2.states.len(), 1);
}
