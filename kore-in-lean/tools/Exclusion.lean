import tools.Controls

open KoreLean

private def binderChecks (text root start : String) : IO Unit := do
  let .ok x := Parser.request text root start [] | throw (IO.userError root)
  let [g, f] := x.signature.axioms.filter (fun a => (EquationOrder.lhs? a.body).isSome)
    | throw (IO.userError "expected two priority equations")
  let some lhs := EquationOrder.lhs? f.body | throw (IO.userError "missing target")
  let val := KSort.app "SortVal" []
  let arg := Pat.app ⟨"LblValInt", []⟩ [.var ⟨"I", .app "SortInt" [], false⟩]
  for (bound, free) in [("VarA", "VExcl0"), ("VExcl0", "VarA")] do
    let t := lhs.predicate
    let premise := Pat.bind .ex t ⟨bound, val, false⟩ (.top t)
    let body := Pat.bin .imp t premise (.cmp .eq val t (.app lhs.head [arg]) (.var ⟨free, val, false⟩))
    let some target := EquationOrder.lhs? body | throw (IO.userError "missing modified target")
    let some (.bind .ex _ v test) := EquationOrder.blocker? x.signature { f with body } target g
      | throw (IO.userError "missing existential blocker")
    unless v.ty == val && !(Schemas.keys body).any (·.name == v.name) && test.freeVars.contains v do
      throw (IO.userError "blocker reused a bound or right-side name")

def exclusionChecks : IO Unit := do
  let (text, root, start) ← readControl "c12975-priority-exclusion-cross-sort-var-capture"
  binderChecks text root start
  let value := Pat.app ⟨"LblValInt", []⟩ [.app ⟨"LblZero", []⟩ []]
  let expected := fun e => e == End.finals [value]
  check "cross-sort local" text root start [] expected
  let same := (text.replace "  sort SortInt{} []\n" "").replace "SortInt" "SortVal"
  check "same-sort local" same root start [] expected
  let overlap := text.replace "LblEval{}(LblWrap{}(VarA:SortVal{}))" "LblEval{}(VarA:SortVal{})"
  let overlap := overlap.replace "(VarA:SortVal{}, " "(LblWrap{}(VarA:SortVal{}), "
  check "priority 10 wins on overlap" overlap root start [] fun e =>
    e == .finals [.app ⟨"LblWrap", []⟩ [value]]
  let (text, root, start) ← readControl "c12976-stationary-fn-at-ruleless-sort"
  check "empty schedule at start sort" text root start [] fun e =>
    e == .finals [.app ⟨"LblValue", []⟩ []]
  let .ok x := Parser.request text root start [] | throw (IO.userError root)
  let compile := Backend.runtimeCompiler
  let some report := Exec.run compile x 200 | throw (IO.userError "no stationary report")
  unless Exec.verify compile x report && !Exec.verify compile x { report with answer := .finals [x.start] } do
    throw (IO.userError "stationary certificate replay")
  for rule in [r#"axiom{} \rewrites{SortVal{}}(LblValue{}(), \bottom{SortVal{}}()) []"#,
               r#"axiom{T} \rewrites{T}(X:T, \bottom{T}()) []"#] do
    let active := text.replace "endmodule" (rule ++ "\nendmodule")
    check "nonempty schedule at start sort" active root start [] fun e => e == .finals []
  let (text, root, start) ← readControl "c5551-eqoneway-owise-exists-below-not-one-way"
  check "written and synthesized exclusions" text root start [] fun e =>
    e matches .finals [.bin .conj .., .bin .conj ..]
