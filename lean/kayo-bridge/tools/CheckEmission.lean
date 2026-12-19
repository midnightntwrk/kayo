import examples.EqExamples
import KayoBridge
import KoreLean.Parser
open KayoBridge KayoBridge.GeneralSimExamples KoreLean

def checkEmission (root : System.FilePath) (rules : KoreRuleSet) (eqs : EmittedEqSet) : IO Unit := do
  let file := root / rules.machine / "definition.kore"
  let text ← IO.FS.readFile file
  let .ok d := Parser.definition text | throw <| IO.userError s!"parse failed for {file}"
  let sig := Signature.ofModule d "KAYO-MACHINE"
  unless sig.rules == [rules.emitted] do
    throw <| IO.userError s!"rewrite mismatch: {repr sig.rules} expected {repr rules.emitted}"
  for decl in rules.symbols do
    unless sig.declarations.contains decl do
      throw <| IO.userError s!"profile mismatch: {decl.name}"
  let formulas := sig.axioms
  let mut count := 0
  for decl in rules.symbols.filter (·.attrs == KoreRuleSet.fnAttrs) do
    unless eqs.any (fun g => g.name == decl.name) do
      throw <| IO.userError s!"missing equation group for {decl.name}"
  for g in eqs do
    if g.clauses.isEmpty then throw <| IO.userError s!"empty equation group for {g.name}"
    for e in g.clauses do
      let expected := e.formula g
      unless formulas.contains expected do
        throw <| IO.userError s!"{rules.machine} equation mismatch for {g.name}: {repr expected}"
      count := count + 1
  IO.println s!"{rules.machine} matches emitted rewrite, {rules.symbols.length} profiles and {count} equations"

def main (args : List String) : IO Unit := do
  let [root] := args | throw <| IO.userError "expected a directory containing one certify project per machine"
  for (rules, eqs) in [(TokenBank.rules, TokenBank.emittedEqs),
      (DisjointStepper.rules, DisjointStepper.emittedEqs), (Guarded.rules, Guarded.emittedEqs),
      (Utxo.rules, Utxo.emittedEqs), (Sm83Coroutine.rules, Sm83Coroutine.emittedEqs)] do
    checkEmission root rules eqs
