import KayoBridge
import KoreLean.Parser
open KayoBridge KayoBridge.GeneralSimExamples KoreLean

def checkEmission (root : System.FilePath) (rules : KoreRuleSet) : IO Unit := do
  let file := root / rules.machine / "definition.kore"
  let text ← IO.FS.readFile file
  let .ok d := Parser.definition text | throw <| IO.userError s!"parse failed for {file}"
  let sig := Signature.ofModule d "KAYO-MACHINE"
  unless sig.rules == [rules.emitted] do
    throw <| IO.userError s!"rewrite mismatch: {repr sig.rules} expected {repr rules.emitted}"
  for decl in rules.symbols do
    unless sig.declarations.contains decl do
      throw <| IO.userError s!"profile mismatch: {decl.name}"
  IO.println s!"{rules.machine} matches emitted rewrite and {rules.symbols.length} profiles"

def main (args : List String) : IO Unit := do
  let [root] := args | throw <| IO.userError "expected a directory containing one certify project per machine"
  for rules in [TokenBank.rules, DisjointStepper.rules, Guarded.rules, Utxo.rules, Sm83Coroutine.rules] do
    checkEmission root rules
