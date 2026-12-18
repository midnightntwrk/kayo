import KoreLean.ModelCheck
import KoreLean.Console
import KoreLean.Printer

open KoreLean

private def render : ModelCheck.Finding → String
  | .realized => "P3 yes"
  | .inconsistentProfile => "P3 no\nIncompatible readings or constructor requirements"
  | .emptyAxiom f =>
    "P3 no\nEmpty assertion\n" ++ Printer.formulaText f "axiom"
  | .clash (.incompatible p a b) =>
    "P3 no\nIncompatible consequences for " ++ Printer.pattern p ++ "\n" ++
      Printer.pattern a ++ "\n" ++ Printer.pattern b
  | .clash (.multiple p q) =>
    "P3 no\nMultiple values for a single-valued term " ++ Printer.pattern p ++ "\n" ++
      Printer.pattern q

def main (args : List String) : IO UInt32 := CLI.command "kore-lean-model" args do
  let (text, root, initial, _, rs, _, json, _) ← CLI.inputs "kore-lean-model" args false
  let report ← IO.ofExcept (ModelCheck.read text root initial rs)
  let result := (report.decision.map fun r => render r.val).getD "P3 unknown"
  if json then
    let lines := result.splitOn "\n"
    IO.println (Lean.Json.mkObj [("p3", Lean.toJson ((lines.headD "").drop 3).copy),
      ("details", Lean.toJson (lines.drop 1))]).compress
  else IO.println result
  return if report.decision.isSome then 0 else 3
