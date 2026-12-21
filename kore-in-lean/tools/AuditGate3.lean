import KoreLean
import tools.Run
import tools.Hardening
import Lean

open Lean

-- Audit the library and the regression runner before executing its replay checks.
run_cmd do
  let env ← getEnv
  let mut declarations : Nat := 0
  let mut modules : Nat := 0
  let mut seen : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`KoreLean).isPrefixOf mod || (`tools).isPrefixOf mod do continue
    modules := modules + 1
    for name in data.constNames do
      declarations := declarations + 1
      if let some (.axiomInfo _) := env.find? name then
        throwError "Standalone axiom {name}"
      for dep in ← collectAxioms name do
        unless [`propext, `Classical.choice, `Quot.sound].contains dep do
          throwError "{name} depends on {dep}"
        seen := seen.insert dep
  logInfo m!"Checked {declarations} declarations across {modules} modules, axioms {seen.toList}"
