import KoreLean
import KoreLean.Console
import KoreLean.Parser.Checked
import Lean
open Lean

run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if !(`KoreLean).isPrefixOf mod then continue
    modules := modules + 1
    for name in data.constNames do
      count := count + 1
      for dep in ← collectAxioms name do
        unless [`propext, `Classical.choice, `Quot.sound].contains dep do
          throwError "{name} depends on {dep}"
  logInfo m!"Checked {count} declarations across {modules} modules"
