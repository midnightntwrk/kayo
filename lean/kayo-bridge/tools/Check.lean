import Lean

set_option autoImplicit false
open Lean

private def sources : IO (Array Name) := do
  let mut modules := #[]
  let mut count := 0
  for file in ← System.FilePath.walkDir "." (fun dir => pure (dir.fileName != some ".lake")) do
    if file.extension != some "lean" then continue
    count := count + 1
    let parts := (file.withExtension "").components.filter (· != ".")
    if parts.head? == some "KayoBridge" || parts.head? == some "examples" then
      modules := modules.push (String.intercalate "." parts).toName
  for m in [`KayoBridge, `KayoBridge.Encode, `KayoBridge.EqModel, `KayoBridge.Machine, `KayoBridge.Model,
      `KayoBridge.Certificates, `KayoBridge.RuleSim, `KayoBridge.EffectSim,
      `examples.Reference, `examples.GeneralSimExamples, `examples.EffectExample] do
    unless modules.contains m do throw <| IO.userError s!"missing source for {m}"
  IO.println s!"Checked {count} source files ({modules.size} bridge modules)"
  return modules.qsort Name.lt

private def loadModules (names : Array Name) : IO Environment :=
  importModules (names.map fun n => { module := n }) {}

private def checkCore (modules : Array Name) : IO Unit := do
  let logic ← loadModules #[`KoreLean.Logic]
  let core ← loadModules (modules.filter fun m => (`KayoBridge).isPrefixOf m && m != `KayoBridge.Certificates)
  let allowedModules := logic.header.moduleNames.filter ((`KoreLean).isPrefixOf ·)
  unless allowedModules.size == 73 do
    throw <| IO.userError s!"KORE logic closure changed: expected 73, got {allowedModules.size}"
  unless allowedModules.contains `KoreLean.Semantics.BinarySpec do
    throw <| IO.userError "missing pure BinarySpec in KORE logic closure"
  for m in core.header.moduleNames do
    if (`KayoBridge.Certificates).isPrefixOf m || (`examples).isPrefixOf m then
      throw <| IO.userError s!"core imports {m}"
    if !(`KoreLean).isPrefixOf m then continue
    unless allowedModules.contains m do throw <| IO.userError s!"outside KoreLean.Logic: {m}"
    for component in m.toString.splitOn "." do
      if ["Exec", "Interpreter", "Parser", "Normalize", "Normalizer"].contains component then
        throw <| IO.userError s!"forbidden core dependency {m}"
  IO.println s!"Core imports stay within KoreLean.Logic ({allowedModules.size} KORE modules)"

def main : IO Unit := do
  let modules ← sources
  initSearchPath (← findSysroot)
  checkCore modules
  IO.println "Run `lake check --json` (or `kayo lean audit`) for kernel replay and axiom verification."
