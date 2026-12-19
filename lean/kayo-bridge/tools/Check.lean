import KayoPrelude.Audit
import Lean.Util.Path

set_option autoImplicit false
open Lean KayoPrelude.Audit

private def sources : IO (Array Name) := do
  let mut modules := #[]
  let mut count := 0
  for file in ← System.FilePath.walkDir "." (fun dir => pure (dir.fileName != some ".lake")) do
    if file.extension != some "lean" then continue
    count := count + 1
    if let some word := forbiddenToken? (← IO.FS.readFile file) then
      throw <| IO.userError s!"{file} contains forbidden token {word}"
    let parts := (file.withExtension "").components.filter (· != ".")
    if parts.head? == some "KayoBridge" || parts.head? == some "examples" then
      modules := modules.push (String.intercalate "." parts).toName
  for m in [`KayoBridge, `KayoBridge.Encode, `KayoBridge.Machine, `KayoBridge.Model,
      `KayoBridge.Trace, `examples.Examples, `KayoBridge.Certificates, `KayoBridge.RuleSim,
      `KayoBridge.EffectSim, `examples.Reference, `examples.GeneralSimExamples,
      `KayoBridge.EqModel, `KayoBridge.EqSim, `examples.EqExamples] do
    unless modules.contains m do throw <| IO.userError s!"missing source for {m}"
  IO.println s!"Checked {count} source files, 0 forbidden tokens"
  return modules.qsort Name.lt

private def loadModules (names : Array Name) : IO Environment :=
  importModules (names.map fun n => { module := n }) {}

private def checkCore (modules : Array Name) : IO Unit := do
  let logic ← loadModules #[`KoreLean.Logic]
  let core ← loadModules (modules.filter fun m => (`KayoBridge).isPrefixOf m && m != `KayoBridge.Certificates)
  let allowedModules := logic.header.moduleNames.filter ((`KoreLean).isPrefixOf ·)
  if allowedModules.size > 72 then throw <| IO.userError "KORE logic closure exceeds 72 modules"
  for m in core.header.moduleNames do
    if (`KayoBridge.Certificates).isPrefixOf m || (`examples).isPrefixOf m then
      throw <| IO.userError s!"core imports {m}"
    if !(`KoreLean).isPrefixOf m then continue
    unless allowedModules.contains m do throw <| IO.userError s!"outside KoreLean.Logic: {m}"
    for component in m.toString.splitOn "." do
      if ["Exec", "Interpreter", "Parser", "Normalize", "Normalizer"].contains component then
        throw <| IO.userError s!"forbidden core dependency {m}"
  IO.println s!"Core imports stay within KoreLean.Logic ({allowedModules.size} KORE modules)"

private def audit (modules : Array Name) : CoreM Unit := do
  let env ← getEnv
  let mut names := #[]
  let mut theorems := 0
  let mut count := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless (`KayoBridge).isPrefixOf m || (`examples).isPrefixOf m do continue
    unless modules.contains m do throwError "no source for {m}"
    count := count + 1
    names := names ++ data.constNames
    let thms ← exportedTheorems data.constNames
    theorems := theorems + thms.size
    IO.println s!"{m}  {data.constNames.size} declarations, {thms.size} exported theorems"
  unless count == modules.size do throwError "incomplete module audit"
  let used ← checkAxioms names
  IO.println s!"Checked {names.size} declarations, {theorems} exported theorems in {count} modules, axioms {used}"

def main : IO Unit := do
  let modules ← sources
  initSearchPath (← findSysroot)
  checkCore modules
  let env ← loadModules modules
  (audit modules).toIO' { fileName := "<audit>", fileMap := default } { env }
