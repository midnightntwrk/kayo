import Lean.Elab.Command
import Lean.Compiler.Old
import KayoPrelude.Audit

open Lean KayoPrelude.Audit
set_option maxHeartbeats 0

private def checkFrozenLaw (root statement : Name) : CoreM Unit := do
  let env ← getEnv
  let some (.thmInfo thm) := env.find? root | throwError "missing theorem {root}"
  let .ok true := Kernel.isDefEq env {} thm.type (mkConst statement)
    | throwError "theorem {root} does not prove {statement}"

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let modules := ((← IO.getEnv "KAYO_AUDIT_MODULES").getD "").splitOn "," |>.map String.toName
  let mut names := #[]
  let mut count := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`KoreLean).isPrefixOf m then throwError "forbidden KoreLean import {m}"
    if modules.contains m then
      names := names ++ data.constNames
      count := count + 1
  unless count == modules.length do throwError "missing compiled modules"
  for file in ← System.FilePath.walkDir "." (fun d => pure (d.fileName != some ".lake")) do
    if file.extension != some "lean" then continue
    if let some word := forbiddenToken? (← IO.FS.readFile file) then
      throwError "{file} contains forbidden token {word}"
  -- Check even internal definitions produced by deriving handlers. Lean
  -- also compiles a separate recursive implementation for a total definition.
  for n in names do
    let some c := env.find? n | throwError "missing declaration {n}"
    if c.isPartial then
      let some parent := Compiler.isUnsafeRecName? n | throwError "partial declaration {n}"
      unless (env.find? parent).any (fun d => !d.isPartial && !d.isUnsafe) do
        throwError "non-total recursive definition {parent}"
  let used ← checkAxioms names
  IO.println s!"Checked {names.size} declarations in {count} modules, axioms {used}, 0 forbidden tokens"
  if let some path ← IO.getEnv "KAYO_FREEZE_FILE" then
    let roots ← exportedTheorems names
    if roots.isEmpty then throwError "no exported theorems"
    let content ← fingerprint roots
    if (← IO.getEnv "KAYO_FREEZE_MODE") == some "record" then
      IO.FS.writeFile path content
      IO.println s!"Recorded {roots.size} theorems in {path}"
    else
      let expected ← IO.FS.readFile path
      unless expected == content do
        let oldLines := expected.splitOn "\n"
        let newLines := content.splitOn "\n"
        let line := (oldLines.zip newLines).findIdx (fun p => p.1 != p.2)
        let drifted := (oldLines.drop 3).zip (newLines.drop 3)
          |>.filter (fun (a, b) => a != b)
          |>.map (fun (_, b) => (b.splitOn " ").headD b)
        let detail := if drifted.isEmpty then "" else s!" (drifted roots: {String.intercalate ", " (drifted.take 5)})"
        throwError "statement or definition drift against {path} at line {line+1}{detail}"
      IO.println s!"Verified {roots.size} theorems against {path}"
