import KayoPrelude.Audit
import Lean.Util.Path

set_option autoImplicit false
open Lean KayoPrelude.Audit

#guard KayoPrelude.sha256 "".toUTF8 ==
  "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard KayoPrelude.sha256 "abc".toUTF8 ==
  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard KayoPrelude.sha256 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8 ==
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"

private def checkSources : IO Unit := do
  let mut count := 0
  for file in ← System.FilePath.walkDir "." (fun dir => pure (dir.fileName != some ".lake")) do
    if file.extension != some "lean" then continue
    count := count + 1
    if let some word := forbiddenToken? (← IO.FS.readFile file) then
      throw <| IO.userError s!"{file} contains forbidden token {word}"
  IO.println s!"Checked {count} source files, 0 forbidden tokens"

private def audit (mod : Name) (decl : Option Name) (freeze : Option (Bool × String)) :
    CoreM Unit := do
  let env ← getEnv
  let mut names := #[]
  let mut count := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if mod.isPrefixOf m then
      names := names ++ data.constNames
      count := count + 1
  if count == 0 then throwError "unknown module {mod}"
  if let some n := decl then
    unless names.contains n && (env.find? n).any (·.isTheorem) do
      throwError "unknown theorem {n} in {mod}"
    names := #[n]
  let used ← checkAxioms names
  if let some n := decl then
    IO.println s!"Checked {n}, axioms {used}"
  else
    IO.println s!"Checked {names.size} declarations in {count} module(s), axioms {used}"
  if let some (record, path) := freeze then
    let roots ← exportedTheorems names
    if roots.isEmpty then throwError "no exported theorems in {mod}"
    let content ← fingerprint roots
    if record then
      IO.FS.writeFile path content
      IO.println s!"Recorded {roots.size} theorems of {mod} in {path}"
    else
      let expected ← IO.FS.readFile path
      unless expected == content do
        let lines := (expected.splitOn "\n").zip (content.splitOn "\n")
        let line := lines.findIdx (fun (old, new) => old != new) + 1
        throwError "statement or definition drift in {mod} against {path} at line {line}"
      IO.println s!"Verified {roots.size} theorems of {mod} against {path}"

def main (args : List String) : IO Unit := do
  let (mod, decl, freeze) ← match args with
    | [] => pure (`KayoPrelude, none, none)
    | ["--module", m] => pure (m.toName, none, none)
    | ["--theorem", n] => pure (`KayoPrelude, some n.toName, none)
    | ["--theorem", m, n] => pure (m.toName, some n.toName, none)
    | ["--freeze-record", m, path] => pure (m.toName, none, some (true, path))
    | ["--freeze-check", m, path] => pure (m.toName, none, some (false, path))
    | _ => throw <| IO.userError "Usage: lake env lean --run tools/Check.lean [--module M | --theorem [M] N | --freeze-{record,check} M FILE]"
  checkSources
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := mod }] {}
  (audit mod decl freeze).toIO' { fileName := "<audit>", fileMap := default } { env }
