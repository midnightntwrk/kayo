import KayoPlausible
import Lean.CoreM
import Lean.Util.CollectAxioms
import Lean.Util.Path

set_option autoImplicit false
open Lean

section
open KayoPlausible

#guard Rng.split ⟨0⟩ == (⟨0xe220a8397b1dcdaf⟩, ⟨0x6e789e6aa1b965f4⟩)
#guard (Gen.resize 3 Gen.size).run 99 ⟨42⟩ == (3, ⟨42⟩)
#guard (Gen.frequency (0, pure false) [(1, pure true)]).run 0 ⟨0⟩ |>.1
#guard ((Gen.chooseNat 0 (2^128 - 1)).run 0 ⟨0⟩).1 > 2^64
#guard
  let samples := (List.range 2048).map fun i => ((arbitrary : Gen Int).run 32 ⟨i.toUInt64⟩).1
  [0, 1, -1, 255, 256, -(2^63), 2^63-1, -(2^127), 2^127-1].all samples.contains

#guard (shrink [some (4 : Nat), none]).contains [none]
#guard (shrink [some (4 : Nat), none]).contains [some 2, none]
#guard (shrink (some (2 : Nat), true)).contains (none, true)
#guard (shrink (some (2 : Nat), true)).contains (some 2, false)
#guard check {maxDiscards := 4} (∀ x : Nat, x < 0 → x = 1) == .gaveUp 4
#guard check {} (∀ x : UInt8, x + 1 > x) == .falsified "255" 0 42
#guard falsify {} (fun n : Int => n.tmod 256 ≥ 0) == (.falsified "-1" 1 42, some (-1))
#guard check {maxShrinks := 0} (forAllWith (pure 10) shrink reprStr (fun n : Nat => n == 0))
  == .falsified "10" 0 42

private def countdown : Nat → Option Nat
  | 0 => none
  | n+1 => some n

#guard StepGen.endpoints countdown (10, 4) == (10, 6)
#guard StepGen.endpoints countdown (10, 15) == (10, 0)
#guard StepGen.edge countdown 10 4 == some (6, 5)
#guard StepGen.edge countdown 10 15 == some (1, 0)
#guard StepGen.edge countdown 0 0 == none
#guard
  let g : StepGen Nat countdown := ⟨pure 10, shrink⟩
  let law := g.onStep (fun a b => some (a != 2 || b != 1)) (fun a b => s!"{a}→{b}")
  match check {} law with
  | .falsified "2→1" _ _ => true
  | _ => false

end

private def forbiddenModule := "Kore" ++ "Lean"

private def banned : List String :=
  ["sor" ++ "ry", "ad" ++ "mit", "native_" ++ "decide", "un" ++ "safe",
   "implemented_" ++ "by", "ax" ++ "iom", forbiddenModule]

private def checkSources : IO (Array Name) := do
  let mut modules := #[]
  let mut count := 0
  for file in ← System.FilePath.walkDir "." (fun dir => pure (dir.fileName != some ".lake")) do
    if file.extension != some "lean" then continue
    count := count + 1
    let mut prev := ""
    let source ← IO.FS.readFile file
    for word in source.splitToList (fun c => !isIdRest c) do
      if word.isEmpty then continue
      if banned.contains word || (prev == "partial" && word == "def") then
        throw <| IO.userError s!"{file} contains forbidden syntax near {prev} {word}"
      prev := word
    let parts := (file.withExtension "").components.filter (· != ".")
    if parts.head? != some "tools" then
      modules := modules.push (String.intercalate "." parts).toName
  IO.println s!"{count} sources, 0 forbidden tokens, 0 partial definitions"
  return modules

private def audit (modules : Array Name) : CoreM Unit := do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut used := #[]
  let mut total := 0
  for m in env.header.moduleNames do
    if forbiddenModule.toName.isPrefixOf m then throwError "forbidden import {m}"
  for m in modules.qsort Name.lt do
    let some idx := env.getModuleIdx? m | throwError "unbuilt or unimported module {m}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    for n in names do
      let some info := env.find? n | throwError "unknown declaration {n}"
      if !n.isInternal && (info.isPartial || info.isUnsafe) then
        throwError "non-total declaration {n}"
      for dep in ← collectAxioms n do
        unless allowed.contains dep do throwError "{n} depends on {dep}"
        unless used.contains dep do used := used.push dep
    IO.println s!"{m} {names.size} declarations"
    total := total + names.size
  IO.println s!"{total} declarations, 0 {forbiddenModule} imports, transitive axioms {used.qsort Name.lt}"

def main : IO Unit := do
  let modules ← checkSources
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Main }] {}
  (audit modules).toIO' { fileName := "<audit>", fileMap := default } { env }
