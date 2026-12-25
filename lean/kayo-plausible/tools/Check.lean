module

meta import KayoPlausible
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
#guard check {maxDiscards := 4} (∀ x : Nat, x < 0 → x = 1) == .gaveUp 0 4
#guard check {tests := 0} (∀ x : Nat, x = x) == .gaveUp 0 0
#guard check {tests := 0} false == .gaveUp 0 0
#guard check {tests := 1} (∀ x : Nat, x = x) == .passed 1
#guard (List.range 64).all fun n =>
  match check {tests := n % 8, maxDiscards := n / 8} (∀ x : Nat, x % 2 = 0 → x = x) with
  | .passed k => k == n % 8 && k != 0
  | .gaveUp k _ => k < n % 8 || n % 8 == 0
  | .falsified .. => false
#guard check {tests := 100, maxDiscards := 10} (∀ x : Nat, x = 123456789 → x = x) == .gaveUp 0 10
#guard
  match check {tests := 100} (∀ x : Nat, x = 0 → x = x) with
  | .gaveUp k 1000 => 0 < k && k < 100
  | _ => false
#guard check {} (∀ x : UInt8, x + 1 > x) == .falsified "255" 0 42
#guard
  match falsify {} (fun n : Int => n.tmod 256 ≥ 0) with
  | (.falsified "-1" _ 42, some (-1)) => true
  | _ => false
#guard check {maxShrinks := 0} (forAllWith (pure 10) shrink reprStr (fun n : Nat => n == 0))
  == .falsified "10" 0 42

private meta def draws {α : Type} [Arbitrary α] (guards : GuardDict) : List α :=
  (List.range 3000).map fun i =>
    ((arbitrary : Gen α).run { size := 32, guards } ⟨i.toUInt64⟩).1

#guard ((Gen.withGuards { nat := [5] } Gen.guards).run 0 ⟨0⟩).1 == { nat := [5] }
#guard
  let hits := ((draws { u8 := [7] } : List UInt8).filter (· == 7)).length
  900 ≤ hits && hits ≤ 1100
#guard ((draws {} : List UInt8).filter (· == 7)).length < 30
#guard
  let edges := ((draws {} : List UInt8).filter (· == 255)).length
  300 ≤ edges && edges ≤ 600
#guard (draws { u16 := [4660] } : List UInt16).contains 4660
#guard (draws { u32 := [305419896] } : List UInt32).contains 305419896
#guard (draws { u64 := [1311768467463790320] } : List UInt64).contains 1311768467463790320
#guard (draws { nat := [123457] } : List Nat).contains 123457
#guard (draws { int := [-123457] } : List Int).contains (-123457)
#guard (draws { int := [-123457, 2^64] } : List Int64).contains (-123457)
#guard (draws { string := ["kayo"] } : List String).contains "kayo"
#guard !(draws {} : List Nat).contains 123457
#guard ({ nat := [5, 255, 256, 70000] } : GuardDict).natsBelow 8 == [5, 255]
#guard ({ nat := [5, 255, 256, 70000] } : GuardDict).natsBelow 16 == [5, 255, 256]
#guard (draws { nat := [77] } : List UInt8).contains 77
#guard
  let hits := ((draws { nat := [77, 70000] } : List UInt8).filter (· == 77)).length
  900 ≤ hits && hits ≤ 1100
#guard (draws { nat := [4660] } : List UInt16).contains 4660
#guard (draws { nat := [305419896] } : List UInt32).contains 305419896
#guard (draws { nat := [1311768467463790320] } : List UInt64).contains 1311768467463790320
#guard (draws { char := ['Ω'] } : List Char).contains 'Ω'
#guard !(draws {} : List Char).contains 'Ω'
#guard
  let hits := ((draws { char := ['Ω'] } : List Char).filter (· == 'Ω')).length
  900 ≤ hits && hits ≤ 1100
#guard (draws { char := ['Ω'] } : List String).any (·.contains 'Ω')
#guard
  match falsifyingTrial { tests := 1000, guards := { u8 := [7] } } (fun x : UInt8 => x != 7) with
  | some trial => trial ≤ 100
  | none => false
#guard (falsifyLawGuarded "trap" { u8 := [7] } {} (fun x : UInt8 => x != 7)).result
  matches .falsified "7" _ _

private def countdown : Nat → Option Nat
  | 0 => none
  | n+1 => some n

#guard StepGen.endpoints countdown (10, 4) == (10, 6)
#guard StepGen.endpoints countdown (10, 15) == (10, 0)
#guard StepGen.edge countdown 10 4 == some (6, 5)
#guard StepGen.edge countdown 10 15 == some (1, 0)
#guard StepGen.edge countdown 0 0 == none
#guard
  let g : StepGen Nat countdown := ⟨pure (some 10), shrink⟩
  let law := g.onStep (fun a b => some (a != 2 || b != 1)) (fun a b => s!"{a}→{b}")
  match check {} law with
  | .falsified "2→1" _ _ => true
  | _ => false
#guard
  let g : StepGen Nat countdown := ⟨pure none, shrink⟩
  check {maxDiscards := 4} (g.onReachable (fun _ _ => true) (fun _ _ => "")) == .gaveUp 0 4
#guard
  let g : StepGen Nat some := ⟨pure (some 1), shrink⟩
  check {} (g.invariant (· == 0) (fun a b => s!"{a}→{b}")) matches .falsified "1→1" _ _
#guard
  let g : StepGen Nat countdown := ⟨pure (some 0), shrink⟩
  check {} (g.invariant (· != 0) (fun a b => s!"{a}→{b}")) matches .falsified "0→0" _ _
#guard
  let g : StepGen Nat countdown := ⟨pure (some 3), fun _ => []⟩
  check {} (g.invariant (· != 1) (fun a b => s!"{a}→{b}")) matches .falsified "2→1" _ _
#guard
  let g : StepGen Nat countdown := ⟨pure none, shrink⟩
  (g.paths.run 8 ⟨0⟩).1.isNone && (g.reachable.run 8 ⟨0⟩).1.isNone && (g.adjacent.run 8 ⟨0⟩).1.isNone

private meta def tick (skip : Nat) : ExecSem Nat Nat Bool where
  step n := if n = 0 then none else some ([n], if n = skip then n - 2 else n - 1)
  term n := if n = 0 then some ([], true, 0) else none

private meta def up (skip : Nat) : SimUpCheck Nat Nat Nat Bool :=
  { impl := tick skip, spec := tick 0, rel := (· == ·) }

private meta def down (skip : Nat) : SimDownCheck Nat Nat Nat Bool :=
  { impl := tick skip, spec := tick 0, rel := (· == ·) }

private meta def stutter : SimUpCheck Nat Nat Nat Bool where
  impl := { step := fun n => if n = 0 then none else some ([], n - 1) }
  spec := { step := fun _ => none }
  rel := fun _ _ => true
  measure := id

private meta def silent : ExecSem Nat Nat Bool := { step := fun n => some ([], n) }

private meta structure Loose where
  n : Nat

private meta instance : BEq Loose := ⟨fun _ _ => true⟩

private meta def loose (emit : Nat) : ExecSem Nat Loose Loose where
  step n := if n = 0 then none else some ([⟨emit⟩], n - 1)
  term n := if n = 0 then some ([⟨emit⟩], ⟨emit⟩, 0) else none

private meta def looseCrash (emit : Nat) : ExecCrashModel Nat Nat Nat Loose :=
  .atomic (fun _ => true) some fun d => some ([⟨emit⟩], d)

private meta def looseSim : CrashSimCheck Nat Nat Nat Nat Nat Nat Loose where
  impl := looseCrash 0
  spec := looseCrash 1
  rel := (· == ·)
  relDisk := (· == ·)
  relRec := (· == ·)

/--
error: failed to synthesize instance of type class
  LawfulBEq Loose

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
#eval (loose 0).plus (fun _ => true) 8 1 [⟨1⟩]
/--
error: failed to synthesize instance of type class
  LawfulBEq Loose

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
#eval ExecSem.sameEnd (loose 0) (fun _ _ _ => true) 8 (([⟨1⟩], ⟨1⟩, 0) : List Loose × Loose × Nat) 0
/--
error: failed to synthesize instance of type class
  LawfulBEq Loose

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
#eval ({ impl := loose 0, spec := loose 1, rel := (· == ·) } : SimUpCheck Nat Nat Loose Loose).step 8 1 1
/--
error: failed to synthesize instance of type class
  LawfulBEq Loose

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
#eval ({ impl := loose 0, spec := loose 1, rel := (· == ·) } : SimUpCheck Nat Nat Loose Loose).ends 8 0 0
/--
error: failed to synthesize instance of type class
  LawfulBEq Loose

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
#eval ({ impl := loose 0, spec := loose 1, rel := (· == ·) } : SimDownCheck Nat Nat Loose Loose).ends 8 0 0
/--
error: failed to synthesize instance of type class
  LawfulBEq Loose

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
#eval looseSim.recover 8 [] 0 0

#guard (up 0).step 8 5 5 == some true
#guard (up 3).step 8 3 3 == some false
#guard (up 3).step 8 3 4 == none
#guard (up 3).step 8 0 0 == none
#guard (up 0).step 0 5 5 == none
#guard stutter.step 8 2 7 == some true
#guard { stutter with measure := fun _ => 0 }.step 8 2 7 == some false
#guard ({ impl := tick 0, spec := silent, rel := fun _ _ => true } : SimUpCheck Nat Nat Nat Bool).step 8 2 2
  == none
#guard (up 0).ends 8 0 0 == some true
#guard (up 0).ends 8 1 1 == none
#guard ({ up 0 with relCall := fun _ _ _ => false }).ends 8 0 0 == some false
#guard (down 0).ends 8 5 5 == some true
#guard (down 3).ends 8 5 5 == some false
#guard (down 3).ends 8 2 2 == some true
#guard (down 0).ends 4 5 5 == none
#guard (down 0).ends 8 5 4 == none
#guard ({ impl := { step := fun _ => none }, spec := tick 0, rel := fun _ _ => true }
  : SimDownCheck Nat Nat Nat Bool).ends 8 2 2 == some false
private meta def replay (clearLog : Bool) :
    CrashSimCheck Nat Nat (Nat × Nat) Nat ((Nat × Nat) × Bool) Nat Nat where
  impl := {
    enabled := fun _ => true
    crash := fun s => some (s, 0)
    recoverStart := fun d => some (d, false)
    recoverStep := fun r =>
      if r.2 then none else some ([], ((r.1.1 + r.1.2, if clearLog then 0 else r.1.2), true))
    recoverCrash := fun r => some r.1
    recoverDone := fun r => if r.2 then some ([1], r.1.1) else none }
  spec := .atomic (fun _ => true) some fun d => some ([1], d)
  rel := (· == ·)
  relDisk := fun d1 d2 => d1.1 + d1.2 == d2
  relRec := fun r1 r2 => (if r1.2 then r1.1.1 else r1.1.1 + r1.1.2) == r2
  measure := fun r => if r.2 then 0 else 1

private meta def uncrashable : CrashSimCheck Nat Nat (Nat × Nat) Nat ((Nat × Nat) × Bool) Nat Nat :=
  { replay true with spec := { (replay true).spec with recoverCrash := fun _ => none } }

#guard (replay true).crash 4 4 == some true
#guard (replay true).crash 4 5 == none
#guard ({ replay true with relDisk := fun _ _ => false }).crash 4 4 == some false
#guard (replay true).recover 16 [] (2, 3) 5 == some true
#guard (replay true).recover 16 [0] (2, 3) 5 == some true
#guard (replay true).recover 16 [1] (2, 3) 5 == some true
#guard (replay true).recover 16 [1, 1, 0, 1] (2, 3) 5 == some true
#guard (replay false).recover 16 [] (2, 3) 5 == some true
#guard (replay false).recover 16 [0] (2, 3) 5 == some true
#guard (replay false).recover 16 [1] (2, 3) 5 == some false
#guard (replay false).recover 16 [1] (5, 0) 5 == some true
#guard (replay true).recover 16 [1] (2, 3) 6 == none
#guard (replay true).recover 0 [1] (2, 3) 5 == none
#guard (replay true).recover 5 [1] (2, 3) 5 == none
#guard (replay true).recover 6 [1] (2, 3) 5 == some true
#guard uncrashable.recover 16 [] (2, 3) 5 == some true
#guard uncrashable.recover 16 [1] (2, 3) 5 == some false
#guard ({ replay true with spec := .atomic (fun _ => false) some fun d => some ([1], d) }).crash 4 4
  == some false
#guard ({ replay true with impl := { (replay true).impl with enabled := fun _ => false } }).crash 4 4
  == none
#guard ({ replay true with spec := .atomic (fun _ => true) some fun _ => none }).recover 16 [1] (2, 3) 5
  == some false
private meta def verdicts : List Verdict := [.holds, .fails, .vacuous, .unknown]

#guard verdicts.map (Verdict.and .holds) == [.holds, .fails, .holds, .unknown]
#guard verdicts.map (Verdict.and .fails) == [.fails, .fails, .fails, .fails]
#guard verdicts.map (Verdict.and .vacuous) == [.holds, .fails, .vacuous, .unknown]
#guard verdicts.map (Verdict.and .unknown) == [.unknown, .fails, .unknown, .unknown]
#guard verdicts.map (Verdict.or .holds) == [.holds, .holds, .holds, .holds]
#guard verdicts.map (Verdict.or .fails) == [.holds, .fails, .vacuous, .unknown]
#guard verdicts.map (Verdict.or .vacuous) == [.holds, .vacuous, .vacuous, .vacuous]
#guard verdicts.map (Verdict.or .unknown) == [.holds, .unknown, .vacuous, .unknown]
#guard verdicts.map Verdict.toCheck == [some true, some false, none, none]
#guard [some true, some false, none].map Verdict.ofCheck == [.holds, .fails, .unknown]
#guard (Witnessed.report (∀ x : Nat, (x > 5 → x > 0) ∧ (x ≤ 5 → x ≤ 10)) 100).getArgs.map (·.getAtomVal)
  == #["passed", "100"]
#guard (Witnessed.report (∀ _ : Nat, NotFalsified none ∧ True) 100).getArgs.map (·.getAtomVal)
  == #["gaveUp", "0", "1000", "0", "1000"]
#guard (Witnessed.report (∀ x : Nat, (x < 0 → True) ∧ (x < 0 → True)) 100).getArgs.map (·.getAtomVal)
  == #["gaveUp", "0", "1000", "1000", "0"]
#guard (Witnessed.report (∀ x : Nat, x = x) 0).getArgs.map (·.getAtomVal)
  == #["gaveUp", "0", "0", "0", "0"]
#guard
  let report := (Witnessed.report (∀ x : Nat, (x % 2 = 0 → NotFalsified none) ∧ (x % 2 = 0 → True)) 100)
    |>.getArgs.map (·.getAtomVal)
  report.size == 5 && report[2]! == "1000" && report[3]! != "0" && report[4]! != "0"
    && report[3]!.toNat! + report[4]!.toNat! == 1000
#guard (List.range 64).all fun n =>
  let report := (Witnessed.report (∀ x : Nat, (x % 3 = 0 → NotFalsified none) ∧ (x % 2 = 0 → True))
    (n % 8)).getArgs.map (·.getAtomVal)
  report[0]! != "gaveUp"
    || (report[3]?.bind (·.toNat?)).bind (fun v => (report[4]?.bind (·.toNat?)).map (v + ·))
      == report[2]!.toNat?
#guard (Witnessed.report (∀ x : Nat, (x > 5 → x > 0) ∧ (x ≤ 5 → x > 10)) 100).getArgs[0]!.getAtomVal
  == "falsified"
#guard
  match (Testable.property (p := ∀ x : Nat, x % 2 = 0 → x = x)).search { tests := 7 } with
  | .passed xs => xs.length == 7 && xs.all (·.x % 2 == 0)
  | _ => false
#guard (Witnessed.report (∀ _ : Nat, NotFalsified none ∧ NotFalsified none) 100).getArgs[0]!.getAtomVal
  == "gaveUp"
#guard (Witnessed.report (∀ _ : Nat, NotFalsified none ∨ NotFalsified none) 100).getArgs[0]!.getAtomVal
  == "gaveUp"
#guard ({ replay true with measure := fun _ => 0 }).recover 16 [] (2, 3) 5 == some false
#guard (Witnessed.report (∀ (d : Nat × Nat) (crashes : List Nat),
    NotFalsified ((replay true).recover 16 crashes d (d.1 + d.2))) 100).getArgs[0]!.getAtomVal
  == "passed"
#guard (Witnessed.report (∀ (d : Nat × Nat) (crashes : List Nat),
    NotFalsified ((replay false).recover 16 crashes d (d.1 + d.2))) 100).getArgs[0]!.getAtomVal
  == "falsified"
#guard (Witnessed.report (∀ (d : Nat × Nat) (crashes : List Nat),
    NotFalsified ((replay true).recover 16 crashes d (d.1 + d.2))) 0).getArgs[0]!.getAtomVal
  == "gaveUp"
#guard (Witnessed.report (∀ (d : Nat × Nat) (crashes : List Nat),
    NotFalsified ((replay true).recover 0 crashes d (d.1 + d.2))) 100).getArgs[0]!.getAtomVal
  == "gaveUp"
#guard (List.range 64).all fun n =>
  (Witnessed.report (∀ x : Nat, x % 2 = 0 → x = x) (n % 8)).getArgs[0]!.getAtomVal != "passed"
    || n % 8 != 0
#guard
  let report := (Witnessed.report (∀ x : Nat, (x == 0) → True) 100).getArgs.map (·.getAtomVal)
  report[0]! == "gaveUp" && report[1]! != "100" && report[2]! == "1000"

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
      if banned.contains word || (prev == "partial" && word == "def")
          || (prev == "import" && word == "all") then
        throw <| IO.userError s!"{file} contains forbidden syntax near {prev} {word}"
      prev := word
    let parts := (file.withExtension "").components.filter (· != ".")
    if parts.head? != some "tools" then
      modules := modules.push (String.intercalate "." parts).toName
  IO.println s!"{count} sources, 0 forbidden tokens, 0 partial definitions, 0 all-imports"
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

public def main : IO Unit := do
  let modules ← checkSources
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Main }] {}
  (audit modules).toIO' { fileName := "<audit>", fileMap := default } { env }
