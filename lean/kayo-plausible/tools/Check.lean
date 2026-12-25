module

meta import KayoPlausible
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

open KayoPrelude

private abbrev Halt : Type := End Iface.empty Iface.empty

private instance : BEq Halt where
  beq
    | .abort a, .abort b => a == b
    | .ret q _, _ => q.elim
    | .call q, _ => q.elim
    | _, .ret q _ => q.elim
    | _, .call q => q.elim

private instance : LawfulBEq Halt where
  eq_of_beq {a b} h := by
    cases a with
    | ret q => exact q.elim
    | call q => exact q.elim
    | abort a =>
      cases b with
      | ret q => exact q.elim
      | call q => exact q.elim
      | abort b => exact congrArg End.abort (eq_of_beq (α := UInt16) h)
  rfl {a} := by
    cases a with
    | ret q => exact q.elim
    | call q => exact q.elim
    | abort a => exact beq_self_eq_true (α := UInt16) a

private abbrev liveSem : Sem Iface.empty Iface.empty Nat where
  St := Nat
  init _ _ := False
  step s es s' := s = s' + 1 ∧ es = [s]
  ret _ _ _ _ := False
  abort s es c := s = 0 ∧ es = [] ∧ c = 0
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

private abbrev stuckSem : Sem Iface.empty Iface.empty Nat where
  St := Nat
  init _ _ := False
  step _ _ _ := False
  ret _ _ _ _ := False
  abort _ _ _ := False
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

private abbrev forkSem : Sem Iface.empty Iface.empty Nat where
  St := Nat
  init _ _ := False
  step s es s' := s = 0 ∧ ((es = [1] ∧ s' = 1) ∨ (es = [2] ∧ s' = 2))
  ret _ _ _ _ := False
  abort _ _ _ := False
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

private def liveStep : Nat → Option (List Nat × Nat)
  | 0 => none
  | n + 1 => some ([n + 1], n)

private def liveTerm (code : UInt16) : Nat → Option (List Nat × Halt × Nat)
  | 0 => some ([], .abort code, 0)
  | _ + 1 => none

private def liveModel : ExecSem Nat Nat Halt := { step := liveStep, term := liveTerm 0 }
private def stubModel : ExecSem Nat Nat Halt := { step := fun _ => none }
private def termStub : ExecSem Nat Nat Halt := { step := liveStep }
private def forkModel : ExecSem Nat Nat Halt := { step := fun n => if n = 0 then some ([1], 1) else none }

private theorem liveSem_term {s s' : Nat} {es : List Nat} {k : Halt} (h : liveSem.Term s es k s') :
    s = 0 ∧ es = [] ∧ k = .abort 0 ∧ s' = 0 :=
  match h with
  | .ret h => h.elim
  | .call h => h.elim
  | .abort ⟨h1, h2, h3⟩ => ⟨h1, h2, congrArg End.abort h3, h1⟩

private theorem liveModel_sound : liveModel.Sound liveSem where
  step {s es s'} h := by
    cases s with
    | zero => cases h
    | succ n =>
      cases h
      exact ⟨rfl, rfl⟩
  term {s es k s'} h := by
    cases s with
    | zero =>
      cases h
      exact .abort ⟨rfl, rfl, rfl⟩
    | succ n => cases h
  step_complete h := by
    obtain ⟨rfl, -⟩ := h
    rfl
  term_complete h := by
    obtain ⟨rfl, -⟩ := liveSem_term h
    rfl

private theorem liveSem_det : liveSem.Det where
  init_det _ _ _ h := h.elim
  step_det _ _ _ _ _ h1 h2 := by
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨h, rfl⟩ := h2
    exact ⟨rfl, Nat.succ.inj h⟩
  term_det _ _ _ _ _ _ _ h1 h2 := by
    obtain ⟨-, rfl, rfl, rfl⟩ := liveSem_term h1
    obtain ⟨-, rfl, rfl, rfl⟩ := liveSem_term h2
    exact ⟨rfl, rfl, rfl⟩
  step_term _ _ _ _ _ _ h1 h2 := by
    obtain ⟨rfl, -⟩ := h1
    exact Nat.succ_ne_zero _ (liveSem_term h2).1
  after_det _ _ _ _ _ h := h.elim

private theorem stuckSem_term {s s' : Nat} {es : List Nat} {k : Halt} (h : stuckSem.Term s es k s') :
    False :=
  match h with
  | .ret h => h
  | .call h => h
  | .abort h => h

private theorem stubModel_sound : stubModel.Sound stuckSem where
  step h := by cases h
  term h := by cases h
  step_complete h := h.elim
  term_complete h := (stuckSem_term h).elim

private theorem stuckSem_det : stuckSem.Det where
  init_det _ _ _ h := h.elim
  step_det _ _ _ _ _ h := h.elim
  term_det _ _ _ _ _ _ _ h := (stuckSem_term h).elim
  step_term _ _ _ _ _ _ h := h.elim
  after_det _ _ _ _ _ h := h.elim

private theorem forkModel_sound : forkModel.Sound forkSem where
  step {s es s'} h := by
    cases s with
    | zero =>
      cases h
      exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    | succ n => cases h
  term h := by cases h
  step_complete h := by
    obtain ⟨rfl, -⟩ := h
    rfl
  term_complete h := by
    cases h with
    | ret h => exact h.elim
    | call h => exact h.elim
    | abort h => exact h.elim

private structure ForwardOnly {E F : Iface} {Ev : Type} (S : Sem E F Ev)
    (m : ExecSem S.St Ev (End E F)) : Prop where
  step : ∀ {s es s'}, m.step s = some (es, s') → S.step s es s'
  term : ∀ {s es k s'}, m.term s = some (es, k, s') → S.Term s es k s'

example : ForwardOnly liveSem stubModel where
  step h := by cases h
  term h := by cases h
example : stubModel.plus (fun _ => true) 8 1 [1] = some false := by decide
example : liveSem.Plus 1 [1] 0 := .single ⟨rfl, rfl⟩
example : ¬ stubModel.Sound liveSem :=
  fun h => Bool.false_ne_true (h.step_complete (s := 1) (es := [1]) (s' := 0) ⟨rfl, rfl⟩)

example : ExecSem.sameEnd termStub (fun _ _ _ => true) 8 (([], .abort 0, 0) : List Nat × Halt × Nat) 0
    = some false := by decide
example : ¬ termStub.Sound liveSem :=
  fun h => Bool.false_ne_true
    (h.term_complete (s := 0) (es := []) (k := .abort 0) (s' := 0) (.abort ⟨rfl, rfl, rfl⟩))

example : forkModel.plus (fun _ => true) 8 0 [2] = some false := by decide
example : forkSem.Plus 0 [2] 2 := .single ⟨rfl, .inr ⟨rfl, rfl⟩⟩
example : ¬ forkSem.Det :=
  fun h => absurd (h.step_det 0 [1] 1 [2] 2 ⟨rfl, .inl ⟨rfl, rfl⟩⟩ ⟨rfl, .inr ⟨rfl, rfl⟩⟩).2 (by decide)

example : ¬ ∃ s', liveSem.Plus 1 [5] s' ∧ (fun _ => true) s' = true :=
  ExecSem.plus_refute liveModel_sound liveSem_det (fun _ => true) 8 1 [5] (by decide)

example : ¬ ∃ t', liveSem.EndsWith 0 [] (.abort 1) t' ∧ true = true :=
  ExecSem.sameEnd_refute (A := Nat) (relCall := fun _ _ _ => true) (fuel := 8)
    (e := ([], .abort 1, 0)) (t := 0) liveModel_sound liveSem_det (by decide)

private def skipUp : SimUpCheck Nat Nat Nat Halt where
  impl := { step := fun n => if n = 3 then some ([3], 1) else liveStep n, term := liveTerm 1 }
  spec := liveModel
  rel := (· == ·)

example : ¬ ((∃ s2', liveSem.Plus 3 [3] s2' ∧ ((1 : Nat) == s2') = true)
    ∨ (([3] : List Nat) = [] ∧ 0 < 0 ∧ ((1 : Nat) == 3) = true)) :=
  SimUpCheck.step_refute (impl := liveSem) (c := skipUp) (fuel := 8) (s1 := 3) (s2 := 3)
    liveModel_sound liveSem_det rfl (by decide)

example : ¬ ∃ s2', liveSem.EndsWith 0 [] (.abort 1) s2' ∧ true = true :=
  SimUpCheck.ends_refute (impl := liveSem) (c := skipUp) (fuel := 8) (s1 := 0) (s2 := 0)
    liveModel_sound liveSem_det rfl (by decide)

private def stubDown : SimDownCheck Nat Nat Nat Halt :=
  { impl := stubModel, spec := liveModel, rel := fun _ _ => true }

example : ¬ ∃ s1', stuckSem.EndsWith 2 [2, 1] (.abort 0) s1' ∧ true = true :=
  SimDownCheck.ends_refute (spec := liveSem) (c := stubDown) (fuel := 8) (s1 := 2) (s2 := 2)
    stubModel_sound stuckSem_det rfl (by decide)

private abbrev atomicCrash (recover : Nat → List Nat → Nat → Prop) : CrashModel Nat Nat where
  Disk := Nat
  Rec := Nat
  crash s d := d = s
  recoverStart d r := r = d
  recoverStep _ _ _ := False
  recoverCrash r d := d = r
  recoverDone := recover

private abbrev liveCrash : CrashModel Nat Nat := atomicCrash fun d es s => es = [] ∧ s = d
private abbrev deadCrash : CrashModel Nat Nat := atomicCrash fun _ _ _ => False

example : liveCrash = .atomic Nat (fun s d => d = s) (fun d es s => es = [] ∧ s = d) := rfl
example : deadCrash = .atomic Nat (fun s d => d = s) (fun _ _ _ => False) := rfl

private abbrev phaseCrash : CrashModel Nat Nat where
  Disk := Nat
  Rec := Bool
  crash s d := d = s
  recoverStart _ _ := False
  recoverStep r es r' := r = false ∧ es = [] ∧ r' = true
  recoverCrash _ _ := False
  recoverDone _ _ _ := False

private def liveCrashModel : ExecCrashModel Nat Nat Nat Nat :=
  .atomic (fun _ => true) some fun d => some ([], d)

private def deadCrashModel : ExecCrashModel Nat Nat Nat Nat :=
  .atomic (fun _ => true) some fun _ => none

private def crashStub : ExecCrashModel Nat Nat Nat Nat where
  enabled _ := false
  crash _ := none
  recoverStart _ := none
  recoverCrash _ := none
  recoverDone _ := none

private def phaseStub : ExecCrashModel Nat Nat Bool Nat where
  enabled _ := false
  crash _ := none
  recoverStart _ := none
  recoverCrash _ := none
  recoverDone _ := none

private def crashSim (impl spec : ExecCrashModel Nat Nat Nat Nat) :
    CrashSimCheck Nat Nat Nat Nat Nat Nat Nat :=
  { impl, spec, rel := (· == ·), relDisk := (· == ·), relRec := (· == ·) }

private def idSim := crashSim liveCrashModel liveCrashModel
private def deadSim := crashSim liveCrashModel deadCrashModel

private theorem liveSem_enabled (s : Nat) : liveSem.Enabled s := by
  cases s with
  | zero => exact .inr ⟨[], .abort 0, 0, .abort ⟨rfl, rfl, rfl⟩⟩
  | succ n => exact .inl ⟨[n + 1], n, rfl, rfl⟩

private theorem liveCrashModel_sound : liveCrashModel.Sound liveSem liveCrash where
  enabled _ := liveSem_enabled _
  crash h := by cases h; rfl
  recoverStart h := by cases h; rfl
  recoverStep h := by cases h
  recoverCrash h := by cases h; rfl
  recoverDone h := by cases h; exact ⟨rfl, rfl⟩
  enabled_complete _ := rfl
  crash_complete _ := rfl
  recoverStart_complete _ := rfl
  recoverStep_complete h := h.elim
  recoverCrash_complete _ := rfl
  recoverDone_complete _ := rfl

private theorem deadCrashModel_sound : deadCrashModel.Sound liveSem deadCrash where
  enabled _ := liveSem_enabled _
  crash h := by cases h; rfl
  recoverStart h := by cases h; rfl
  recoverStep h := by cases h
  recoverCrash h := by cases h; rfl
  recoverDone h := by cases h
  enabled_complete _ := rfl
  crash_complete _ := rfl
  recoverStart_complete _ := rfl
  recoverStep_complete h := h.elim
  recoverCrash_complete _ := rfl
  recoverDone_complete h := h.elim

private theorem liveCrash_det : CrashDet liveCrash where
  crash_det h1 h2 := h1.trans h2.symm
  recoverStart_det h1 h2 := h1.trans h2.symm
  recoverStep_det h := h.elim
  recoverCrash_det h1 h2 := h1.trans h2.symm
  recoverDone_det h1 h2 := ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

private theorem deadCrash_det : CrashDet deadCrash where
  crash_det h1 h2 := h1.trans h2.symm
  recoverStart_det h1 h2 := h1.trans h2.symm
  recoverStep_det h := h.elim
  recoverCrash_det h1 h2 := h1.trans h2.symm
  recoverDone_det h := h.elim

private structure ForwardOnlyCrash {E F : Iface} {Ev : Type} (S : Sem E F Ev)
    (C : CrashModel S.St Ev) (m : ExecCrashModel S.St C.Disk C.Rec Ev) : Prop where
  enabled : ∀ {s}, m.enabled s = true → S.Enabled s
  crash : ∀ {s d}, m.crash s = some d → C.crash s d
  recoverStart : ∀ {d r}, m.recoverStart d = some r → C.recoverStart d r
  recoverStep : ∀ {r es r'}, m.recoverStep r = some (es, r') → C.recoverStep r es r'
  recoverCrash : ∀ {r d}, m.recoverCrash r = some d → C.recoverCrash r d
  recoverDone : ∀ {r es s}, m.recoverDone r = some (es, s) → C.recoverDone r es s

example : ForwardOnlyCrash liveSem liveCrash crashStub where
  enabled h := by cases h
  crash h := by cases h
  recoverStart h := by cases h
  recoverStep h := by cases h
  recoverCrash h := by cases h
  recoverDone h := by cases h
example : (crashSim liveCrashModel crashStub).crash 0 0 = some false := by decide
example : (crashSim liveCrashModel crashStub).recover 8 [] 0 0 = some false := by decide
example : ¬ crashStub.Sound liveSem liveCrash :=
  fun h => Bool.false_ne_true (h.crash_complete (s := 0) (d := 0) rfl)

example : ¬ ({ liveCrashModel with enabled := fun _ => false }
    : ExecCrashModel Nat Nat Nat Nat).Sound liveSem liveCrash :=
  fun h => Bool.false_ne_true (h.enabled_complete (liveSem_enabled 0))
example : ¬ ({ liveCrashModel with crash := fun _ => none }
    : ExecCrashModel Nat Nat Nat Nat).Sound liveSem liveCrash :=
  fun h => Bool.false_ne_true (h.crash_complete (s := 0) (d := 0) rfl)
example : ¬ ({ liveCrashModel with recoverStart := fun _ => none }
    : ExecCrashModel Nat Nat Nat Nat).Sound liveSem liveCrash :=
  fun h => Bool.false_ne_true (h.recoverStart_complete (d := 0) (r := 0) rfl)
example : ¬ ({ liveCrashModel with recoverCrash := fun _ => none }
    : ExecCrashModel Nat Nat Nat Nat).Sound liveSem liveCrash :=
  fun h => Bool.false_ne_true (h.recoverCrash_complete (r := 0) (d := 0) rfl)
example : ¬ ({ liveCrashModel with recoverDone := fun _ => none }
    : ExecCrashModel Nat Nat Nat Nat).Sound liveSem liveCrash :=
  fun h => Bool.false_ne_true (h.recoverDone_complete (r := 0) (es := []) (s := 0) ⟨rfl, rfl⟩)
example : ¬ phaseStub.Sound liveSem phaseCrash :=
  fun h => Bool.false_ne_true
    (h.recoverStep_complete (r := false) (es := []) (r' := true) ⟨rfl, rfl, rfl⟩)

example : ¬ ∃ d2, liveSem.Enabled 0 ∧ liveCrash.crash 0 d2 ∧ false = true :=
  CrashSimCheck.crash_refute (impl := liveSem) (spec := liveSem) (Ci := liveCrash) (Cs := liveCrash)
    (c := { crashSim liveCrashModel liveCrashModel with relDisk := fun _ _ => false })
    (s1 := 0) (s2 := 0) liveCrashModel_sound liveCrash_det rfl (by decide)

example : idSim.recover 8 [0] 3 3 = some true := by decide

private theorem idSim_recoverSim : CrashSimCheck.RecoverSim liveCrash liveCrash idSim where
  start _ d2 _ hD hs := ⟨d2, rfl, hs ▸ hD⟩
  step _ _ _ _ _ h := h.elim
  crash r1 r2 d1 hR hE hc := by
    cases hc
    cases eq_of_beq hR
    exact ⟨r1, hE, rfl, beq_self_eq_true r1⟩
  done r1 r2 es s1 hR hd := by
    cases eq_of_beq hR
    exact ⟨s1, hd, beq_self_eq_true s1⟩

example : deadSim.recover 8 [] 0 0 = some false := by decide
example : ¬ CrashSimCheck.RecoverSim liveCrash deadCrash deadSim :=
  CrashSimCheck.recover_refute (impl := liveSem) (spec := liveSem) (Ci := liveCrash) (Cs := deadCrash) (c := deadSim)
    (fuel := 8) (crashes := []) (d1 := 0) (d2 := 0)
    liveCrashModel_sound deadCrashModel_sound deadCrash_det (by decide)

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
