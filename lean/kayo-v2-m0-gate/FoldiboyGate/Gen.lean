module

public import KayoPlausible
public import FoldiboySpec
public import FoldiboyBatched.Impl

public section
namespace Foldiboy.Gen

open KayoPlausible Foldiboy.Spec

/--
error: Tactic `unfold` failed to unfold `Impl.cycle2` in
  Impl.cycle2 [] Cpu.reset = Impl.Batch.trap illegalOpcode []
-/
#guard_msgs in
example : Impl.cycle2 [] Cpu.reset = .trap illegalOpcode [] := by unfold Impl.cycle2; rfl

def guards : GuardDict := { u8 := opcodes }

def differential : Property :=
  Testable.property (p := ∀ (rom : List UInt8) (batches : Nat),
    ((Impl.boot (batches % 64) rom).agrees (Spec.boot (2 * (batches % 64)) rom)) = true)

def noEventBeforeTrap : Property :=
  Testable.property (p := ∀ rom : List UInt8, (Impl.boot 1 rom).eventBeforeTrap = false)

structure Case where
  name : String
  cfg : Config
  law : Property
  falsifiedWithin : Option Nat

def cases (cfg : Config) : List Case := [
  { name := "Foldiboy batched/hardware differential with guard dictionary"
    cfg := { cfg with tests := 2000, guards }, law := differential, falsifiedWithin := none },
  { name := "Foldiboy batched/hardware differential without guard dictionary"
    cfg := { cfg with tests := 2000, guards := {} }, law := differential, falsifiedWithin := none },
  { name := "Foldiboy event-before-trap reachable with guard dictionary"
    cfg := { cfg with tests := 2000, guards }, law := noEventBeforeTrap,
    falsifiedWithin := some 2000 }
]

structure Outcome where
  diagnostic : Diagnostic
  trial : Option Nat
  expected : Option Nat

def Case.run (c : Case) : Outcome :=
  ⟨falsifyLaw c.name c.cfg c.law, c.law.falsifyingTrial c.cfg, c.falsifiedWithin⟩

def Outcome.ok (o : Outcome) : Bool :=
  match o.diagnostic.result, o.trial, o.expected with
  | .passed _, none, none => true
  | .falsified _ _ _, some trial, some bound => trial ≤ bound
  | _, _, _ => false

end Foldiboy.Gen
