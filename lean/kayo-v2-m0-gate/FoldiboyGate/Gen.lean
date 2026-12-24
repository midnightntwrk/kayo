module

public import GateGen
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

def differential : Property :=
  Testable.property (p := ∀ (rom : List UInt8) (batches : Nat),
    ((Impl.boot (batches % 64) rom).agrees (Spec.boot (2 * (batches % 64)) rom)) = true)

def noEventBeforeTrap : Property :=
  Testable.property (p := ∀ rom : List UInt8, (Impl.boot 1 rom).eventBeforeTrap = false)

def laws : List GateLaw := [
  { name := "Foldiboy batched/hardware differential with guard dictionary"
    law := differential, guards := { u8 := opcodes } },
  { name := "Foldiboy batched/hardware differential without guard dictionary"
    law := differential },
  { name := "Foldiboy event-before-trap reachable with guard dictionary"
    law := noEventBeforeTrap, guards := { u8 := opcodes }, falsifiedWithin := some 2000 }
]

end Foldiboy.Gen
