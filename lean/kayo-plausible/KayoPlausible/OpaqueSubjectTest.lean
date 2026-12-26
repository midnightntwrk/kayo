module

public import KayoPlausible
import KayoPlausible.OpaqueSubject

public section
namespace KayoPlausible.OpaqueSubjectTest

/--
error: Tactic `unfold` failed to unfold `OpaqueSubject.absorb` in
  OpaqueSubject.absorb 7 0 = none
-/
#guard_msgs in
example : OpaqueSubject.absorb 7 0 = none := by unfold OpaqueSubject.absorb; rfl

def law : Property :=
  Testable.property (p := ∀ acc x : UInt8, (OpaqueSubject.absorb acc x).isSome = true)

structure Case where
  name : String
  cfg : Config
  maxTrial : Nat

structure Outcome where
  diagnostic : Diagnostic
  trial : Option Nat
  maxTrial : Nat

def expectedWitness : String := "7, 0"

def cases (cfg : Config) : List Case := [
  { name := "Opaque acc == 7 trap with guard dictionary {7}"
    cfg := { cfg with tests := 1000, guards := { u8 := [7] } }, maxTrial := 100 },
  { name := "Opaque acc == 7 trap without guard dictionary"
    cfg := { cfg with tests := 5000, guards := {} }, maxTrial := 5000 }
]

def Case.run (c : Case) : Outcome :=
  let (result, trial) := law.checkWithTrial c.cfg
  ⟨⟨c.name, result⟩, trial, c.maxTrial⟩

theorem Case.run_eq (c : Case) :
    c.run = ⟨falsifyLaw c.name c.cfg law, law.falsifyingTrial c.cfg, c.maxTrial⟩ := by
  rw [Case.run, Property.checkWithTrial_eq]
  rfl

def Outcome.ok (o : Outcome) : Bool :=
  match o.diagnostic.result, o.trial with
  | .falsified w _ _, some trial => w == expectedWitness && trial ≤ o.maxTrial
  | _, _ => false

instance : ToString Outcome where
  toString o := match o.trial with
    | some trial => s!"{o.diagnostic} (trial {trial} of at most {o.maxTrial})"
    | none => s!"{o.diagnostic} (no falsifying trial within {o.maxTrial})"

end KayoPlausible.OpaqueSubjectTest
