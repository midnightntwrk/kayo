module

public import KayoPlausible
public import SrcSpec
public import OptIR.Spec
public import BatchedEmu.Impl

public section
namespace Diamond.Gen

open KayoPrelude KayoPlausible CommonAbi

instance : Arbitrary Instr where
  arbitrary := Gen.frequency (4, Instr.push <$> Gen.chooseNat 0 4)
    [(1, Instr.push <$> arbitrary), (2, pure .pop), (3, pure .add), (3, pure .div),
     (2, pure .out), (1, Instr.fail <$> arbitrary)]

instance : Shrinkable Instr where
  shrink
    | .push n => (shrink n).map .push
    | .fail c => (shrink c).map .fail
    | _ => []

def guards : GuardDict := { u16 := [divZeroCode, underflowCode], nat := [0] }

def emuRefinesSrc : Property :=
  Testable.property (p := ∀ prog : List Instr,
    ((BatchedEmu.boot prog).refines (SrcSpec.boot prog)) = true)

def emuMatchesOptIR : Property :=
  Testable.property (p := ∀ prog : List Instr, (BatchedEmu.boot prog == OptIR.boot prog) = true)

def laws : List (String × Property) := [
  ("Diamond BatchedEmu refines SrcSpec modulo div_zero", emuRefinesSrc),
  ("Diamond BatchedEmu matches OptIR exactly", emuMatchesOptIR)
]

def run (cfg : Config) : List Diagnostic :=
  laws.map fun (name, law) => falsifyLaw name { cfg with tests := 2000, guards } law

structure Variant where
  name : String
  prog : Prog
  src : Out Nat
  emu : Out Nat

def variants : List Variant := [
  ⟨"ok", [.push 6, .push 3, .div, .out], .ok 2, .ok 2⟩,
  ⟨"fail", [.push 1, .out, .fail 9, .push 2], .fail 9, .fail 9⟩,
  ⟨"fail underflow", [.push 1, .add], .fail underflowCode, .fail underflowCode⟩,
  ⟨"stuck", [.push 1, .pop], .stuck, .stuck⟩,
  ⟨"undef folded", [.push 1, .push 0, .div], .undef divZeroCode, .ok 0⟩,
  ⟨"undef dynamic", [.push 1, .out, .push 0, .div], .undef divZeroCode, .ok 0⟩
]

def Variant.ok (v : Variant) : Bool :=
  let s := SrcSpec.boot v.prog
  let e := BatchedEmu.boot v.prog
  s.result == .done v.src && e.result == .done v.emu && e == OptIR.boot v.prog && e.refines s

end Diamond.Gen
