module

public import GateGen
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

def emuRefinesSrc : Property :=
  Testable.property (p := ∀ prog : List Instr,
    ((BatchedEmu.boot prog).refines (SrcSpec.boot prog)) = true)

def emuMatchesOptIR : Property :=
  Testable.property (p := ∀ prog : List Instr, (BatchedEmu.boot prog == OptIR.boot prog) = true)

def laws : List GateLaw := gateLaws { u16 := [divZeroCode, underflowCode], nat := [0] } [
  ("Diamond BatchedEmu refines SrcSpec modulo div_zero", emuRefinesSrc),
  ("Diamond BatchedEmu matches OptIR exactly", emuMatchesOptIR)
]

def outcome (name : String) (prog : Prog) (src emu : Out Nat) : GateCheck :=
  let s := SrcSpec.boot prog
  let e := BatchedEmu.boot prog
  ⟨"Diamond Out variant " ++ name,
    s.result == .done src && e.result == .done emu && e == OptIR.boot prog && e.refines s⟩

def variants : List GateCheck := [
  outcome "ok" [.push 6, .push 3, .div, .out] (.ok 2) (.ok 2),
  outcome "fail" [.push 1, .out, .fail 9, .push 2] (.fail 9) (.fail 9),
  outcome "fail underflow" [.push 1, .add] (.fail underflowCode) (.fail underflowCode),
  outcome "stuck" [.push 1, .pop] .stuck .stuck,
  outcome "undef folded" [.push 1, .push 0, .div] (.undef divZeroCode) (.ok 0),
  outcome "undef dynamic" [.push 1, .out, .push 0, .div] (.undef divZeroCode) (.ok 0)
]

end Diamond.Gen
