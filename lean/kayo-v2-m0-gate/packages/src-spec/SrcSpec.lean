module

public import CommonAbi

@[expose] public section
namespace SrcSpec

open KayoPrelude CommonAbi

def onDivZero : List Nat → IRes := fun _ => .done (.undef divZeroCode)

def srcSpec : Sem Iface.empty abi Ev := machine onDivZero id

theorem total : srcSpec.Total := machine_total onDivZero id

abbrev allowUndef : UInt16 → Prop := (· = divZeroCode)

theorem refines_absorbed : Refines srcSpec (srcSpec.absorbUB allowUndef) :=
  (Refines.refl total).absorbUB allowUndef

def boot (prog : Prog) : Obs := runCfg onDivZero (prog.length + 1) ⟨prog, [], prog⟩

end SrcSpec
