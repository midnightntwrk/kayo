module

public import CommonAbi
public import OptIR.Pass

@[expose] public section
namespace OptIR

open KayoPrelude CommonAbi

def onDivZero : List Nat → IRes := fun stk => .next (0 :: stk) []

def optIR : Sem Iface.empty abi Ev := machine onDivZero opt

theorem total : optIR.Total := machine_total onDivZero opt

def boot (prog : Prog) : Obs := runCfg onDivZero (prog.length + 1) ⟨opt prog, [], prog⟩

end OptIR
