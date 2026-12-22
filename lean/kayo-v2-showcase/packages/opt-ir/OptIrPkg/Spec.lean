module

public import CryptoSpec.Spec
public import OptIrPkg.Pass

@[expose] public section
namespace OptIrPkg

open KayoPrelude CryptoSpec

def zeroDiv : List Nat → IRes := fun stk => .next (0 :: stk) []

def optIR (H : Hash) : Sem Iface.empty abi Ev := machine H zeroDiv (opt macProg)

theorem total (H : Hash) : (optIR H).Total := machine_total H zeroDiv (opt macProg)

end OptIrPkg
