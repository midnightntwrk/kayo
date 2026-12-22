module

public import CryptoSpec.Machine

@[expose] public section
namespace OptIrPkg

open CryptoSpec

def opt : Prog → Prog
  | .push a :: .push b :: .add :: rest => .push (a + b) :: opt rest
  | .push a :: .push b :: .div :: rest => .push (a / b) :: opt rest
  | .push _ :: .pop :: rest => opt rest
  | i :: rest => i :: opt rest
  | [] => []

end OptIrPkg
