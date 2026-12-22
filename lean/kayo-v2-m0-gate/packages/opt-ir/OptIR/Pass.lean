module

public import CommonAbi

public section
namespace OptIR

open CommonAbi

def opt : Prog → Prog
  | .push a :: .push b :: .add :: rest => .push (a + b) :: opt rest
  | .push a :: .push b :: .div :: rest => .push (a / b) :: opt rest
  | .push _ :: .pop :: rest => opt rest
  | i :: rest => i :: opt rest
  | [] => []

end OptIR
