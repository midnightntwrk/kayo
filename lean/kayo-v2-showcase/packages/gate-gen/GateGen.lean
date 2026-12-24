module

public import KayoPlausible

public section
namespace KayoPlausible

structure GateLaw where
  name : String
  law : Property
  guards : GuardDict := {}
  falsifiedWithin : Option Nat := none

structure GateCheck where
  name : String
  ok : Bool

def gateLaws (guards : GuardDict) (laws : List (String × Property)) : List GateLaw :=
  laws.map fun (name, law) => { name, law, guards }

def GateLaw.run (cfg : Config) (l : GateLaw) : GateCheck :=
  let cfg := { cfg with tests := 2000, guards := l.guards }
  let d := falsifyLaw l.name cfg l.law
  let ok := match d.result, l.falsifiedWithin with
    | .passed _, none => true
    | .falsified _ _ _, some bound => (l.law.falsifyingTrial cfg).any (· ≤ bound)
    | _, _ => false
  ⟨toString d, ok⟩

def runGate (laws : List GateLaw) (variants : List GateCheck) : IO UInt32 := do
  let mut ok := true
  for c in laws.map (·.run {}) ++ variants do
    ok := ok && c.ok
    IO.println s!"{if c.ok then "OK  " else "BAD "} {c.name}"
  return if ok then 0 else 1

end KayoPlausible
