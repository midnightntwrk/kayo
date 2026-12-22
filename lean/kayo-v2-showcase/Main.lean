module

import ShowcaseGate.Gen

open KayoPlausible

public def main : IO UInt32 := do
  let cfg : Config := {}
  let mut ok := true
  for d in Showcase.Gen.runLaws cfg do
    let pass := match d.result with
      | .passed _ => true
      | _ => false
    ok := ok && pass
    IO.println s!"{if pass then "OK  " else "BAD "} {d}"
  for v in Showcase.Gen.variants do
    ok := ok && v.ok
    IO.println s!"{if v.ok then "OK  " else "BAD "} Showcase variant {v.name}"
  return if ok then 0 else 1
