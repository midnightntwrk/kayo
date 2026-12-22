module

import FoldiboyGate.Gen
import Diamond.Gen

open KayoPlausible

public def main : IO UInt32 := do
  let cfg : Config := {}
  let mut ok := true
  for c in Foldiboy.Gen.cases cfg do
    let start ← IO.monoNanosNow
    let o := c.run
    let elapsed := (← IO.monoNanosNow) - start
    ok := ok && o.ok
    IO.println s!"{if o.ok then "OK  " else "BAD "} {o.diagnostic} {elapsed.toFloat / 1000000} ms"
  for d in Diamond.Gen.run cfg do
    let pass := match d.result with
      | .passed _ => true
      | _ => false
    ok := ok && pass
    IO.println s!"{if pass then "OK  " else "BAD "} {d}"
  for v in Diamond.Gen.variants do
    ok := ok && v.ok
    IO.println s!"{if v.ok then "OK  " else "BAD "} Diamond Out variant {v.name}"
  return if ok then 0 else 1
