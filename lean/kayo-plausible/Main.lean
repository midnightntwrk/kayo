module

import KayoPlausible.Examples
import KayoPlausible.OpaqueSubjectTest

open KayoPlausible KayoPlausible.Examples

private def matchesExpected (ex : Example) (cfg : Config) (result : CheckResult) : Bool :=
  match result, ex.expectedWitness with
  | .passed n, none => n == cfg.tests
  | .falsified w _ _, some expected => w == expected
  | _, _ => false

private def runExamples (cfg : Config) (json : Bool) : IO UInt32 := do
  let mut reports := #[]
  let mut ok := true
  for ex in examples do
    let start ← IO.monoNanosNow
    let d := falsifyLaw ex.name cfg ex.law
    let elapsed := (← IO.monoNanosNow) - start
    ok := ok && matchesExpected ex cfg d.result
    if json then
      reports := reports.push (d.toJsonLine elapsed)
    else
      IO.println s!"{d} {elapsed.toFloat / 1000000} ms"
  for c in OpaqueSubjectTest.cases cfg do
    let start ← IO.monoNanosNow
    let o := c.run
    let elapsed := (← IO.monoNanosNow) - start
    ok := ok && o.ok
    if json then
      reports := reports.push (o.diagnostic.toJsonLine elapsed)
    else
      IO.println s!"{o} {elapsed.toFloat / 1000000} ms"
  if json then IO.println (Diagnostic.toJsonArray reports)
  return if ok then 0 else 1

public def main (args : List String) : IO UInt32 := do
  let json := args.contains "--json"
  match args.erase "--json" with
  | [] => runExamples {} json
  | ["--seed", s] =>
    if let some n := s.toNat? then
      if n < 2^64 then return ← runExamples { seed := n.toUInt64 } json
    throw <| IO.userError "Expected an unsigned 64-bit seed"
  | _ =>
    IO.eprintln "Usage: kayo-plausible-check [--json] [--seed N]"
    return 2
