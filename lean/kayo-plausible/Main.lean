import KayoPlausible.Examples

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
      reports := reports.push ((Lean.toJson d).setObjVal! "elapsedNs" (Lean.toJson elapsed))
    else
      IO.println s!"{d} {elapsed.toFloat / 1000000} ms"
  if json then IO.println (Lean.Json.arr reports).compress
  return if ok then 0 else 1

def main (args : List String) : IO UInt32 := do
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
