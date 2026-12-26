import Obligations

open KayoPlausible

def main (args : List String) : IO UInt32 := do
  let json := args.contains "--json"
  let mut ok := true
  for run in Obligations.checks do
    let start ← IO.monoNanosNow
    let d := run {}
    let elapsed := (← IO.monoNanosNow) - start
    if json then
      IO.println (d.toJsonLine elapsed)
    else
      IO.println s!"{d} {elapsed.toFloat / 1000000} ms"
    unless d.result matches .passed _ do ok := false
  return if ok then 0 else 1
