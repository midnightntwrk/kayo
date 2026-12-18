# KayoPlausible

Run the seven example laws and audit the package with Lean 4.37.0.

```sh
lake build
lake exe kayo-plausible-check
lake exe kayo-plausible-check --json --seed 42
lake env lean --run tools/Check.lean
```

The executable exits successfully when all three valid laws pass and all four deliberately false laws produce their expected minimal witnesses.
The JSON output records elapsed nanoseconds and stores the seed as a decimal string to preserve all 64 bits.

## Checking a law

```lean
import KayoPlausible
open KayoPlausible

#eval falsifyLaw "reconstruct" { tests := 1000 }
  (∀ n d : Int, d ≠ 0 → n.tdiv d * d + n.tmod d = n)

#eval falsify { seed := 42 } (fun n : Int => n.tmod 256 ≥ 0)
```

A pass counts successful trials and gives no proof of the law.
A false guard discards the trial.
Replay a failure with the same configuration and generator definitions.
The shrinker accepts the first failing candidate at each step and stops at a local minimum or the configured limit.
For Boolean predicates, `falsify` returns both the diagnostic result and the typed witness used by `falsify_sound`.

## Machine invariants

```lean
import KayoPlausible
open KayoPlausible

def tick (s : Nat) : Option Nat := some (s + 1)
def counter : StepGen Nat tick := ⟨pure 0, fun _ => []⟩

#eval falsifyLaw "counter bound" {}
  (counter.invariant (· < 4) (fun s t => s!"{s} → {t}"))
```

`StepGen` draws an initial state and a depth between zero and the current size.
`onReachable` compares the initial state with the endpoint, stopping at a terminal state.
`onStep` and `invariant` use the adjacent pair at that depth or the last available edge.
A terminal initial state has no edge and is discarded.
Each shrink replays the machine with a smaller depth or a smaller initial state.
Use `ArbitrarySuchThat` to generate and shrink initial states with a proof of a precondition, as in `KayoPlausible/Examples.lean`.
