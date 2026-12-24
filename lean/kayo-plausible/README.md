# KayoPlausible

Run the seven example laws and audit the package with Lean 4.37.0.

```sh
lake build
lake exe kayo-plausible-check
lake exe kayo-plausible-check --json --seed 42
lake env lean --run tools/Check.lean
```

The executable exits successfully when all three valid laws pass and all four deliberately false laws produce their expected minimal witnesses.
It also checks a non-exposed `public def` in `KayoPlausible.OpaqueSubject` across a `module` boundary: the `acc == 7` trap must be falsified within 100 trials with the guard-literal dictionary `{7}` and within 5,000 trials without it.
The JSON output records elapsed nanoseconds and stores the seed as a decimal string to preserve all 64 bits.

## Checking a law

```lean
import KayoPlausible
open KayoPlausible

#eval falsifyLaw "reconstruct" { tests := 1000 }
  (∀ n d : Int, d ≠ 0 → n.tdiv d * d + n.tmod d = n)

#eval falsify { seed := 42 } (fun n : Int => n.tmod 256 ≥ 0)
```

A pass counts exactly `tests` successful trials, with `tests` greater than zero, and gives no proof of the law.
`Property.search` returns the accepted inputs of a pass.
`check_passed` proves that a pass of `check` comes from a `Property.search` pass whose accepted inputs number exactly `tests`, with `tests` greater than zero, and that the check of each accepted input returns `some true`.
A run that reaches `maxDiscards` before `tests` successful trials gives up and reports both the successful and the discarded trial counts.
A run configured with `tests := 0` gives up.
A false guard discards the trial.
Replay a failure with the same configuration and generator definitions.
The shrinker accepts the first failing candidate at each step and stops at a local minimum or the configured limit.
For Boolean predicates, `falsify` returns both the diagnostic result and the typed witness used by `falsify_sound`.

## Guard-literal dictionary

`Config.guards` carries a `GuardDict` of `UInt8`, `UInt16`, `UInt32`, `UInt64`, `Int`, `Nat`, and `String` literals that CoreIR extracts from guards.
The default dictionary is empty.

```lean
#eval falsifyLaw "trap" { guards := { u8 := [7] } } (fun acc : UInt8 => acc != 7)
```

An integer generator draws boundary values and uniform values with equal weight when the dictionary for its type is empty.
When the dictionary is non-empty, it draws boundary values, dictionary values, and uniform values with equal weight.
`Int64` draws the in-range literals of the `Int` dictionary.
`String` draws a dictionary literal with weight one third when the `String` dictionary is non-empty.
`Gen.guards` reads the dictionary inside a generator and `Gen.withGuards` replaces it.

## Machine invariants

```lean
import KayoPlausible
open KayoPlausible

def tick (s : Nat) : Option Nat := some (s + 1)
def counter : StepGen Nat tick := ⟨pure (some 0), fun _ => []⟩

#eval falsifyLaw "counter bound" {}
  (counter.invariant (· < 4) (fun s t => s!"{s} → {t}"))
```

`StepGen` draws an initial state and a depth between zero and the current size.
An initial-state generator returns `none` when it cannot produce a state, and the trial is discarded.
`onReachable` compares the initial state with the endpoint, stopping at a terminal state.
`onStep` and `invariant` use the adjacent pair at that depth or the last available edge.
A terminal initial state has no edge and is discarded.
Each shrink replays the machine with a smaller depth or a smaller initial state.
Use `ArbitrarySuchThat` to generate and shrink initial states with a proof of a precondition, as in `KayoPlausible/Examples.lean`.
Its generator returns `none` when it cannot satisfy the precondition.

## Three-valued results

`NotFalsified r` holds an `Option Bool` check result, where `none` means that the check ran out of fuel or did not apply.
`NotFalsified` is a one-field structure with no `Decidable` instance, so `unfold` and `simp` cannot reduce it to the decidable proposition `r ≠ some false`.
`kayo_plausible` refuses a goal that places it under a connective other than `∀`, `→`, `∧`, and `∨`.
Prove a `NotFalsified` goal with the anonymous constructor.

A trial has one of four verdicts: `holds`, `fails`, `vacuous`, and `unknown`.
A false premise of `→` gives `vacuous`.
A `none` check result or a failed draw gives `unknown`.
`∧` gives `fails` when an operand fails, otherwise `unknown` when an operand is unknown, otherwise `vacuous` when both operands are vacuous, and otherwise `holds`.
`∨` gives `holds` when an operand holds, otherwise `vacuous` when an operand is vacuous, otherwise `unknown` when an operand is unknown, and otherwise `fails`.
A trial whose verdict is `vacuous` or `unknown` is discarded.

## Crash simulation

`ExecCrashModel.enabled` decides whether a state can step or terminate, and it has no default.
`CrashSimCheck.crash` requires the specification state to be enabled, as `CrashSim.crash_sim` does.
`CrashSimCheck.run` requires the specification recovery state to be able to step or finish before a crash during recovery, as `CrashSim.recover_crash_sim` does.
`CrashSimCheck.crash_sound` and `CrashSimCheck.recover_sound` relate a `some true` result to `Sem.withCrash` for models that satisfy `ExecCrashModel.Sound`.
