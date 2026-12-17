# KORE Specification & Certified Execution Overview

This document summarizes the semantic contract shared by the normative corpus in [`semantics/kore/`](../../semantics/kore/README.md), the Rust engine in [`crates/`](../../ARCHITECTURE.md), and the Lean 4.37.0 foundation in [`kore-in-lean/`](../../kore-in-lean/README.md).

## 1. Unit of Meaning

A KORE execution request consists of four inputs:
1. A KORE **definition** (a list of modules declaring sorts, hooked sorts, symbols, hooked symbols, aliases, axioms, and claims).
2. A **selected module name** whose import closure defines the visible signature and theory.
3. A **start pattern** to evaluate and rewrite.
4. A **partial assignment of readings** for open semantic points registered in [`semantics/kore/open-points.toml`](../../semantics/kore/open-points.toml).

In `KoreLean.Logic` (72 isolated Lean modules with zero parser, host, or search dependencies), every pattern denotes a set of elements inside each admissible model's sort carrier (`⟦p⟧_{M,ρ} ⊆ M_s`).
Two model classes are kept distinct:
- **`Written`:** interprets every raw axiom literally with no priority or closed-world restriction.
- **`Frame.Lawful`:** interprets K's operational rewrite theory (numeric priority exclusion with `owise` at 200, transition closure permitting only licensed steps, attribute conventions, and hook graphs).

## 2. Readings: Strict Mode vs. Default / Policy Mode

Where historical K documentation or implementations disagree, KORE treats each ambiguity as an explicit named **open-point parameter** rather than silently hard-coding behavior.
All 166 open points are decided in [`semantics/kore/open-points.toml`](../../semantics/kore/open-points.toml) (see [DECISION-INDEX.md](DECISION-INDEX.md)):
- **Explicit / Strict mode:** Only readings explicitly passed by the caller apply.
  If an execution depends on an unassigned open point, the evaluator returns `open(<entry-ids>)`.
- **Default / Policy mode (`--fixed-defaults`):** Unassigned parameters receive their decided default reading (or per-instance policy for the 10 instance-dependent rules).
  Explicit caller readings always override defaults.
  Supplying two conflicting readings for one parameter is inadmissible (`unsupported:readings-inadmissible`).

## 3. The Seven Classified End Kinds

Every terminating evaluation produces one of seven classified ends:

| End Kind | Meaning | Soundness Requirement (`Catalogue.Holds`) |
|---|---|---|
| **`finals`** | Set of reachable final patterns (`Fin(⟦start⟧)`) | Every pattern is well-sorted and writable, and the union of their denotations equals `Fin(⟦start⟧)` in every realizing frame (`P2`). |
| **`nomodel`** | The theory has no realizing model (`¬ P3`), citing the conflicting ruling IDs | Every cited ruling applies and `¬ P3` holds mathematically. |
| **`refused`** | The request fails static validity (`¬ P1`), naming the refusal ruling ID | `¬ P1` holds and the refusal reason matches the first failure. |
| **`open`** | Execution depends on one or more unassigned open-point parameters | Each cited parameter is registered, reached, and unassigned. |
| **`undetermined`** | No writable pattern set equals `Fin(⟦start⟧)` across all realizing models | If a model exists (`P3`), no writable `finals` list satisfies `P2`. |
| **`unwritable`** | Reachable final values are uniquely fixed, but the signature lacks a constructor/writer to spell them | The required writer role is absent and the unspellable value is forced in every realizing model. |
| **`unsupported`** | The evaluator declines to claim a value, naming a registered `unsupported:<slug>` ticket from [`TICKETS.toml`](../../semantics/kore/TICKETS.toml) | Always semantically sound (makes no false value claim); ticket ID must be registered. |

Budget exhaustion (`--budget=N`) is **not** a classified end and conveys no negative semantic information (CLI exit status `3`).

## 4. Projections (`P1–P4`) and Evaluator Obligations (`T1–T5`)

### Semantic Projections
- **`P1` (Static Validity):** Import closure, sort/symbol declarations, sort instantiation, variable scoping, and surface syntax checks.
- **`P2` (Ground & Conditioned Operational Semantics):** Exact equality between reported `finals` and reachable final elements in every realizing frame.
- **`P3` (Model Existence):** Existence of at least one realizing frame (`HasModel`), separating genuine answers from vacuous universal claims.
  Checked by `kore-lean-model` across 6 certified decidable fragments plus bounded refutation.
- **`P4` (Reachability):** One-path (`μX.(q ∨ ◇X)`) and all-path (`μX.(q ∨ (◇⊤ ∧ □X))`) reachability in realizing frames.

### Evaluator Obligations (in `kore-in-lean/KoreLean/Obligations.lean`)
- **`T1` (Validity):** Refuses if and only if the request is invalid, with the matching refusal reason.
  *Status:* Kernel-proved (`Exec.t1`, `Exec.t1_source`, `Rulings.t1`, `CLI.evaluate_sound`).
- **`T2` (Observation Stability):** Every input either returns no answer at all finite budgets or stabilizes to a unique classified answer once budget is sufficient.
  *Status:* Kernel-proved unconditionally (`Exec.t2`, `Backend.t2`).
- **`T3` (Soundness):** Every classified answer holds in `Catalogue.Holds` (including `P2` for `finals` and `¬ P3` for `nomodel`).
  *Status:* Kernel-proved for the deployed runtime (`Backend.runtime_sound`, `Backend.Sound.graph`, `Rulings.Structural.replay_sound`, `Parser.RuleAliases.transfer`, `CLI.evaluate_sound`) with **0 `sorry`**, **0 `native_decide`**, **0 standalone `axiom`**, and transitive axioms strictly within `{propext, Classical.choice, Quot.sound}`.
- **`T4` (Completeness):** Every independently owed finite derivation within the decidable boundary yields matching `finals`.
  *Status:* Kernel-proved for closed ground and stationary fragments; empirically verified at **100% (`2,918 / 2,918`)** across `FLOW.toml` (`2,847/2,847`) and `LEGACY-FLOW.toml` (`71/71`) in ~3.7 s with full certificate replay.
- **`T5` (Written Evaluator Fixed Point):** Running the compiled K-written KORE evaluator (`semantics/kore/kore.k`, 21,311 sentences) inside `kore-lean` agrees with running `kore-lean` directly (`E(lift(x)) ≈ E(x)`).
  *Status:* Written codec fidelity and conditional `SelfHost.WrittenFixed` are kernel-checked; empirically verified with double certificate replay across **14/14 eligible P1/P2 construct families** (`priority`, `rewrite`, `int`, `bool`, `string`, `bytes`, `list`, `set`, `map`, `rangemap`, `mint`, `float`, `malformed`, `t397-default`).

## 5. Certificate Replay & Trust Boundary

`kore-lean` separates untrusted search from certified checking:
- Graph answers are verified by `Exec.verify` (soundness proved in `Backend.Sound.graph`).
- Early structural ends are verified by `Rulings.Structural.replay` (`Rulings.Structural.replay_sound`).
- Rewrite macro aliases are elaborated under `kk:t419` macro substitution (`Parser.RuleAliases.transfer`).
- Parser round-trip and inductive-grammar equivalence are kernel-proved (`Proofs/Parser/`, plus verified byte-slice lexer equivalence `lex_eq_lexSlice` and indexed signature lookups).

## 6. Stage-3 Readiness (`KoreLean.Bridge`)

`KoreLean.Logic` exports the reusable simulation and compiler-correctness layer (`KoreLean/Bridge/`):
- `Presentation α`, `Covers`, `Lifts`, `Fills`, `ReflectsFinal`, `Coverage.replay`, and `Compiles.safety`.
- Downstream Lean code generators (`kayo-dsl`'s `LeanLayer` and external K/KORE bridges) import `KoreLean.Logic` alone (zero dependency on the parser or interpreter) and connect typed language steps directly to KORE model-theoretic safety and liveness theorems.
