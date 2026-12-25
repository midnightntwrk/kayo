# KORE-in-Kayo (`semantics/kore-in-kayo/`)

`kore-in-kayo` specifies the KORE language in the Kayo DSL.
It is verified by `kayo hillclimb` and is placed beside [`semantics/kayo-lang/`](../kayo-lang/).
It holds one bidirectional `LR(1)` grammar, the static validity checks (P1), the evaluator (P2), and the refuter of theories without a model (P3).
Its corpus holds 626 curated cases and the 5,769 cases of the KORE-in-K specification: 2,849 `FLOW` cases, the same 2,849 cases in explicit mode, and 71 `LEGACY` definitions kompiled by K 7.1.337.
The cases were imported once.
Each case is a self-contained `.kore` file.
The package must not read a file of the KORE-in-K specification: neither the gate nor a tool under `tools/` depends on it.

The specification is incomplete.
It gives the expected end on 4,769 of the 5,769 imported cases (82.7%).
It answers a ticket on 960 cases and a wrong end on 40 cases.
See [Regression corpus](#regression-corpus).

## Architecture

All parsing, validation, normalization, hook evaluation, rewriting and refutation of KORE must be written in Kayo under `spec/`.
`tools/gen_registry.py` must not read a `.kore` file (`C-04`).

| Path | Role |
|---|---|
| `spec/kayo.toml` | Package manifest: 121 types and 2,641 functions. |
| `spec/ast.kayo`, `spec/syntax.kayo` | Syntax tree, and `grammar Kore : KoreLex <-> KoreDoc`. A document is a KORE definition, or a request `#run MOD #default\|#explicit (...) { start }` followed by a definition. |
| `spec/pretty.kayo`, `spec/helpers.kayo` | Canonical printer, and string and list helpers. |
| `spec/faults.kayo`, `spec/normalize.kayo`, `spec/signature.kayo`, `spec/domain.kayo`, `spec/priority.kayo`, `spec/validate.kayo` | P1: literal faults (`t492` outranks `t807`), associativity chains (`t691`), module scopes, domains, priorities, and the refusals in normative order. |
| `spec/open-points.toml` | Registry of the 166 open-point parameters: the entry, the alternatives, and the default or the choice policy of each. It is the source of `spec/readings_data.kayo`, and a change to a reading must be made here. |
| `spec/readings.kayo`, `spec/readings_data.kayo` | The open-point parameters and their readings in `#default` and `#explicit` mode. `readings_data.kayo` is generated from `open-points.toml`. |
| `spec/theory.kayo`, `spec/matching.kayo`, `spec/values.kayo`, `spec/eval.kayo`, `spec/facts.kayo`, `spec/conditional.kayo`, `spec/anywhere.kayo`, `spec/probe.kayo` | P2: rule and equation index, matching, value identity, rewriting, entailment, conditional ends, apartness under `anywhere` equations, and the open points of an explicit request. |
| `spec/hooks.kayo`, `spec/hook_views.kayo`, `spec/builtins_*.kayo`, `spec/mint_width.kayo` | Hooks of the namespaces `BOOL`, `INT`, `KEQUAL`, `STRING`, `BUFFER` (string buffers), `BYTES`, `LIST`, `SET`, `MAP`, `RANGEMAP`, `JSON`, `MINT`, `FLOAT`, `SUBSTITUTION`, `IO` and `FFI`. |
| `spec/rulings.kayo`, `spec/refute.kayo`, `spec/refute_hooks.kayo`, `spec/refute_ground.kayo` | P3: `nomodel` ends, `unwritable` ends, and the ticket `priority-off-form`. |
| `spec/main.kayo` | Entrypoints `eval_kore_source`, `check_kore_source`, `parse_kore_ok`, `parse_kore_result` and `canon_end_source`, 37 of the 84 laws, and 36 self-tests. |
| `hillclimb.toml` | Gate manifest: 626 curated cases, three `[[corpus]]` entries, 134 obligations (118 `[[obligation]]` and 16 `[[fmt_pattern]]`), and 407 properties. |
| `MUTATIONS.toml` | 292 misreadings of KORE. The cases of the domain `core` must kill each of them. |
| `corpus/smoke/` | Files of the curated cases. |
| `corpus/regression/{flow,flow-explicit,legacy}/` | Files of the imported cases, each directory with an `expectations.toml` index. |
| `lean/` | Lean package: the emitted `Spec`, and the proof libraries `Proofs` and `Equiv`. `generate.sh` regenerates `Spec`. |
| `tools/gen_registry.py` | Generator of `spec/readings_data.kayo`. It reads `spec/open-points.toml` only, and the gate does not run it. |

`static-check` runs `check_kore_source`.
It has no oracle: its result states that two legs agree, not that the answer is correct.
`fmt` checks the Kore formatter.

## Corpus

```toml
[core]
cases = 626
owner = "[[case]] entries with the tag `core`"
call_fuel = 300_000
subjects = ["core-eval", "native"]
analyses = ["coverage", "mutations", "review", "static-check", "fmt"]

[symbolic]
cases = 8
owner = "`[domain.symbolic]`, a subset of `core`"
call_fuel = 300_000
subjects = ["symbolic"]
analyses = ["static-check"]

[kore_lean]
cases = 6
owner = "`[domain.kore_lean]`, a subset of `core`"
call_fuel = 300_000
subjects = ["kore-lean"]
analyses = ["static-check"]

[regression]
cases = 5_769
owner = "[[corpus]] entries `flow`, `flow-explicit` and `legacy`"
call_fuel = 3_000_000
subjects = ["native"]
analyses = []
```

### Curated cases

A curated case detects regressions and kills mutants.
A case whose ID starts with `unsupported-` pins a ticket, which is a limit of the specification and not a claim about KORE.
33 curated cases raise `call_fuel`, to at most 60,000,000.
`open-c11816-anywhere-identity-bound-side-second-explicit` needs `call_fuel = 9_000_000`: the probe weighs two open points together, and no smaller case of the corpus kills the mutation `injective-point-not-counted-beside`.
`unsupported-c6451-n3zero2-overload-form-other-symbol` has `call_fuel = 1_000_000`, because the mutation `unreached-equation-weighed` exhausts the default limit on this case.
`hook-list-c970-cases4-t791-list-get-in-range` has `call_fuel = 600_000`, because the mutation `list-get-negative-size-off-range` exhausts the default limit on this case, and no other case kills it.

### Regression corpus

The ID of a case is its file name without the extension.
An ID is the name of the KORE-in-K program, followed by `--<entry>.<reading>` for each written reading, and by `--explicit` in explicit mode.

An `expectations.toml` row states the end of one case and its pin.

| Row | Grade | Meaning |
|---|---|---|
| `expect` | `Holds` | The specification gives the expected end. |
| `expect`, `gap` | `Gap` | The specification answers the ticket `gap`. It makes no claim about the case. |
| `expect`, `waive = "known-wrong:<kinds>"` | `Waived` | The specification gives an end that the corpus does not expect. |
| `expect`, `waive = "upstream:kore-flow-waiver"` | `Waived` | As above, and the KORE-in-K specification also waives the expectation. |

- The tag `upstream-waived` marks a `gap` row whose expectation the KORE-in-K specification waives.
- A case whose pin is stale is graded `XPass` and fails the gate. The pin must then be removed.
- An expected `finals` end is stated in the canonical spelling of `canon_end_source`, which is part of the specification. A fault that maps two different patterns to one text is not detected.
- 57 rows raise `call_fuel` over the corpus limit, to at most 200,000,000. `List::fold` is charged one call for each step, so a limit is larger than the number of function calls.

The 380 properties `same-theory-*` state that two presentations of one theory have the same end.
75 of them carry `waive = "member-gap-or-waived"`, because a member is not graded `Holds`.
Such a waiver becomes an `XPass` when both members hold and agree.

## Verification commands

Run each command from the root of the `kayo` repository.

### Typecheck and laws
```sh
./target/release/kayo dsl check semantics/kore-in-kayo/spec/kayo.toml
./target/release/kayo dsl prove semantics/kore-in-kayo/spec/kayo.toml
```

### Self-tests
```sh
./target/release/kayo dsl run semantics/kore-in-kayo/spec/kayo.toml
```
Run this command for a quick local self-test check.
The gate also rejects any self-test that returns `bool(false)` or refuses, even when every leg produces the same failure.
`dsl run` exits with status 1 when a self-test fails.

### Gate
```sh
./target/release/kayo hillclimb semantics/kore-in-kayo --gate
```
The command grades all 6,395 cases on `native`, the 626 curated cases on `core-eval`, the 8 cases of `[domain.symbolic]` on `symbolic`, and the 6 cases of `[domain.kore_lean]` on `kore-lean`.
It also runs the self-tests, laws, mutations, coverage and formatter checks.
`--html FILE` writes the report.
The number of automatic mutants is set by `--per-spec-mutants` (default 8) and has no key in the manifest.

### Work list
```sh
./target/release/kayo hillclimb semantics/kore-in-kayo --no-prove --no-fuzz --no-mutations --next
```
`--next` lists each `Gap` with its ticket and its expected end.
`--next-limit N` sets the number of entries.

### Corpus pruning
```sh
./target/release/kayo hillclimb semantics/kore-in-kayo --prune
```
`--prune` lists the curated cases that add no obligation to the others.
It deletes no file.
The option is part of milestone M6 and requires a `kayo` binary that includes it.

### Generated files
```sh
python3 semantics/kore-in-kayo/tools/gen_registry.py
```
`gen_registry.py --check` writes nothing and exits with status 1 when `spec/readings_data.kayo` is stale.

## Verified results

The results were measured on 2026-12-25.

### Gate

`soundness=OK | gate=PASS`.
A cached run took 34 s with `KAYO_KORE_LEAN_JOBS=1` and `--jobs 2`.

| Check | Holds / total | Share |
|---|---|---|
| Subject Checks (projection: result (end), static-check (check), fmt (fmt)) | 5,395 / 6,395 | 84.3% |
| Canonical Kayo Legs (5) | 5 / 5 | 100% |
| fmt:grammar:Kore | 626 / 626 | 100% |
| static-check:core-eval | 626 / 626 | 100% |
| static-check:kore-lean | 6 / 6 | 100% |
| static-check:lean | 62 / 62 | 100% |
| static-check:native | 626 / 626 | 100% |
| static-check:symbolic | 8 / 8 | 100% |
| Specification self-tests by leg | 180 / 180 | 100% |
| Rule & Step Obligations (dynamic hits) | 2,641 / 2,641 | 100% |
| Grammar Productions (dynamic hits) | 47 / 47 | 100% |
| Declared Obligations (hillclimb.toml) | 134 / 134 | 100% |
| Spec Misunderstandings (MUTATIONS.toml) | 292 / 292 | 100% |
| Mutant Kills (surface/core=4, grammar=4) | 8 / 8 | 100% |
| Declared Properties (hillclimb.toml) | 338 / 407 | 83.0% |
| Lean Proof Package [Lean 4] | 4,438 / 4,438 | 100% |
| Explicit Laws [Z3] | 84 / 84 | 100% |
| Fuel Monotonicity [Lean 4] | 436 / 436 | 100% |
| Arithmetic Bounds [Z3, advisory] | 14 / 14 | 100% |
| Grammar Unambiguity [LL(1) / LR(1)] | 1 / 1 | 100% |
| Human Sign-Off (REVIEW.toml) | 0 / 662 | 0.0% |
| Spec Property Assertions | 3 / 3 | 100% |
| Semantic Coverage (depth=1) | 12,844 / 15,819 | 81.1% |
| Grammar Tooling [TextMate / Tree-sitter] | 1 / 1 | 100% |
| Grammar Cross-Leg Parity (Kore; finished 100.0%) | 276 / 276 | 100% |
| Digest & Blast-Radius Invariants | 12 / 12 | 100% |
| Formatter & Lint Completeness (grammar:Kore) | 285 / 285 | 100% |
| Formatter 2D (grammar:Kore) | 31 / 31 | 100% |
| Universal Metamorphic Formatter Operators (grammar:Kore) | 9 / 9 | 100% |

- **Subject checks.** The remaining 1,000 cases are 960 `Gap` and 40 `Waived`. No case is `XPass` and none fails.
- **Pruning.** `--prune` with all mutations lists no curated case: each of the 626 adds an obligation.
- **Legs.** All five legs run. `symbolic` runs on 8 small cases and `kore-lean` on 6, and each set includes one rewriting request.
- **Cost of `kore-lean`.** Each evaluation loads the emitted definition of about 27 MB, which takes about 50 to 60 s on the measured host whatever the case. A case of `[domain.kore_lean]` costs two evaluations, one for each projection, unless the results are cached. An evaluation that exceeds 180 s is not graded, so a case added to this domain should be measured first: `run-default-right-assoc` took more than 100 s.
- **Declared properties.** 69 properties are waived. None is `XPass` and none fails.
- **Self-tests.** The 36 self-tests on the five legs `core-eval`, `native`, `symbolic`, `lean` and `kore-lean` are 180 checks.
- **Work bound.** `kore-lean` evaluates a self-test under a fixed work allowance, which holds one or two rewriting requests, and answers `unsupported:search-bound` past it. A self-test must not evaluate a request in explicit mode, which probes each open point. Such a request belongs in the corpus.
- **Lean.** The gate grades the 62 cases of `[domain.lean]` on the `lean` leg.
  The package `lean/` holds the emitted `Spec`, proofs about normalization (`Proofs`), and proofs that `Spec` agrees with `kore-in-lean` on syntax, sort substitution, scalar hooks and ends (`Equiv`).
  `Equiv/Examples.lean` checks concrete terms and ends in Lean.
  The integration test `varint_and_kore_equivalence_proofs` builds and audits the package.
- **Misreadings.** The gate kills all 292 mutations of `MUTATIONS.toml`. The automatic mutants are a sample of 8, and another sample can hold a survivor.
- **Format block.** No mutation edits the `format` block of `spec/syntax.kayo`. The mutation check runs `eval_kore_source` and `check_kore_source`, which do not use the formatter, so such a mutation always survives. The three formatter checks of the table cover this block.

### Regression corpus by expected end

| Expected end | Cases | `Holds` | `Gap` | `Waived` |
|---|---|---|---|---|
| `finals` | 3,918 | 3,324 | 578 | 16 |
| `open` | 879 | 552 | 304 | 23 |
| `nomodel` | 673 | 606 | 66 | 1 |
| `refused` | 129 | 129 | 0 | 0 |
| `unwritable` | 29 | 29 | 0 | 0 |
| `undetermined` | 90 | 78 | 12 | 0 |
| `unsupported` | 51 | 51 | 0 | 0 |
| **All** | 5,769 | **4,769** | 960 | 40 |

| Corpus | Cases | `Holds` | `Gap` | `Waived` |
|---|---|---|---|---|
| `flow` | 2,849 | 2,488 | 359 | 2 |
| `flow-explicit` | 2,849 | 2,210 | 601 | 38 |
| `legacy` | 71 | 71 | 0 | 0 |

### Known-wrong rows

40 rows carry `waive = "known-wrong:<kinds>"`.
On each of them the specification is wrong or incomplete, and no general correction is known.
A correction must not break another expectation of the corpus.
The cases are `c230`, `c321`, `c758`, `c821`, `c822`, `c873`, `c994`, `c1130`, `c1255`, `c1308`, `c1311`, `c1338`, `c1412`, `c2085`, `c2105`, `c2106`, `c2181`, `c2182`, `c2520`, `c3939`, `c4200`, `c4202`, `c4536`, `c4921`, `c4940`, `c5440`, `c5562`, `c6290`, `c6963`, `c7504`, `c7508`, `c8026`, `c8034`, `c8116`, `c8117`, `c8401`, `c9660`, `c10609`.

### Rulings applied on 2026-12-25

- **Naming alone parts nothing.** A strict end is not open on a point whose readings only name a value, leave it unnamed or give none. The rule replaces the exceptions for `t145`, `t476`, `t532`, `t796`, `t804`, `t843`, `t844`, `t847`, `t848`, `t849` and `float-min-value-off-domain`, and the points once cited for each world hook.
- **Zero steps.** Where no rule applies, the strict end is the start as written. The rule replaces the exception for the `rangemap-` parameters.
- **MInt.** A half-range literal is one machine integer (`t810`), the signed reading reaches the result of `BYTES.getMInt`, and the size of a machine-integer carrier follows from its width at every width, in place of a table of three sorts.
- **Element counts.** `kseq` and `dotk` are no longer exempt from the count of `t400`, and a covering constant opens no count of its own (`t464`).
- **No junk.** A sort with one generating constant equates each valued constant with it, no junk refutes function applications beside rules, and a one-element bound refutes a sort with two parametric generators.
- **Points without a model.** A strict end is open on `t493` or `t396` where a reading of that entry leaves no model.
- **`nomodel` names.** `t745` and `t746` are not named, because they supply only what a connective denotes.
- **Kept distinction.** `memset-empty-off-range`, `bytes-pad-added-length` and `replaceat-end-bound` part an end where another hook reads the byte array, because their readings change its length.

### Time against `kore.k`

| Case | `kore.k` | `kore-in-kayo` (native) |
|---|---|---|
| `c36-cell-key-twice` | 1,613 s, run alone | 7.9 s |
| `c20-map-key-fixed` | 8,391 s, at a host load of about 150 | 5.8 s |
| `c35-cell-map` | not finished in 3 h, at a host load of 150 to 190 | 7.0 s |

The times of `kore.k` were measured on a differently loaded host, so the ratios are orders of magnitude only.
