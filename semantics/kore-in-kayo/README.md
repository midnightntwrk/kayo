# KORE-in-Kayo (`semantics/kore-in-kayo/`)

`kore-in-kayo` specifies the KORE language in the Kayo DSL.
It is verified by `kayo hillclimb` and is placed beside [`semantics/kayo-lang/`](../kayo-lang/).
It holds one bidirectional `LR(1)` grammar, the static validity checks (P1), the evaluator (P2), and the refuter of theories without a model (P3).
Its corpus holds 542 curated cases and the 5,769 cases of the KORE-in-K specification: 2,849 `FLOW` cases, the same 2,849 cases in explicit mode, and 71 `LEGACY` definitions kompiled by K 7.1.337.
The cases were imported once.
Each case is a self-contained `.kore` file, and the gate must not read the KORE-in-K specification.

The specification is incomplete.
It gives the expected end on 4,409 of the 5,769 imported cases (76.4%).
It answers a ticket on 1,234 cases and a wrong end on 126 cases.
See [Regression corpus](#regression-corpus).

## Architecture

All parsing, validation, normalization, hook evaluation, rewriting and refutation of KORE must be written in Kayo under `spec/`.
`tools/gen_registry.py` must not read a `.kore` file (`C-04`).

| Path | Role |
|---|---|
| `spec/kayo.toml` | Package manifest: 116 types and 2,532 functions. |
| `spec/ast.kayo`, `spec/syntax.kayo` | Syntax tree, and `grammar Kore : KoreLex <-> KoreDoc`. A document is a KORE definition, or a request `#run MOD #default\|#explicit (...) { start }` followed by a definition. |
| `spec/pretty.kayo`, `spec/helpers.kayo` | Canonical printer, and string and list helpers. |
| `spec/faults.kayo`, `spec/normalize.kayo`, `spec/signature.kayo`, `spec/domain.kayo`, `spec/priority.kayo`, `spec/validate.kayo` | P1: literal faults (`t492` outranks `t807`), associativity chains (`t691`), module scopes, domains, priorities, and the refusals in normative order. |
| `spec/readings.kayo`, `spec/readings_data.kayo` | The open-point parameters and their readings in `#default` and `#explicit` mode. `readings_data.kayo` is generated. |
| `spec/theory.kayo`, `spec/matching.kayo`, `spec/values.kayo`, `spec/eval.kayo`, `spec/conditional.kayo` | P2: rule and equation index, matching, value identity, rewriting, and conditional ends. |
| `spec/hooks.kayo`, `spec/hook_views.kayo`, `spec/builtins_*.kayo`, `spec/mint_width.kayo` | Hooks of the namespaces `BOOL`, `INT`, `KEQUAL`, `STRING`, `BUFFER` (string buffers), `BYTES`, `LIST`, `SET`, `MAP`, `RANGEMAP`, `JSON`, `MINT`, `FLOAT`, `SUBSTITUTION`, `IO` and `FFI`. |
| `spec/rulings.kayo`, `spec/refute.kayo`, `spec/refute_hooks.kayo`, `spec/refute_ground.kayo` | P3: `nomodel` ends, `unwritable` ends, and the ticket `priority-off-form`. |
| `spec/main.kayo` | Entrypoints `eval_kore_source`, `check_kore_source`, `parse_kore_ok`, `parse_kore_result` and `canon_end_source`, 37 of the 87 laws, and 30 self-tests. |
| `hillclimb.toml` | Gate manifest: 542 curated cases, three `[[corpus]]` entries, 93 obligations (77 `[[obligation]]` and 16 `[[fmt_pattern]]`), and 407 properties. |
| `MUTATIONS.toml` | 208 misreadings of KORE. The cases of the domain `core` must kill each of them. |
| `corpus/smoke/` | Files of the curated cases. |
| `corpus/regression/{flow,flow-explicit,legacy}/` | Files of the imported cases, each directory with an `expectations.toml` index. |
| `lean/` | Lean package: the emitted `Spec`, and the proof libraries `Proofs` and `Equiv`. `generate.sh` regenerates `Spec`. |
| `tools/gen_registry.py` | Generator of `spec/readings_data.kayo`. It is the only file that reads the KORE-in-K specification, and the gate does not run it. |

`static-check` runs `check_kore_source`.
It has no oracle: its result states that two legs agree, not that the answer is correct.
`fmt` checks the Kore formatter.

## Corpus

```toml
[core]
cases = 542
owner = "[[case]] entries with the tag `core`"
call_fuel = 100_000
subjects = ["core-eval", "native"]
analyses = ["coverage", "mutations", "review", "static-check", "fmt"]

[regression]
cases = 5_769
owner = "[[corpus]] entries `flow`, `flow-explicit` and `legacy`"
call_fuel = 1_000_000
subjects = ["native"]
analyses = []
```

### Curated cases

A curated case detects regressions and kills mutants.
A case whose ID starts with `unsupported-` pins a ticket, which is a limit of the specification and not a claim about KORE.
`hook-list-c970-cases4-t791-list-get-in-range` has `call_fuel = 200_000`, because the mutation `list-get-negative-size-off-range` exhausts the default limit on this case, and no other case kills it.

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
- 66 rows raise `call_fuel` over the corpus limit, to at most 100,000,000. These cases need between 1.04 and 49.6 million calls. The limit of a row is at least 1.25 times the measured need.

The 380 properties `same-theory-*` state that two presentations of one theory have the same end.
110 of them carry `waive = "member-gap-or-waived"`, because a member is not graded `Holds`.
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
The command grades all 6,311 cases on `native` and the 542 curated cases on `core-eval`.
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

The results were measured on 2026-12-23 on the state of milestone M7.

### Gate

`soundness=FAIL | gate=FAIL`.
Every gate failure is one of 12 laws that Z3 refutes as vacuous: the law still holds after one of its literals is weakened.
The same 12 laws failed before the regression corpus was imported.

| Run | Wall time | Peak memory of one process |
|---|---|---|
| First run after a rebuild of `kayo` | 193 s, at a host load above 70 | 3.8 GiB |
| Second run, with cached results | 8.8 s | 1.5 GiB |

The HTML report has 4.9 MB.

| Check | Holds / total | Share |
|---|---|---|
| Subject Checks (projection: result (end), static-check (check), fmt (fmt)) | 4,951 / 6,311 | 78.4% |
| Canonical Kayo Legs (5) | 2 / 5 | 40.0% |
| fmt:grammar:Kore | 541 / 541 | 100% |
| static-check:core-eval | 542 / 542 | 100% |
| static-check:native | 542 / 542 | 100% |
| static-check:oracle:expected | 0 / 0 | not run |
| Specification self-tests by leg | 120 / 150 | 80.0% |
| Rule & Step Obligations (dynamic hits) | 2,354 / 2,532 | 92.9% |
| Grammar Productions (dynamic hits) | 47 / 47 | 100% |
| Declared Obligations (hillclimb.toml) | 93 / 93 | 100% |
| Spec Misunderstandings (MUTATIONS.toml) | 208 / 208 | 100% |
| Mutant Kills (surface/core=4, grammar=4) | 8 / 8 | 100% |
| Declared Properties (hillclimb.toml) | 297 / 407 | 72.9% |
| Explicit Laws [Z3] | 75 / 87 | 86.2% |
| Fuel Monotonicity [Lean 4] | 0 / 419 | 0.0% |
| Arithmetic Bounds [Z3, advisory] | 14 / 14 | 100% |
| Grammar Unambiguity [LL(1) / LR(1)] | 1 / 1 | 100% |
| Human Sign-Off (REVIEW.toml) | 0 / 572 | 0.0% |
| Spec Property Assertions | 1 / 2 | 50.0% |
| Semantic Coverage (depth=1) | 11,183 / 15,333 | 72.9% |
| Grammar Tooling [TextMate / Tree-sitter] | 1 / 1 | 100% |
| Grammar Cross-Leg Parity (Kore) | 256 / 256 | 100% |
| Digest & Blast-Radius Invariants | 11 / 11 | 100% |
| Formatter & Lint Completeness (grammar:Kore) | 285 / 285 | 100% |
| Formatter 2D (grammar:Kore) | 31 / 31 | 100% |
| Universal Metamorphic Formatter Operators (grammar:Kore) | 9 / 9 | 100% |

- **Subject checks.** The remaining 1,360 cases are 1,234 `Gap` and 126 `Waived`. No case is `XPass` and none fails.
- **Declared properties.** The remaining 110 properties are waived. None is `XPass` and none fails.
- **Self-tests.** The 30 self-tests on the five legs `core-eval`, `native`, `symbolic`, `lean` and `kore-lean` are 150 checks. The 30 checks of `kore-lean` did not run, because its toolchain was missing on the host.
- **Work bound.** `kore-lean` evaluates a self-test under a fixed work allowance and answers `unsupported:search-bound` past it. A self-test must not evaluate a request in explicit mode, which probes each open point. Such a request belongs in the corpus.
- **Lean.** The gate grades no corpus case on the `lean` leg.
  The package `lean/` holds the emitted `Spec`, proofs about normalization (`Proofs`), and proofs that `Spec` agrees with `kore-in-lean` on syntax, sort substitution, scalar hooks and ends (`Equiv`).
  `Equiv/Examples.lean` checks concrete terms and ends in Lean.
  The integration test `varint_and_kore_equivalence_proofs` builds and audits the package.
- **Misreadings.** The gate kills all 208 mutations of `MUTATIONS.toml`. The automatic mutants are a sample of 8, and another sample can hold a survivor.
- **Format block.** No mutation edits the `format` block of `spec/syntax.kayo`. The mutation check runs `eval_kore_source` and `check_kore_source`, which do not use the formatter, so such a mutation always survives. The three formatter checks of the table cover this block.

### Regression corpus by expected end

| Expected end | Cases | `Holds` | `Gap` | `Waived` |
|---|---|---|---|---|
| `finals` | 3,915 | 3,104 | 769 | 42 |
| `open` | 899 | 450 | 373 | 76 |
| `nomodel` | 656 | 583 | 66 | 7 |
| `refused` | 129 | 129 | 0 | 0 |
| `unwritable` | 29 | 29 | 0 | 0 |
| `undetermined` | 90 | 63 | 26 | 1 |
| `unsupported` | 51 | 51 | 0 | 0 |
| **All** | 5,769 | **4,409** | 1,234 | 126 |

| Corpus | Cases | `Holds` | `Gap` | `Waived` |
|---|---|---|---|---|
| `flow` | 2,849 | 2,391 | 438 | 20 |
| `flow-explicit` | 2,849 | 1,947 | 796 | 106 |
| `legacy` | 71 | 71 | 0 | 0 |

58 cases have an expectation that the KORE-in-K specification waives: 15 `Holds`, 39 `Gap` and 4 `Waived`.

### Time against `kore.k`

| Case | `kore.k` | `kore-in-kayo` (native) |
|---|---|---|
| `c36-cell-key-twice` | 1,613 s, run alone | 7.9 s |
| `c20-map-key-fixed` | 8,391 s, at a host load of about 150 | 5.8 s |
| `c35-cell-map` | not finished in 3 h, at a host load of 150 to 190 | 7.0 s |

The times of `kore.k` were measured on a differently loaded host, so the ratios are orders of magnitude only.
