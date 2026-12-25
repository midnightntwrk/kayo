# KORE-in-Kayo (`semantics/kore-in-kayo/`)

`kore-in-kayo` specifies the KORE language in the Kayo DSL.
It is verified by `kayo hillclimb` and is placed beside [`semantics/kayo-lang/`](../kayo-lang/).
It holds one bidirectional `LR(1)` grammar, the static validity checks (P1), the evaluator (P2), and the refuter of theories without a model (P3).
Its corpus holds 612 curated cases and the 5,769 cases of the KORE-in-K specification: 2,849 `FLOW` cases, the same 2,849 cases in explicit mode, and 71 `LEGACY` definitions kompiled by K 7.1.337.
The cases were imported once.
Each case is a self-contained `.kore` file.
The package must not read a file of the KORE-in-K specification: neither the gate nor a tool under `tools/` depends on it.

The specification is incomplete.
It gives the expected end on 4,683 of the 5,769 imported cases (81.2%).
It answers a ticket on 997 cases and a wrong end on 89 cases.
See [Regression corpus](#regression-corpus).

## Architecture

All parsing, validation, normalization, hook evaluation, rewriting and refutation of KORE must be written in Kayo under `spec/`.
`tools/gen_registry.py` must not read a `.kore` file (`C-04`).

| Path | Role |
|---|---|
| `spec/kayo.toml` | Package manifest: 121 types and 2,629 functions. |
| `spec/ast.kayo`, `spec/syntax.kayo` | Syntax tree, and `grammar Kore : KoreLex <-> KoreDoc`. A document is a KORE definition, or a request `#run MOD #default\|#explicit (...) { start }` followed by a definition. |
| `spec/pretty.kayo`, `spec/helpers.kayo` | Canonical printer, and string and list helpers. |
| `spec/faults.kayo`, `spec/normalize.kayo`, `spec/signature.kayo`, `spec/domain.kayo`, `spec/priority.kayo`, `spec/validate.kayo` | P1: literal faults (`t492` outranks `t807`), associativity chains (`t691`), module scopes, domains, priorities, and the refusals in normative order. |
| `spec/open-points.toml` | Registry of the 166 open-point parameters: the entry, the alternatives, and the default or the choice policy of each. It is the source of `spec/readings_data.kayo`, and a change to a reading must be made here. |
| `spec/readings.kayo`, `spec/readings_data.kayo` | The open-point parameters and their readings in `#default` and `#explicit` mode. `readings_data.kayo` is generated from `open-points.toml`. |
| `spec/theory.kayo`, `spec/matching.kayo`, `spec/values.kayo`, `spec/eval.kayo`, `spec/facts.kayo`, `spec/conditional.kayo`, `spec/anywhere.kayo`, `spec/probe.kayo` | P2: rule and equation index, matching, value identity, rewriting, entailment, conditional ends, apartness under `anywhere` equations, and the open points of an explicit request. |
| `spec/hooks.kayo`, `spec/hook_views.kayo`, `spec/builtins_*.kayo`, `spec/mint_width.kayo` | Hooks of the namespaces `BOOL`, `INT`, `KEQUAL`, `STRING`, `BUFFER` (string buffers), `BYTES`, `LIST`, `SET`, `MAP`, `RANGEMAP`, `JSON`, `MINT`, `FLOAT`, `SUBSTITUTION`, `IO` and `FFI`. |
| `spec/rulings.kayo`, `spec/refute.kayo`, `spec/refute_hooks.kayo`, `spec/refute_ground.kayo` | P3: `nomodel` ends, `unwritable` ends, and the ticket `priority-off-form`. |
| `spec/main.kayo` | Entrypoints `eval_kore_source`, `check_kore_source`, `parse_kore_ok`, `parse_kore_result` and `canon_end_source`, 37 of the 84 laws, and 30 self-tests. |
| `hillclimb.toml` | Gate manifest: 612 curated cases, three `[[corpus]]` entries, 127 obligations (111 `[[obligation]]` and 16 `[[fmt_pattern]]`), and 407 properties. |
| `MUTATIONS.toml` | 268 misreadings of KORE. The cases of the domain `core` must kill each of them. |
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
cases = 612
owner = "[[case]] entries with the tag `core`"
call_fuel = 100_000
subjects = ["core-eval", "native"]
analyses = ["coverage", "mutations", "review", "static-check", "fmt"]

[symbolic]
cases = 8
owner = "`[domain.symbolic]`, a subset of `core`"
call_fuel = 100_000
subjects = ["symbolic"]
analyses = ["static-check"]

[kore_lean]
cases = 6
owner = "`[domain.kore_lean]`, a subset of `core`"
call_fuel = 100_000
subjects = ["kore-lean"]
analyses = ["static-check"]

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
Fourteen curated cases raise `call_fuel`, to at most 3,000,000.
`open-c11816-anywhere-identity-bound-side-second-explicit` needs the greatest limit: the probe weighs two open points together, and no smaller case of the corpus kills the mutation `injective-point-not-counted-beside`.
`unsupported-c6451-n3zero2-overload-form-other-symbol` has `call_fuel = 400_000`, because the mutation `unreached-equation-weighed` exhausts the default limit on this case.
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
- 44 rows raise `call_fuel` over the corpus limit, to at most 6,000,000. These cases need between 1.03 and 4.38 million calls. The limit of a row is at least 1.25 times the measured need.

The 380 properties `same-theory-*` state that two presentations of one theory have the same end.
80 of them carry `waive = "member-gap-or-waived"`, because a member is not graded `Holds`.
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
The command grades all 6,381 cases on `native`, the 612 curated cases on `core-eval`, the 8 cases of `[domain.symbolic]` on `symbolic`, and the 6 cases of `[domain.kore_lean]` on `kore-lean`.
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
A run took 286 s with no cached `kore-lean` corpus result, and the next run took 42 s with those results cached.

| Check | Holds / total | Share |
|---|---|---|
| Subject Checks (projection: result (end), static-check (check), fmt (fmt)) | 5,295 / 6,381 | 83.0% |
| Canonical Kayo Legs (5) | 5 / 5 | 100% |
| fmt:grammar:Kore | 612 / 612 | 100% |
| static-check:core-eval | 612 / 612 | 100% |
| static-check:kore-lean | 6 / 6 | 100% |
| static-check:lean | 62 / 62 | 100% |
| static-check:native | 612 / 612 | 100% |
| static-check:symbolic | 8 / 8 | 100% |
| Specification self-tests by leg | 150 / 150 | 100% |
| Rule & Step Obligations (dynamic hits) | 2,629 / 2,629 | 100% |
| Grammar Productions (dynamic hits) | 47 / 47 | 100% |
| Declared Obligations (hillclimb.toml) | 127 / 127 | 100% |
| Spec Misunderstandings (MUTATIONS.toml) | 268 / 268 | 100% |
| Mutant Kills (surface/core=4, grammar=4) | 8 / 8 | 100% |
| Declared Properties (hillclimb.toml) | 327 / 407 | 80.3% |
| Lean Proof Package [Lean 4] | 4,446 / 4,446 | 100% |
| Explicit Laws [Z3] | 84 / 84 | 100% |
| Fuel Monotonicity [Lean 4] | 437 / 437 | 100% |
| Arithmetic Bounds [Z3, advisory] | 14 / 14 | 100% |
| Grammar Unambiguity [LL(1) / LR(1)] | 1 / 1 | 100% |
| Human Sign-Off (REVIEW.toml) | 0 / 642 | 0.0% |
| Spec Property Assertions | 3 / 3 | 100% |
| Semantic Coverage (depth=1) | 12,748 / 15,767 | 80.9% |
| Grammar Tooling [TextMate / Tree-sitter] | 1 / 1 | 100% |
| Grammar Cross-Leg Parity (Kore; finished 100.0%) | 276 / 276 | 100% |
| Digest & Blast-Radius Invariants | 12 / 12 | 100% |
| Formatter & Lint Completeness (grammar:Kore) | 285 / 285 | 100% |
| Formatter 2D (grammar:Kore) | 31 / 31 | 100% |
| Universal Metamorphic Formatter Operators (grammar:Kore) | 9 / 9 | 100% |

- **Subject checks.** The remaining 1,086 cases are 997 `Gap` and 89 `Waived`. No case is `XPass` and none fails.
- **Pruning.** `--prune` with all mutations lists no curated case: each of the 612 adds an obligation.
- **Legs.** All five legs run. `symbolic` runs on 8 small cases and `kore-lean` on 6, and each set includes one rewriting request.
- **Cost of `kore-lean`.** Each evaluation loads the emitted definition of about 27 MB, which takes about 50 to 60 s on the measured host whatever the case. A case of `[domain.kore_lean]` costs two evaluations, one for each projection, unless the results are cached. An evaluation that exceeds 180 s is not graded, so a case added to this domain should be measured first: `run-default-right-assoc` took more than 100 s.
- **Declared properties.** The remaining 80 properties are waived. None is `XPass` and none fails.
- **Self-tests.** The 30 self-tests on the five legs `core-eval`, `native`, `symbolic`, `lean` and `kore-lean` are 150 checks.
- **Work bound.** `kore-lean` evaluates a self-test under a fixed work allowance and answers `unsupported:search-bound` past it. A self-test must not evaluate a request in explicit mode, which probes each open point. Such a request belongs in the corpus.
- **Lean.** The gate grades the 62 cases of `[domain.lean]` on the `lean` leg.
  The package `lean/` holds the emitted `Spec`, proofs about normalization (`Proofs`), and proofs that `Spec` agrees with `kore-in-lean` on syntax, sort substitution, scalar hooks and ends (`Equiv`).
  `Equiv/Examples.lean` checks concrete terms and ends in Lean.
  The integration test `varint_and_kore_equivalence_proofs` builds and audits the package.
- **Misreadings.** The gate kills all 268 mutations of `MUTATIONS.toml`. The automatic mutants are a sample of 8, and another sample can hold a survivor.
- **Format block.** No mutation edits the `format` block of `spec/syntax.kayo`. The mutation check runs `eval_kore_source` and `check_kore_source`, which do not use the formatter, so such a mutation always survives. The three formatter checks of the table cover this block.

### Regression corpus by expected end

| Expected end | Cases | `Holds` | `Gap` | `Waived` |
|---|---|---|---|---|
| `finals` | 3,915 | 3,290 | 601 | 24 |
| `open` | 899 | 520 | 318 | 61 |
| `nomodel` | 656 | 586 | 66 | 4 |
| `refused` | 129 | 129 | 0 | 0 |
| `unwritable` | 29 | 29 | 0 | 0 |
| `undetermined` | 90 | 78 | 12 | 0 |
| `unsupported` | 51 | 51 | 0 | 0 |
| **All** | 5,769 | **4,683** | 997 | 89 |

| Corpus | Cases | `Holds` | `Gap` | `Waived` |
|---|---|---|---|---|
| `flow` | 2,849 | 2,473 | 370 | 6 |
| `flow-explicit` | 2,849 | 2,139 | 627 | 83 |
| `legacy` | 71 | 71 | 0 | 0 |

58 cases have an expectation that the KORE-in-K specification waives: 15 `Holds`, 39 `Gap` and 4 `Waived`.

### Known-wrong rows

85 rows carry `waive = "known-wrong:<kinds>"`.
A correction must not break another expectation of the corpus.
The first five classes conflict with another expectation or with the KORE-in-K schema, and need a ruling on the expectation.

| Class | Rows | Cases |
|---|---|---|
| The expectation opens `t396` although no reading of `t396` gives another end, or although a sibling expectation counts it otherwise | 14 | `c5490`, `c5491`, `c5581`, `c5624`, `c9602`, `c9603`, `c10917`, `c11460`, `c11461`, `c11462`, `c11463`, `c12426`, `c12427`, `c12428` |
| The expectation counts `t400` for a constructor with a written one-value axiom, which the entry of `t400` excludes since 2026-12-12 | 5 | `c5400`, `c5403`, `c5404`, `c5531`, `c9721` |
| The expectation opens a point whose readings differ only in how a value is named, against `SCHEMA.md` 2.3 | 11 | `c324`, `c761`, `c762`, `c810`, `c834`, `c952`, `c980`, `c1323`, `c4091`, `c4308`, `c8046` |
| The explicit expectation is the end of the decided default, although a sibling expectation is open | 5 | `c7602`, `c9564`, `c9574`, `c12937`, `c12938` |
| The expectation differs from a sibling expectation or from its own argument in one cited entry or in the form of the end | 8 | `c506`, `c1280`, `c4960`, `c5196`, `c5671`, `c5972`, `c8008` |
| The specification is wrong or incomplete, and no general correction is known | 42 | `c230`, `c321`, `c758`, `c821`, `c822`, `c873`, `c994`, `c1130`, `c1255`, `c1308`, `c1311`, `c1338`, `c1412`, `c2085`, `c2105`, `c2106`, `c2181`, `c2182`, `c2520`, `c3939`, `c4200`, `c4202`, `c4536`, `c4921`, `c4940`, `c5440`, `c5562`, `c5643`, `c5655`, `c6290`, `c6963`, `c7504`, `c7508`, `c8026`, `c8034`, `c8116`, `c8117`, `c8401`, `c9660`, `c10609` |

### Time against `kore.k`

| Case | `kore.k` | `kore-in-kayo` (native) |
|---|---|---|
| `c36-cell-key-twice` | 1,613 s, run alone | 7.9 s |
| `c20-map-key-fixed` | 8,391 s, at a host load of about 150 | 5.8 s |
| `c35-cell-map` | not finished in 3 h, at a host load of 150 to 190 | 7.0 s |

The times of `kore.k` were measured on a differently loaded host, so the ratios are orders of magnitude only.
