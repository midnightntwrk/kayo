# KORE-in-Kayo (`semantics/kore-in-kayo/`)

`kore-in-kayo` specifies the KORE language in the Kayo DSL.
It is verified by `kayo hillclimb` and is placed beside [`semantics/kayo-lang/`](../kayo-lang/).
It holds one bidirectional `LR(1)` grammar, the static validity checks (P1), the evaluator (P2), and the refuter of theories without a model (P3).
Its corpus is derived from the 5,769 cases of [`semantics/kore/`](../kore/): 2,849 `FLOW` cases, the same 2,849 cases in explicit mode (`FLOW-EXPLICIT`), and 71 `LEGACY` definitions kompiled by K 7.1.337.

The specification is incomplete.
It gives the expected end on 3,129 of the 5,769 cases (54.2%).
It answers a ticket on 2,201 cases and a wrong end on 439 cases.
See [Full corpus audit](#full-corpus-audit).

## Architecture

All parsing, validation, normalization, hook evaluation, rewriting and refutation of KORE must be written in Kayo under `spec/`.
The Python tools under `tools/` must not parse, print, compare or evaluate KORE (`C-04`).
They read TOML metadata and treat each `.kore` file as opaque bytes.

| Path | Role |
|---|---|
| `spec/kayo.toml` | Package manifest: 90 types and 1,867 functions. |
| `spec/ast.kayo`, `spec/syntax.kayo` | Syntax tree, and `grammar Kore : KoreLex <-> KoreDoc`. A document is a KORE definition, or a request `#run MOD #default\|#explicit (...) { start }` followed by a definition. |
| `spec/pretty.kayo`, `spec/helpers.kayo` | Canonical printer, and string and list helpers. |
| `spec/faults.kayo`, `spec/normalize.kayo`, `spec/signature.kayo`, `spec/domain.kayo`, `spec/priority.kayo`, `spec/validate.kayo` | P1: literal faults (`t492` outranks `t807`), associativity chains (`t691`), module scopes, domains, priorities, and the refusals in normative order. |
| `spec/readings.kayo`, `spec/readings_data.kayo` | The open-point parameters and their readings in `#default` and `#explicit` mode. `readings_data.kayo` is generated. |
| `spec/theory.kayo`, `spec/matching.kayo`, `spec/values.kayo`, `spec/eval.kayo`, `spec/conditional.kayo` | P2: rule and equation index, matching, value identity, rewriting, and conditional ends. |
| `spec/hooks.kayo`, `spec/hook_views.kayo`, `spec/builtins_*.kayo`, `spec/mint_width.kayo` | Hooks of the namespaces `BOOL`, `INT`, `KEQUAL`, `STRING`, `BUFFER` (string buffers), `BYTES`, `LIST`, `SET`, `MAP`, `RANGEMAP`, `JSON`, `MINT`, `FLOAT`, `SUBSTITUTION`, `IO` and `FFI`. |
| `spec/rulings.kayo`, `spec/refute.kayo`, `spec/refute_hooks.kayo`, `spec/refute_ground.kayo` | P3: `nomodel` ends, `unwritable` ends, and the ticket `priority-off-form`. |
| `spec/main.kayo` | Entrypoints `eval_kore_source`, `check_kore_source`, `parse_kore_ok`, `parse_kore_result` and `canon_end_source`, 37 of the 64 laws, and 30 self-tests. |
| `hillclimb.toml` | Gate manifest: 506 programs, 84 obligations (68 `[[obligation]]` and 16 `[[fmt_pattern]]`), and 27 properties. |
| `MUTATIONS.toml` | 144 misreadings of KORE. The gate programs must kill each of them. |
| `corpus/index.json` | Index of the 5,769 cases. Generated. |
| `corpus/smoke.toml`, `corpus/smoke/` | Programs of the gate. See [Gate corpus](#gate-corpus). |
| `tools/` | `gen_registry.py`, `bootstrap_corpus.py` and `native_batch.py`. |

`static-check` runs `check_kore_source`.
It has no oracle: its result states that two legs agree, not that the answer is correct.
`fmt` checks the Kore formatter.

## Gate corpus

`corpus/smoke.toml` states where each file of `corpus/smoke/` comes from.

- A `[[smoke]]` entry names a case of `corpus/index.json`. `bootstrap_corpus.py smoke` renders its file. `form = "definition"` copies the definition without a request.
- `authored` lists the files that are written by hand. The tool must keep them.
- The tool deletes each `.kore` file that is in neither list.

The gate has 360 rendered and 146 authored programs.
A rendered case is added to the gate only when the specification already gives the expected end of the corpus.
The gate therefore detects regressions and kills mutants, and does not measure agreement with the corpus.
Only the full audit measures it.
A program whose name starts with `unsupported-` pins a ticket, which is a limit of the specification and not a claim about KORE.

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
Run this command after each change of a self-test.
The gate compares the outcomes of the legs, so it accepts a self-test that fails in the same way on every leg.
`dsl run` exits with status 1 when a self-test fails.

### Gate
```sh
./target/release/kayo hillclimb semantics/kore-in-kayo --legs core-eval,native --jobs 8 --gate --next
```
`--legs core-eval,native` selects the legs of the programs.
The self-tests run on each leg that is built.
The number of automatic mutants is set by `--per-spec-mutants` (default 8) and has no key in the manifest.

### Full corpus audit
```sh
python3 semantics/kore-in-kayo/tools/native_batch.py audit --mode full --report new.json --baseline old.json
```

| Option | Meaning |
|---|---|
| `--mode full` | Compare the whole end. The default mode `p1` compares the P1 refusal only, and also parses each definition file. |
| `--threads N` | Worker threads. The default is 16, or the number of CPUs when it is smaller. |
| `--report FILE` | Write the summary, each problem, and the verdict and time of each row. |
| `--baseline FILE` | Compare with an earlier report of the same mode, and list each row whose verdict got worse. |
| `--match REGEX`, `--ids FILE`, `--groups G...` | Select cases. |

| Exit status | Meaning |
|---|---|
| 0 | No row has a problem. With `--baseline`: no row got worse. |
| 1 | A row has a problem. With `--baseline`: a row got worse. |
| 2 | The audit did not run. |

Without `--baseline` the audit exits with status 1 as long as the specification is incomplete.

### Generated files
```sh
python3 semantics/kore-in-kayo/tools/gen_registry.py
python3 semantics/kore-in-kayo/tools/bootstrap_corpus.py index
python3 semantics/kore-in-kayo/tools/bootstrap_corpus.py smoke
```
`gen_registry.py --check` and `bootstrap_corpus.py index --check` write nothing and exit with status 1 when the generated file is stale.

## Verified results

The results were measured on 2026-12-22 with `kayo` built at `09d0f833`.
`semantics/kore-in-kayo/` was not committed at that time, so the commit does not identify the measured specification.

### Gate

`soundness=OK | gate=PASS`, 262 s wall time and 5.4 GiB peak RSS.

| Check | Holds / total | Share |
|---|---|---|
| Subject Checks (projection: result (end), static-check (check), fmt (fmt)) | 506 / 506 | 100% |
| Canonical Kayo Legs (5) | 2 / 5 | 40.0% |
| fmt:grammar:Kore | 505 / 505 | 100% |
| static-check:core-eval | 506 / 506 | 100% |
| static-check:native | 506 / 506 | 100% |
| static-check:oracle:expected | 0 / 0 | not run |
| Specification self-tests by leg | 120 / 150 | 80.0% |
| Rule & Step Obligations (dynamic hits) | 1,808 / 1,867 | 96.8% |
| Grammar Productions (dynamic hits) | 47 / 47 | 100% |
| Declared Obligations (hillclimb.toml) | 84 / 84 | 100% |
| Spec Misunderstandings (MUTATIONS.toml) | 144 / 144 | 100% |
| Mutant Kills (surface/core=4, grammar=4) | 8 / 8 | 100% |
| Declared Properties (hillclimb.toml) | 27 / 27 | 100% |
| Explicit Laws [Z3] | 64 / 64 | 100% |
| Fuel Monotonicity [Lean 4] | 0 / 265 | 0.0% |
| Arithmetic Bounds [Z3, advisory] | 8 / 8 | 100% |
| Grammar Unambiguity [LL(1) / LR(1)] | 1 / 1 | 100% |
| Human Sign-Off (REVIEW.toml) | 0 / 536 | 0.0% |
| Spec Property Assertions | 2 / 2 | 100% |
| Semantic Coverage (depth=1) | 8,475 / 11,115 | 76.2% |
| Grammar Tooling [TextMate / Tree-sitter] | 1 / 1 | 100% |
| Grammar Cross-Leg Parity (Kore) | 256 / 256 | 100% |
| Digest & Blast-Radius Invariants | 11 / 11 | 100% |
| Formatter & Lint Completeness (grammar:Kore) | 266 / 267 | 99.6% |
| Formatter 2D (grammar:Kore) | 19 / 19 | 100% |
| Universal Metamorphic Formatter Operators (grammar:Kore) | 9 / 9 | 100% |

The JSON report also counts four depth-2 grammar families, which the text output does not print.

| Depth-2 grammar family | Holds / total | Share |
|---|---|---|
| `syntax_paths` | 562 / 562 | 100% |
| `grammar_slots` | 270 / 270 | 100% |
| `grammar_negatives` | 17 / 17 | 100% |
| `lexer_boundaries` | 2 / 2 | 100% |

- **Self-tests.** The 30 self-tests on five legs are 150 checks. The legs `core-eval`, `native`, `symbolic` and `lean` ran and give 120 of 120. The leg `kore-lean` was not built, so its 30 checks did not run.
- **Programs.** The 506 programs ran on two legs, `core-eval` and `native`. No program is checked against Lean.
- **Formatter.** One Kore formatter mutant survives: `generic-fmt-mut::drop-maximal-munch-guard`. No program detects the removal of the guard that separates two tokens which would merge.
- **Automatic mutants.** 8 mutants are a small sample. They do not show that the semantics is covered.

### Full corpus audit

A row is one case.
Its verdict is one of the following.

| Verdict | Meaning |
|---|---|
| `agree` | The specification gives the expected end. |
| `gap` | The specification answers a ticket (`unsupported:...`) where the corpus expects another kind of end. It makes no claim about the case. |
| `wrong-ticket` | The corpus expects a ticket and the specification answers a different ticket. |
| `wrong` | The specification gives an end that the corpus does not expect. |

*Before* is the report `m6c-final-audit.json`, made before the review.
*After* is the report of this state.

| Expected end | Cases | `agree` | `gap` | `wrong-ticket` | `wrong` |
|---|---|---|---|---|---|
| `finals` | 3,915 | 2,188 → **2,352** | 1,263 → **1,395** | 0 | 464 → **168** |
| `open` | 899 | 107 → **175** | 544 → **598** | 0 | 248 → **126** |
| `nomodel` | 656 | 335 → **354** | 148 → **170** | 0 | 173 → **132** |
| `refused` | 129 | 129 | 0 | 0 | 0 |
| `unwritable` | 29 | 29 | 0 | 0 | 0 |
| `undetermined` | 90 | 48 | 22 → **30** | 0 | 20 → **12** |
| `unsupported` | 51 | 38 → **42** | 0 | 12 → **8** | 1 |
| **All** | 5,769 | 2,874 → **3,129** | 1,977 → **2,193** | 12 → **8** | 906 → **439** |

| Suite | Cases | `agree` | `gap` | `wrong-ticket` | `wrong` |
|---|---|---|---|---|---|
| `FLOW` | 2,849 | 1,687 → **1,774** | 808 → **909** | 6 → **4** | 348 → **162** |
| `FLOW-EXPLICIT` | 2,849 | 1,116 → **1,284** | 1,169 → **1,284** | 6 → **4** | 558 → **277** |
| `LEGACY` | 71 | 71 | 0 | 0 | 0 |

- `wrong` falls by 467. `agree` rises by 255 and the number of tickets rises by 212: part of the reduction of `wrong` is a refusal to answer and not a correct answer.
- The weakest kind is `open`: 19% of its rows agree. No `undetermined` end agrees in explicit mode.
- 58 cases are `waived`: `semantics/kore/FLOW.toml` waives their expectation for `kore.k`. The audit judges them like every other case and counts them again under `waived`. Their verdicts are 7 `agree`, 43 `gap` and 8 `wrong`.
- Expected and computed finals are compared after `canon_end_source`, which is part of the specification. A fault that maps two different patterns to one text is not detected by the audit.

The audit evaluates all cases in 42 s with 12 threads.

### Time against `kore.k`

| Case | `kore.k` | `kore-in-kayo` (native) |
|---|---|---|
| `c36-cell-key-twice` | 1,613 s, run alone | 7.9 s |
| `c20-map-key-fixed` | 8,391 s, at a host load of about 150 | 5.8 s |
| `c35-cell-map` | not finished in 3 h, at a host load of 150 to 190 | 7.0 s |

The times of `kore.k` are from the comments of `semantics/kore/LEGACY-FLOW.toml`.
They were measured on a differently loaded host, so the ratios are orders of magnitude only.
