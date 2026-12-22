# KORE-in-Kayo (`semantics/kore-in-kayo/`)

`kore-in-kayo` specifies the KORE language in the Kayo DSL.
It is verified by `kayo hillclimb` and is placed beside [`semantics/kayo-lang/`](../kayo-lang/).
It holds one bidirectional `LR(1)` grammar, the static validity checks (P1), the evaluator (P2), and the refuter of theories without a model (P3).
Its corpus is derived from the 5,769 cases of [`semantics/kore/`](../kore/): 2,849 `FLOW` cases, the same 2,849 cases in explicit mode (`FLOW-EXPLICIT`), and 71 `LEGACY` definitions kompiled by K 7.1.337.

The specification is incomplete.
It gives the expected end on 4,409 of the 5,769 cases (76.4%).
It answers a ticket on 1,234 cases and a wrong end on 126 cases.
See [Full corpus audit](#full-corpus-audit).

## Architecture

All parsing, validation, normalization, hook evaluation, rewriting and refutation of KORE must be written in Kayo under `spec/`.
The Python tools under `tools/` must not parse, print, compare or evaluate KORE (`C-04`).
They read TOML metadata and treat each `.kore` file as opaque bytes.

| Path | Role |
|---|---|
| `spec/kayo.toml` | Package manifest: 116 types and 2,526 functions. |
| `spec/ast.kayo`, `spec/syntax.kayo` | Syntax tree, and `grammar Kore : KoreLex <-> KoreDoc`. A document is a KORE definition, or a request `#run MOD #default\|#explicit (...) { start }` followed by a definition. |
| `spec/pretty.kayo`, `spec/helpers.kayo` | Canonical printer, and string and list helpers. |
| `spec/faults.kayo`, `spec/normalize.kayo`, `spec/signature.kayo`, `spec/domain.kayo`, `spec/priority.kayo`, `spec/validate.kayo` | P1: literal faults (`t492` outranks `t807`), associativity chains (`t691`), module scopes, domains, priorities, and the refusals in normative order. |
| `spec/readings.kayo`, `spec/readings_data.kayo` | The open-point parameters and their readings in `#default` and `#explicit` mode. `readings_data.kayo` is generated. |
| `spec/theory.kayo`, `spec/matching.kayo`, `spec/values.kayo`, `spec/eval.kayo`, `spec/conditional.kayo` | P2: rule and equation index, matching, value identity, rewriting, and conditional ends. |
| `spec/hooks.kayo`, `spec/hook_views.kayo`, `spec/builtins_*.kayo`, `spec/mint_width.kayo` | Hooks of the namespaces `BOOL`, `INT`, `KEQUAL`, `STRING`, `BUFFER` (string buffers), `BYTES`, `LIST`, `SET`, `MAP`, `RANGEMAP`, `JSON`, `MINT`, `FLOAT`, `SUBSTITUTION`, `IO` and `FFI`. |
| `spec/rulings.kayo`, `spec/refute.kayo`, `spec/refute_hooks.kayo`, `spec/refute_ground.kayo` | P3: `nomodel` ends, `unwritable` ends, and the ticket `priority-off-form`. |
| `spec/main.kayo` | Entrypoints `eval_kore_source`, `check_kore_source`, `parse_kore_ok`, `parse_kore_result` and `canon_end_source`, 37 of the 65 laws, and 30 self-tests. |
| `hillclimb.toml` | Gate manifest: 507 programs, 84 obligations (68 `[[obligation]]` and 16 `[[fmt_pattern]]`), and 27 properties. |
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

The gate has 360 rendered and 147 authored programs.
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

The results were measured on 2026-12-23 on top of commit `f402251d`.
The measured state of `semantics/kore-in-kayo/` was not committed at that time, so the commit does not identify the measured specification.

### Gate

`soundness=OK | gate=PASS`, 231 s wall time and 2.2 GiB peak RSS, with `--legs core-eval,native --no-mutations`.

| Check | Holds / total | Share |
|---|---|---|
| Subject Checks (projection: result (end), static-check (check), fmt (fmt)) | 507 / 507 | 100% |
| Canonical Kayo Legs (5) | 2 / 5 | 40.0% |
| fmt:grammar:Kore | 506 / 506 | 100% |
| static-check:core-eval | 507 / 507 | 100% |
| static-check:native | 507 / 507 | 100% |
| static-check:oracle:expected | 0 / 0 | not run |
| Specification self-tests by leg | 150 / 150 | 100% |
| Rule & Step Obligations (dynamic hits) | 2,212 / 2,526 | 87.5% |
| Grammar Productions (dynamic hits) | 47 / 47 | 100% |
| Declared Obligations (hillclimb.toml) | 84 / 84 | 100% |
| Declared Properties (hillclimb.toml) | 27 / 27 | 100% |
| Explicit Laws [Z3] | 65 / 65 | 100% |
| Fuel Monotonicity [Lean 4] | 0 / 419 | 0.0% |
| Arithmetic Bounds [Z3, advisory] | 11 / 11 | 100% |
| Grammar Unambiguity [LL(1) / LR(1)] | 1 / 1 | 100% |
| Human Sign-Off (REVIEW.toml) | 0 / 537 | 0.0% |
| Spec Property Assertions | 2 / 2 | 100% |
| Semantic Coverage (depth=1) | 10,278 / 15,320 | 67.0% |
| Grammar Tooling [TextMate / Tree-sitter] | 1 / 1 | 100% |
| Grammar Cross-Leg Parity (Kore) | 256 / 256 | 100% |
| Digest & Blast-Radius Invariants | 11 / 11 | 100% |
| Formatter & Lint Completeness (grammar:Kore) | 285 / 285 | 100% |
| Formatter 2D (grammar:Kore) | 31 / 31 | 100% |
| Universal Metamorphic Formatter Operators (grammar:Kore) | 9 / 9 | 100% |

- **Self-tests.** The 30 self-tests on the five legs `core-eval`, `native`, `symbolic`, `lean` and `kore-lean` are 150 checks.
- **Work bound.** `kore-lean` evaluates a self-test under a fixed work allowance and answers `unsupported:search-bound` past it. A self-test must not evaluate a request in explicit mode, which probes each open point. Such a request belongs in the gate corpus.
- **Call fuel.** The gate stops a program after 100,000 calls with `incomplete:call-fuel-exhausted`, and both legs then agree on that outcome. 12 programs reach this limit, so their expected end is not checked by the gate. The full audit checks the corpus cases without this limit.
- **Programs.** The 507 programs ran on two legs, `core-eval` and `native`. No program is checked against Lean.
- **Misreadings.** `kayo check --mutations`, run apart from the gate, kills 136 of the 144 mutations of `MUTATIONS.toml`. The survivors, which also survive at `f402251d`, are `functional-mark-not-total`, `hook-constant-keyword-required`, `injection-heads-never-separate`, `rangemap-find-range-end-ignores-values`, `rangemap-update-keeps-old-binding`, `set-pattern-first-element-only`, `two-marks-cite-the-owise-point` and `unknown-priority-same-result-open`.

### Full corpus audit

A row is one case.
Its verdict is one of the following.

| Verdict | Meaning |
|---|---|
| `agree` | The specification gives the expected end. |
| `gap` | The specification answers a ticket (`unsupported:...`) where the corpus expects another kind of end. It makes no claim about the case. |
| `wrong-ticket` | The corpus expects a ticket and the specification answers a different ticket. |
| `wrong` | The specification gives an end that the corpus does not expect. |

*Before* is the report `v2-p2c-audit.json`.
*After* is the report `v2-p3-audit.json` of this state.

| Expected end | Cases | `agree` | `gap` | `wrong-ticket` | `wrong` |
|---|---|---|---|---|---|
| `finals` | 3,915 | 3,103 → **3,104** | 769 | 0 | 43 → **42** |
| `open` | 899 | 450 | 373 | 0 | 76 |
| `nomodel` | 656 | 583 | 66 | 0 | 7 |
| `refused` | 129 | 129 | 0 | 0 | 0 |
| `unwritable` | 29 | 29 | 0 | 0 | 0 |
| `undetermined` | 90 | 63 | 26 | 0 | 1 |
| `unsupported` | 51 | 51 | 0 | 0 | 0 |
| **All** | 5,769 | 4,408 → **4,409** | 1,234 | 0 | 127 → **126** |

| Suite | Cases | `agree` | `gap` | `wrong-ticket` | `wrong` |
|---|---|---|---|---|---|
| `FLOW` | 2,849 | 2,390 → **2,391** | 438 | 0 | 21 → **20** |
| `FLOW-EXPLICIT` | 2,849 | 1,947 | 796 | 0 | 106 |
| `LEGACY` | 71 | 71 | 0 | 0 | 0 |

- One case improved and no case got worse.
- 58 cases are `waived`: `semantics/kore/FLOW.toml` waives their expectation for `kore.k`. The audit judges them like every other case and counts them again under `waived`. Their verdicts are 15 `agree`, 39 `gap` and 4 `wrong`.
- Expected and computed finals are compared after `canon_end_source`, which is part of the specification. A fault that maps two different patterns to one text is not detected by the audit.

The audit evaluates all cases in 18 s with 12 threads.

### Time against `kore.k`

| Case | `kore.k` | `kore-in-kayo` (native) |
|---|---|---|
| `c36-cell-key-twice` | 1,613 s, run alone | 7.9 s |
| `c20-map-key-fixed` | 8,391 s, at a host load of about 150 | 5.8 s |
| `c35-cell-map` | not finished in 3 h, at a host load of 150 to 190 | 7.0 s |

The times of `kore.k` are from the comments of `semantics/kore/LEGACY-FLOW.toml`.
They were measured on a differently loaded host, so the ratios are orders of magnitude only.
