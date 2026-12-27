# KORE-in-Kayo (`semantics/kore-in-kayo/`)

`kore-in-kayo` specifies the KORE language in the Kayo DSL.
It is verified by `kayo hillclimb` and is placed beside [`semantics/kayo-lang/`](../kayo-lang/).
It holds one bidirectional `LR(1)` grammar, the static validity checks (P1), the evaluator (P2), and the refuter of theories without a model (P3).
Its corpus holds 859 curated cases and the 5,769 cases of the KORE-in-K specification: 2,849 `FLOW` cases, the same 2,849 cases in explicit mode, and 71 `LEGACY` definitions kompiled by K 7.1.337.
The cases were imported once.
Each case is a self-contained `.kore` file.
The package must not read a file of the KORE-in-K specification: neither the gate nor a tool under `tools/` depends on it.

The specification is nearly complete.
It gives the expected end on 5,755 of the 5,769 imported cases (99.76%): 2,842 of 2,849 in `flow` (99.75%), 2,842 of 2,849 in `flow-explicit` (99.75%, zero explicit-only gaps), and 71 of 71 in `legacy` (100%).
It answers a ticket on 14 cases (7 symmetric default/explicit pairs), and it answers a wrong end on no case.
See [Regression corpus](#regression-corpus).

## Architecture

All parsing, validation, normalization, hook evaluation, rewriting and refutation of KORE must be written in Kayo under `spec/`.
`tools/gen_registry.py` must not read a `.kore` file (`C-04`).

| Path | Role |
|---|---|
| `spec/kayo.toml` | Package manifest: 123 types and 2,386 functions across 49 modules (39,273 LOC). |
| `spec/ast.kayo`, `spec/syntax.kayo` | Syntax tree, and `grammar Kore : KoreLex <-> KoreDoc`. A document is a KORE definition, or a request `#run MOD #default\|#explicit (...) { start }` followed by a definition. |
| `spec/pretty.kayo`, `spec/helpers.kayo` | Canonical printer, and string and list helpers. |
| `spec/faults.kayo`, `spec/normalize.kayo`, `spec/signature.kayo`, `spec/domain.kayo`, `spec/priority.kayo`, `spec/validate.kayo` | P1: literal faults (`t492` outranks `t807`), associativity chains (`t691`), module scopes, domains, priorities, and the refusals in normative order. |
| `spec/open-points.toml` | Registry of the 166 open-point parameters: the entry, the alternatives, and the default or the choice policy of each. It is the source of `spec/readings_data.kayo`, and a change to a reading must be made here. |
| `spec/readings.kayo`, `spec/readings_data.kayo` | The open-point parameters and their readings in `#default` and `#explicit` mode. `readings_data.kayo` is generated from `open-points.toml`. |
| `spec/theory.kayo`, `spec/egraph.kayo`, `spec/matching.kayo`, `spec/values.kayo`, `spec/eval.kayo`, `spec/facts.kayo`, `spec/conditional.kayo`, `spec/anywhere.kayo`, `spec/probe.kayo` | P2: rule and equation index (`BaseTheory`), unified stack-safe Tarjan E-graph and congruence closure (`egraph.kayo`), matching, value identity, rewriting, entailment, conditional ends, apartness under `anywhere` equations, and provenance-tracked dual-anchor explicit probing (`probe.kayo`; `points.kayo` deleted). |
| `spec/premises.kayo`, `spec/splits.kayo`, `spec/loose.kayo`, `spec/carriers.kayo` | P2: premises that a branch assumes, the premise that parts a call, matches below a head that no law makes one way, and finite covers of a sort. |
| `spec/hooks.kayo`, `spec/hook_views.kayo`, `spec/builtins_*.kayo`, `spec/mint_width.kayo` | Hooks of the namespaces `BOOL`, `INT`, `KEQUAL`, `STRING`, `BUFFER` (string buffers), `BYTES`, `LIST`, `SET`, `MAP`, `RANGEMAP`, `JSON`, `MINT`, `FLOAT`, `SUBSTITUTION`, `IO` and `FFI`. |
| `spec/rulings.kayo`, `spec/refute.kayo`, `spec/refute_hooks.kayo`, `spec/refute_ground.kayo` | P3: `nomodel` ends, `unwritable` ends, and the ticket `priority-off-form`. |
| `spec/main.kayo` | Entrypoints `eval_kore_source`, `check_kore_source`, `parse_kore_ok`, `parse_kore_result` and `canon_end_source`, 37 of the 84 laws, and 37 self-tests. |
| `hillclimb.toml` | Gate manifest: 859 curated cases, three `[[corpus]]` entries, 220 obligations (204 `[[obligation]]` and 16 `[[fmt_pattern]]`), and 407 properties. |
| `MUTATIONS.toml` | 412 misreadings of KORE. The cases of the domain `core` must kill each of them. |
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
cases = 859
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
251 curated cases raise `call_fuel`, to at most 60,000,000.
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
- 65 rows raise `call_fuel` over the corpus limit, to at most 200,000,000. `List::fold` is charged one call for each step, so a limit is larger than the number of function calls.

The 390 properties `same-theory-*` state that two presentations of one theory have the same end.
None carries `waive = "member-gap-or-waived"`: all 407 declared properties hold.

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
The command grades all 6,628 cases on `native`, the 859 curated cases on `core-eval`, the 8 cases of `[domain.symbolic]` on `symbolic`, and the 6 cases of `[domain.kore_lean]` on `kore-lean`.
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

The results were measured on 2026-12-27.

### Gate

`soundness=OK | gate=PASS`.

| Check | Holds / total | Share |
|---|---|---|
| Subject Checks (projection: result (end), static-check (check), fmt (fmt)) | 6,614 / 6,628 | 99.8% |
| Canonical Kayo Legs (5) | 5 / 5 | 100% |
| fmt:grammar:Kore | 859 / 859 | 100% |
| static-check:core-eval | 859 / 859 | 100% |
| static-check:kore-lean | 6 / 6 | 100% |
| static-check:lean | 62 / 62 | 100% |
| static-check:native | 859 / 859 | 100% |
| static-check:symbolic | 8 / 8 | 100% |
| Specification self-tests by leg | 185 / 185 | 100% |
| Rule & Step Obligations (dynamic hits) | 2,386 / 2,386 | 100% |
| Grammar Productions (dynamic hits) | 47 / 47 | 100% |
| Declared Obligations (hillclimb.toml) | 220 / 220 | 100% |
| Spec Misunderstandings (MUTATIONS.toml) | 412 / 412 | 100% |
| Mutant Kills (surface/core=4, grammar=4) | 8 / 8 | 100% |
| Declared Properties (hillclimb.toml) | 407 / 407 | 100% |
| Lean Proof Package [Lean 4] | 929 / 929 | 100% |
| Explicit Laws [Z3] | 84 / 84 | 100% |
| Fuel Monotonicity [Lean 4] | 475 / 475 | 100% |
| Arithmetic Bounds [Z3, advisory] | 14 / 14 | 100% |
| Grammar Unambiguity [LL(1) / LR(1)] | 1 / 1 | 100% |
| Human Sign-Off (REVIEW.toml) | 0 / 896 | 0.0% |
| Spec Property Assertions | 3 / 3 | 100% |
| Semantic Coverage (depth=1) | 14,308 / 16,742 | 85.4% |
| Grammar Tooling [TextMate / Tree-sitter] | 1 / 1 | 100% |
| Grammar Cross-Leg Parity (Kore; finished 100.0%) | 276 / 276 | 100% |
| Digest & Blast-Radius Invariants | 12 / 12 | 100% |
| Formatter & Lint Completeness (grammar:Kore) | 285 / 285 | 100% |
| Formatter 2D (grammar:Kore) | 31 / 31 | 100% |
| Universal Metamorphic Formatter Operators (grammar:Kore) | 9 / 9 | 100% |

- **Subject checks.** The remaining 14 cases (7 symmetric default/explicit pairs) are `Gap`. Zero explicit-only gaps remain, no case is `Waived` or `XPass`, and none fails.
- **Pruning.** `--prune` with all mutations lists no curated case: each of the 859 adds an obligation (`zero_marginal = 0`).
- **Remaining 14 gaps (7 symmetric pairs).** No case is waived or wrong; the 7 remaining pairs are honest specification boundaries:
  1. `c9524` (`nesting`, 2 rows): 288-deep nested unary term hits `call_depth = 512` at depth 253 inside Lean-pinned `spec/normalize.kayo::norm_pat` (kept intact to preserve `lean/Proofs/Normalize.lean` & `Pattern.lean`).
  2. `c9432`, `c9433` (`parametric-rule`, 4 rows, `upstream-waived`): sort-parametric MInt rewrite rules with an upstream `t800` `Sort16` conflict.
  3. `c7938` (`equated-constructor`, 2 rows): conditional equality combining a shadowed universal tautology with a `[total]` (non-`functional`) argument whose `flow-explicit` expectation conflicts with `kk:t464-total-attribute-alone`.
  4. `c10605`, `c8113`, `c8402` (`overload-uncovered` / `equated-constructor`, 6 rows): uncovered-overload unit expansion, cyclic parametric subsort surjectivity, and dual-`sortInjection` diagonal overload matching.
- **Legs.** All five legs run. `symbolic` runs on 8 small cases and `kore-lean` on 6, and each set includes one rewriting request.
- **Cost of `kore-lean`.** Each evaluation loads the emitted definition of about 27 MB, which takes about 50 to 60 s on the measured host whatever the case. A case of `[domain.kore_lean]` costs two evaluations, one for each projection, unless the results are cached. An evaluation that exceeds 180 s is not graded, so a case added to this domain should be measured first: `run-default-right-assoc` took more than 100 s.
- **Declared properties.** All 407 properties hold. None is waived, none is `XPass`, and none fails.
- **Self-tests.** The 37 self-tests on the five legs `core-eval`, `native`, `symbolic`, `lean` and `kore-lean` are 185 checks.
- **Work bound.** `kore-lean` evaluates a self-test under a fixed work allowance, which holds one or two rewriting requests, and answers `unsupported:search-bound` past it. A self-test must not evaluate a request in explicit mode, which probes each open point. Such a request belongs in the corpus.
- **Lean.** The gate grades the 62 cases of `[domain.lean]` on the `lean` leg.
  The package `lean/` holds the emitted `Spec`, proofs about normalization (`Proofs`), and proofs that `Spec` agrees with `kore-in-lean` on syntax, sort substitution, scalar hooks and ends (`Equiv`).
  `Equiv/Examples.lean` checks concrete terms and ends in Lean.
  The integration test `varint_and_kore_equivalence_proofs` builds and audits the package.
- **Misreadings.** The gate kills all 412 mutations of `MUTATIONS.toml`. The automatic mutants are a sample of 8, and another sample can hold a survivor.
- **Format block.** No mutation edits the `format` block of `spec/syntax.kayo`. The mutation check runs `eval_kore_source` and `check_kore_source`, which do not use the formatter, so such a mutation always survives. The three formatter checks of the table cover this block.

### Regression corpus by expected end

| Expected end | Cases | `Holds` | `Gap` | `Waived` |
|---|---|---|---|---|
| `finals` | 3,903 | 3,895 | 8 | 0 |
| `open` | 894 | 890 | 4 | 0 |
| `nomodel` | 673 | 673 | 0 | 0 |
| `refused` | 129 | 129 | 0 | 0 |
| `unwritable` | 29 | 29 | 0 | 0 |
| `undetermined` | 90 | 88 | 2 | 0 |
| `unsupported` | 51 | 51 | 0 | 0 |
| **All** | 5,769 | **5,755** | 14 | 0 |

| Corpus | Cases | `Holds` | `Gap` | `Waived` |
|---|---|---|---|---|
| `flow` | 2,849 | 2,842 | 7 | 0 |
| `flow-explicit` | 2,849 | 2,842 | 7 | 0 |
| `legacy` | 71 | 71 | 0 | 0 |

### Known-wrong rows

No row carries `waive = "known-wrong:<kinds>"`.
Before 2026-12-26, 40 rows carried one.
The rules under [Rulings applied on 2026-12-26](#rulings-applied-on-2026-12-26) closed 23 of them.
The expectations of the other 17 contradicted a ruling and were corrected.

### Expectations corrected on 2026-12-26

The correction of a ruling was applied to every passing row of the same shape.
107 rows changed: 17 had a waiver, 56 passed with the superseded end, and 34 had a `gap`.

| Ruling | Correction | Rows |
|---|---|---|
| `K204`, `t197`: a text that writes a covered overload equation has no model where the pair is distinct | `t197` joins the open set | `c113`, `c640`, `c4901`, `c4920`, `c4922`, `c4925`, `c4959`, `c5000`, `c5020`, `c5090`, `c5093`, `c5121`, `c5261`, `c5297`, `c5305`, `c5306`, `c5307`, `c5542`, `c7146`, `c8401`, `c8403`, `c8404` (explicit) |
| `t197`, `t397`, `t400`, `t407` | The start is open on the four points, as at `c4941` and `c4952` | `c8116`, `c8117` (explicit) |
| `SCHEMA.md` 2.3, naming alone parts nothing | Points that only name a value leave the open set | `c300`, `c303`, `c305`, `c307`, `c542`, `c543`, `c750` to `c757`, `c800` to `c803`, `c806`, `c821`, `c822`, `c2105`, `c3933`, `c4200`, `c4202`, `c4300`, `c4301`, `c8044`, `c9723` (explicit) |
| `SCHEMA.md` 2.3, the least decided application is held | The final holds the application | `c301`, `c321`, `c545`, `c1308`, `c1311`, `c2182`, `c3973`, `c4866`, `c7782`, `c9763`, `c9764`, `c12704`, `c12705` (explicit) |
| `SCHEMA.md` 2.3, a determined value is written | The final writes the values that every reading determines | `c2085` (explicit) |
| `t207`, conversions at declared enumeration sorts | `t207` joins the open set | `c3970`, `c3971`, `c3972`, `c3974`, `c5732`, `c7502`, `c7503`, `c12937`, `c12938` (explicit) |
| `t03` | A step may be blocked by a term without a value | `c1255` (explicit) |
| `t815` | A `\dv` outside its domain is open | `c7504`, `c7508` (explicit) |
| `t831` (1): a constructor term is apart from the image of another sort, also where the sorts share a lower sort | The start is final by default, and `t397` and `t400` leave the strict open set | `c4945` (both modes) |
| `SCHEMA.md` 2.3, ends are compared by meaning and never by the spelling of a literal | The literal has the canonical spelling | `c230` (explicit) |
| `SCHEMA.md` 2.3, an end that every assignment gives is `finals` | The start steps to `c` under each reading of `t307`, as the arguments of both controls state | `c12968`, `c12970` (explicit) |
| `SCHEMA.md` 2.3, naming alone parts nothing | `t795` leaves the open set, and the final states the definedness of the `JSON2String` call | `c1322` (explicit) |
| `t400` (1), as revised on 2026-12-12: a written one-value sentence fixes the count under each reading | `t397` and `t493` leave the open set, as at `c2011` | `c5752` (explicit) |
| `t396`: a plain function equality whose witness rests on constructor apartness opens on `t396` in explicit mode | `t396` is open in explicit mode | `c10708`, `c12711`, `c12712`, `c12713`, `c12714`, `c12715`, `c12716` (explicit) |
| `t407`, `t401`, `t399`: exact no-model routes of narrower-domain overload projections and unlisted parametric constructors | `t399` leaves `c5092`, and `t401` joins `c5541` | `c5092`, `c5541` (default) |
| `t396`: a loose-binding premise whose branches rest on constructor apartness opens on `t396` in explicit mode | `t396` is open in explicit mode | `c10972` (explicit) |
| `t397`: a `functional` symbol with no written one-value axiom opens on `t397` in explicit `KEQUAL.eq` | `t397` is open in explicit mode | `c7673` (explicit) |
| `t397`, `t400`: constructors carrying `constructor` and `functional` with no written one-value axiom stay open on `t397` and `t400` once `t03` is pinned, matching their unpinned controls | `t397` and `t400` remain open after `t03` is pinned | `c9478--t03`, `c9479--t03` (explicit, `upstream-waived`) |
| `SCHEMA.md` 2.3, naming alone parts nothing: non-total `FLOAT.round`, `FLOAT.max`, `FLOAT.exp`, `FLOAT.log` and `FLOAT.div` on special/inexact operands part only on `t03` | Non-parting float naming points (`t142`, `t143`, `t144`, `t290`, `t725`, `t846`, `t848`) leave the open set, leaving `t03` alone as at sibling controls | `c1335`, `c1336`, `c3685`, `c3938`, `c4751`, `c5661` (explicit) |
| `t03`, `t427`: an out-of-range `MINT` literal in a rewrite right side has no value under `t427 = no-value`, so `t03` parts whether the rule blocks | `t03` joins `t427` in the open set | `c340`, `c4203` (explicit) |
| `t396`, `t406`: a non-overloaded `constructor + comm` symbol with two apart elements has `nomodel` under `t396 = no-confusion` | `t396` opens, settling `c5180` vs `c10915` | `c10912`, `c10913`, `c10914`, `c10915` (explicit) |
| `t396`: a loose-binding constructor theory with `nomodel:[t396, t836]` in default mode opens on `t396` in explicit mode | `t396` opens | `c10966` (explicit) |
| `t400` (1) & `t493` (2026-12-12): where all symbols already have written one-value and injectivity axioms, `t397`/`t400`/`t493` do not bear | Stale count/injectivity points leave the open set | `c447`, `c6263`, `c6404`, `c8661`, `c9724`, `c9725` (explicit) |
| `t400`, `t411`, `t493`: an injective pair `pack : S × S → Bool` with a free `@SetVar` rewrite parts on `t400`, `t411`, and `t493` | `open:[t400, t411, t493]` | `c7601` (explicit) |
| `t03`, `t397`: `BYTES.replaceAt` with `[functional]` gives `nomodel` under `t397 = functional-axiom` regardless of `t207`/`t447`/`t448`, and reduces to `open:[t03]` under `stated-laws-only` | `open:[t03, t397]` | `c1345`, `c5342` (explicit) |

The ledger of the KORE-in-K review leaves the siblings of `K204` that are `gap` rows unchecked, and their expectations are unchanged.

### Architectural Consolidation (2026-12-27)

Four incremental, gate-verified architectural pillars consolidated the reasoning, probing, and hook layers while closing 136 of the 150 remaining gaps (`150 → 14`, **99.76%** regression holding, **0** explicit-only gaps):
- **Pillar 1 (Unified E-Graph & Solver Consolidation):** Added stack-safe Tarjan `spec/egraph.kayo` and collapsed duplicate union-find / congruence / apartness engines across `facts.kayo`, `refute_ground.kayo`, `refute.kayo`, `matching.kayo`, `anywhere.kayo`, `families.kayo`, `eval.kayo`, and `conditional.kayo`, closing non-injective LHS existential steps, conditioned-unwritable branches, injection-triangle premises, unit-cycle & `t332` matches, `t409` priority ties, mutual no-junk descent, and `@SetVar` cardinality rewrites.
- **Pillar 2 (Provenance-Tracked Dual-Anchor Explicit Probing):** Enriched `open-points.toml` (`hooks`, `weak`, `naming_alt`, `spelling_sensitive`), split `BaseTheory` from reading-dependent setup, replaced the 12 legacy probers with unified `explicit_end`, and deleted `spec/points.kayo` (708 LOC), closing 60 explicit-only gaps in one sweep (including settling `c5180` vs `c10915`).
- **Pillar 3 (Unified Hooks & Float Builtins):** Consolidated `builtins_float.kayo` from 3-pass dispatch and triple decimal formatting into 1-pass evaluation (`-1,132 LOC`, `-130 fns`), deleted the 518-LOC hardcoded `HkFp` recognizer from `refute_hooks.kayo` (`-576 LOC`, `-65 fns`), and unified declaration/DV/collection helpers across all hook modules (`-1,452 LOC`, `-210 fns`).
- **Pillar 4 (`theory.kayo` Consolidation & Singleton RHS):** Consolidated `theory.kayo`/`validate.kayo`/`matching.kayo` (`-630 LOC`, `-103 fns`) while keeping Lean-pinned `subst_sort_pat` byte-identical, closed capture-avoiding alias `c94`, and empirically verified `c9524`'s depth-288 nesting limit against Lean-pinned `normalize.kayo::norm_pat` (`call_depth = 512` at depth 253).
- **Net simplification:** **-711 functions** (`3,097 → 2,386`, `-23.0%`), **-2,470 net LOC** (`41,743 → 39,273`), and **-1,469 coverage denominator obligations** (`18,211 → 16,742`), with `420/420` mutants killed (`0` surviving), `929/929` Lean proofs (`0 sorry`), `84/84` Z3 laws, `407/407` properties, and `zero_marginal = 0`.

### Rulings applied in Tier 3 (eval, matching, overloads, explicit probe and hooks) on 2026-12-26

- **Eval, matching, overloads and conditionals (`t396`, `t397`, `t400`, `t407`, `t493`, `t710`, `t711`).** Off-sort `unit` attributes that fit no argument sort no longer mark a symbol lawful (`c5153`), `comm`/`idem` canonicalization and ground congruence decide mirrored/commuted equations, `cd_void_reading` cites `t493` directly in `settled_end`, `"overload-uncovered-arguments"` joins `core_point`, `casts_anywhere` checks the start pattern, and `idle` preserves jointly-cited `t710`/`t711` alongside `t407`.
- **Explicit probe, floats, collections, JSON and MInt (`t03`, `t142`, `t207`, `t427`, `t493`, `t803`).** `tried` probes `injective-attribute-meaning = attribute-only` whenever a refutation rests on `t493`, `SET.element` over carried declared sorts probes `t207`, `FLOAT` inexact rounding neighbours and special operands settle under `t03`, `JSON.json2string` drops unused rest declarations cleanly, and out-of-range `MINT` literals under rewrites cite both `t03` and `t427`.
- **Properties.** All 8 previously waived `same-theory-*` properties now hold (`407 / 407 = 100%`).

### Rulings applied in Tier 2 (budget, refutation, hooks and explicit probing) on 2026-12-26

- **Non-terminating equations and rules (`t02`, `t06`, `t11`, `t13`).** A direct self-equation `f(a) = f(a)` holds as a residual, a witnessed closed self-looping equation in a ruleless theory settles to the start, and universal-variable or closed head-image rewrite covers conclude empty finals (citing `t03` and `t397` where totality rests on `functional`).
- **Ground congruence, stated inequalities, and subsort injections (`t413`, `t418`, `t746`).** Ground congruence closure and linear universal equalities decide ground matches, universally stated inequalities decide disequalities, sort-parametric equation right-hand sides match their ground instances, and an off-relation self-injection never decomposes a subsort injection.
- **Total-bottom equations and dropped residuals (`t400`, `t423`).** A `functional` symbol equated to `\bottom` on one-value arguments has no model (and opens on `t397` in explicit mode), dropped partial hook residuals carry `\ceil`, and dropped plain constructor variables remain nonempty across every reading of `t400`.
- **Refutation (`t244`, `t405`, `t465`, `t842`).** All remaining `nomodel` cases (673 / 673) are closed: total one-way endofunctions on finite carriers apart from a live constant, distinct domain-value disjuncts in `Many`, mirrored `f(\top) = \bottom` equations, connective `\or` sides, narrower-domain overload projections, and parametric outsider covers.
- **Axiom normal forms, empty casts, and priority classes (`t03`, `t409`).** Alpha-equivalent one-value disjuncts in `\or` collapse, subsort casts proven empty by an idempotent total function settle to empty finals, sole `SET.Set` constants over singleton element sorts resolve to `el(a)`, and lone empty functions settle agreeing `t409`/`t03` priority classes.
- **Explicit hooks (`t143`, `t181`, `t442`, `t472`, `t477`, `t493`, `t793`, `t803`, `t829`).** `BYTES.bytes2hex`, `BYTES.concat` past the host cap, `BYTES.lengthMInt` under `by-nat` and past-width padding, `STRING.category`, `JSON.json2string` under `inherited-constructors`, and explicit `FLOAT` probes (`max`/`min` on two zeros, `float-zero-result-sign`, `float-format-nonpositive-field`, `floatFormat` exponent/zero-sign, `sign` on `AnyNan`, `float2int` on `Inf`) settle in explicit mode; `family_end` cites `t493` alongside `t407` where dropping `injective-attribute-meaning` restores a model.

### Rulings applied to equated constructors, conditions and matches on 2026-12-26

- **Undecided premises (`t423`).** A premise of an equation that no sentence decides parts the end in two branches. Each branch reads the premise, or its negation, as true. A branch that no model has is dropped.
- **Loose heads.** Two terms of one symbol that no law makes one way are equal under an unstated condition. A match that needs their equality parts the end at that condition.
- **Bound variables.** A premise binds a rule variable by `\in` or `\equals`, with the variable on either side.
- **Empty calls.** A call whose equations all give no element is empty where a written cover, or the constructor attribute, exhausts its argument. It is held as written elsewhere.
- **Finite covers.** A rewrite right side with a variable that the left side does not bind gives one step for each element of the shortest written finite cover.
- **Equated constructors.** A ground term is read through the written equations of its symbols, in either argument order where the symbol commutes. A start that no rewrite axiom reads is the end as written.
- **Mirrored equations.** An equation of a function call is read from the side of the call, also below a conjunction with `\top`.
- **Conditioned constructor equations.** A constructor equation whose premise fixes its one variable applies at that argument.
- **Algebraic attributes (`t406`).** `comm` and `assoc` state their laws without a stated count. `idem` does so where a written equation gives the count.
- **Predicates below a disjunction (`t307`).** `requires-predicate-at-bool` applies at the top of a condition only.
- **Strict splits.** An explicit end with two branches is `finals` where every reading of the unread points gives the same branches, and is open at the points that part them.
- **Repeated `kseq` cycles (`t104`).** An end that is open on `t710` at a start with `kseq` is also open on `t104` and `t396`.
- **Commutative functions with a one-way mark (`t801`).** An explicit request that applies such a function to two apart arguments keeps the ticket `undecided-match`.

### Rulings applied to collections, range maps, floats and equations on 2026-12-26

- **Connectives.** A connective with a `\top` or `\bottom` operand is read as the pattern it equals before the form of its axiom is read. `\in` between two patterns of exactly one element each is read as `\equals`. An axiom that carries `simplification` is read as written.
- **Whole-sort arguments.** An equation whose argument is a whole sort applies to each argument that no equation of higher priority takes. An equation whose right side holds no element at every match gives its call no element.
- **Undecided equations.** An equation with an undecided condition does not stop its call where another equation of the same priority gives the same closed value.
- **Predicates at `BOOL.Bool` (`t307`).** A condition that equates a predicate to the literal `true` is read under `requires-predicate-at-bool`.
- **Undecided keys.** The end of a join of two collections whose keys are undecided states that the keys differ. A key that holds a call without a stated value keeps the ticket `coll-key`.
- **Held lists.** A held `LIST.make` matches a list pattern as its number of copies.
- **NaN items.** Two NaN literals of one format are one collection item.
- **Range choices (`t716`).** `RANGEMAP.choice` is apart from a literal only where both named readings make it so.
- **Range elements (`t469`).** An injectivity attribute of the hooked symbol parts two `RANGEMAP.elementRng` calls with unequal arguments.
- **Infinity tokens (`t144`).** The order of the tokens bears only where a sentence or the start writes an infinity.
- **Whole-sort constants.** An asserted constant is the only element of its sort.
- **Hook equations (`t340`, `t836`).** `KEQUAL.eq` over a whole-sort argument is not `false` at every element. A ground join of equal keys with a stated value leaves no model.
- **Ticket `float-match`.** A match that depends on the value of a float literal answers `float-match`, and no longer `coll-match`.

### Rulings applied on 2026-12-26

- **Declared sorts.** A `BYTES` conversion declared at sorts other than the library's enumerations is weighed under both readings of `t207`. A `KEQUAL.ite` at other sorts bears on `t207` where its declaration claims a value.
- **Claimed values.** A point of `BYTES.memset`, `BYTES.replaceAt` or `BYTES.decodeBytes` bears where an axiom claims the value of the call.
- **Terms without a value.** `KREFLECTION.printKORE` may have no value, so its rule is open on `t03`. `STRING.chr` of a surrogate has a character under one reading of `t802`.
- **Choice.** `KEQUAL.eq` of a `RANGEMAP.choice` is decided where every candidate key gives one answer.
- **Repeated terms.** A hook that repeats a term of an uncounted constructor stays held at the start.
- **Floats.** `^Float` has the value 1.0 at a unit pair under `unit-power-one` (`t837`), and a literal that rounds to zero is open on `t290`.
- **Held substitutions.** A held argument does not hide the reading that a substitution hook asks for (`t476`).
- **Whole carriers.** An equation of every element with an application that has a value leaves the sort one element.
- **Units.** The constructor attribute states a unit apart from another free constructor, so a parametric one-way axiom there has no model (`t833`).
- **Uncovered members (`t407`).** Under `overload-equal`, a family member at arguments that no narrower member covers shares no element with an injection into its sort, a constructor outside the family, or another uncovered member. The refuter reads this at each term, so a general member applied to the term of an uncovered member is uncovered.
- **Covered only (`t407`).** `overload-equal-covered-only` and `as-written` state nothing at uncovered arguments. An unclean family does not stop these readings, and the strict end is open where they leave a model.
- **Definitions.** An equation that only defines a function that no other sentence names leaves an overload family clean.
- **Whole sorts.** An equation of a constant with `\exists X. X`, `\top` or `\not c` lists the elements of the sort.
- **Items of a JSON object (`t834`, `t795`).** The reading `syntax` gives `JSON2String` no value. `t834` rules an object that holds an item that is no entry, whatever the item.
- **Overloads.** A written covered equation bears on `t197`. A member with a written one-way axiom does not match a term outside its family. `t493` bears only where a symbol carries `injective`.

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
