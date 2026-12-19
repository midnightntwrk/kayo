# Lean hardening audit

See [written fixed points](WRITTEN-FIXEDPOINT.md) for the follow-up on
the P1 evaluator, including the 17 direct and lifted observations.

Hardening passes C1–C3 were run on Lean 4.37.0 under `kore-in-lean/`. Ticket strings
are unchanged.

## Checks

Each wave ran `lake clean && lake build`, `python3 tools/check.py`,
`lake build tools`, `python3 tools/cli_test.py` and the two scorecards below.
The main builds had zero warnings and errors. Each wave passed the source
restrictions, Logic import audit, and transitive axiom audit with only
`propext`, `Classical.choice` and `Quot.sound` allowed. The declaration
counts below cover the library. C2 and C3 also checked separate executable
roots. The final audit checked another 118 declarations across four executable
roots and 354 declarations across 11 test modules. The regression driver
`lake env lean --run tools/Run.lean` passed. A two-row zero-budget stdin
smoke test loaded KORE-NATIVE once and reported budget exhaustion on both
rows without recording agreement.

```sh
python3 tools/scorecard.py --suite legacy --budget 200 --timeout 2.0
python3 tools/scorecard.py --suite flow --budget 200 --timeout 2.0
```

| Wave | Clean build | Import edges | Logic modules | Declarations / modules | Legacy | Flow | Replayed finals |
|---|---:|---:|---:|---:|---:|---:|---:|
| Baseline 4.34 | 85.864 s | 99 | | | | | |
| C1 | 77.067 s | 54 | 71 | 41,080 / 587 | 71/71 | 2,847/2,847 | 71 + 2,305 |
| C2 | 113.333 s | 54 | 72 | 41,263 / 591 | 71/71 | 2,847/2,847 | 71 + 2,305 |
| C3 | 87.834 s | 54 | 72 | 42,176 / 608 | 71/71 | 2,847/2,847 | 71 + 2,305 |

## Timings

The K sources matched `stage1-kore-in-k-freeze^{commit}` (`0375d0a0`).
The checkout's release `kayo` compiled them in 1.835 s using the command in
[README](README.md#written-self-host-comparison). The generated file had
5 modules, 21,304 sentences, 12,911,307 bytes and SHA-256
`3558cc4d85002e2840a146534d5b494832f6cbcec0f57bbfe0748ffc9357b0ec`.

```sh
D=/tmp/kore-t5-bench
printf "%s\n" "LblinitGeneratedTopCell{}(Lbl'Stop'Map{}())" > "$D/start.kore"
.lake/build/bin/kore-lean "$D/definition.kore" KORE-NATIVE "$D/start.kore" --budget=0 --fixed-defaults
```

The zero-budget check validates, elaborates and constructs the index, then
returns exit 3. It skips refutation and structural search. The earlier binary
timed out after 275.0118 s at 732,240 KiB RSS. Measurements varied with shared
machine load. Repeat measurements used the same binary without changes.

| Run | Zero budget | Peak RSS (KiB) | Both scorecards |
|---|---:|---:|---:|
| C1 | 10.6351 s | 509,332 | 8.071 s |
| C1 repeat | 3.4713 s | 515,488 | 6.409 s |
| C2 | 6.1116 s | 506,892 | 11.637 s |
| C2 repeat | 4.8865 s | 504,724 | 6.041 s |
| C3 | 3.5236 s | 515,316 | 6.460 s |

## Proof boundaries

- `lex_eq_lexSlice` and `read_eq_checked` justify the executable replacements.
  The pre-existing signature maps have `lookup_sort` and `lookup_symbol`
  specifications. Search bounds the optional quadratic blocked-rule test.
- `Parser.RuleAliases.transfer` handles accepted source text under t419 macro
  substitution. Pointwise `Expands.denote` and `ValueSteps.denote` require
  local instantiated call laws. Binary forwarding requires single values.
  A set source in any argument position excludes a pointwise model at a
  valid instance. For a set target alone this fails on a singleton carrier
  with empty steps and relations. See `set_target_counterexample` and
  `set_formal_no_model_of_pair`.
- `CLI.evaluate_sound` covers answers with replay confirmed. It distinguishes
  lexical and P1 refusals, reader halts, and classified answers under the
  applicable standard. It makes no soundness claim for failed replay.

## Written T5 on foundation-hardening

This follow-up rebuilds the written program from the repository root with

```sh
cargo build --release --bin kayo
target/release/kayo compile semantics/kore/kore.k --main-module KORE-NATIVE \
  --syntax-module KORE-NATIVE-SYNTAX --emit-standard-kore -o /tmp/kore-t5-fixed
cd kore-in-lean
lake build
D=/tmp/kore-t5-fixed
python3 tools/semantics_suite.py "$D/definition.kore" --budget 200 --case-ms 30000 --timeout 180
python3 tools/semantics_suite.py "$D/definition.kore" --budget 200 --case-ms 480000 --timeout 550 --jobs 17
```

Repeated release compilations produced identical `definition.kore` files with
5 modules, 21,304 sentences, 12,916,951 bytes and SHA-256
`1edc7fcefaef68cf8ab4f63b638658f726af9ce79b055df5bb34bec5d5f679d3`.
The K sources are unchanged.

### Diagnosis on c1-t409-alone

The initial 12-second `perf record -g -F 99` run used the first TSV row
alone, after the configuration-key fix. Self samples included 20.42% in
`Signature.declarations`, 6.66% scanning callable declarations, 5.28% in
`Signature.axioms` and 4.29% scanning for empty arguments. The comparison
search calls `Exec.scopedStep` and `Exec.explore` directly. It bypasses
the refutation search.

Tracing the first normalization showed 131 rules and 5,429 equation heads.
The 199-node input stabilized at 197 nodes in two passes (485 ms), still
headed by `LblinitGeneratedTopCell`. The initializer takes a single Map
variable. Even the innermost `MAP.concat` with two singleton children got
no singleton reply. The emitted Map sort had only its hook. The collection
reader needs an element reference to identify the entries. The unreduced
initializer also prevented early separation of unrelated rule heads.

The frontend now copies missing constructor roles from a matching hooked
concatenation to its collection sort, preserving explicit attributes.
This follows Reference K 7.1.337. With only that change, the original
normalizer reached a 228-node singleton headed by the generated top cell
with `Lblstart` in the computation cell (five passes, 821 ms). Lookups,
unboxing and projections reduced. The first rule bound 27 variables with
domain `top`. The original 32-pass limit did not stop initialization.

### Proof and replay boundaries

* `Signature.axioms_eq_indexed`, `declarations_eq_indexed`, `named_eq`,
  `profile_eq_fast`, `callable_eq_indexed`, `named_eq_indexed`,
  `empty_eq_indexed`, `uniqueInjection_eq_indexed` and `family_eq_indexed`
  justify reusing source-ordered facts. The signature index carries an
  equality to its construction from the same sentences.
* `Memo.get_eq`, `descendants_eq_indexed` and `prepare_eq_indexed` justify
  finite subsort and equality tables with the original lookup on a miss.
  `same_eq_shared`, `every_eq_checkTree`, `argumentsOK_eq_check`,
  `unrestricted_eq_fast` and `attempt_eq_fast` justify short circuits.
* Large theories with over 256 equation heads use bounded ground reduction.
  `Exec.Normalize.groundCall` checks proposed bindings, the reconstructed
  left side and the entire instantiated premise. `memberships` and
  `denyCase` require exclusion of every solution of the selected goals
  before rejecting a competing equation. `chooseBranch` uses a certified
  host reply even when skipping a branch. `groundRoot` and `groundEval`
  prove preservation. Exhaustion leaves a residual pattern. It supplies
  no proof that a rule is inapplicable.
* `Deep.valueWith`, `Deep.compare_typed`, `nestedSound`,
  `nestedEquality_sound` and `nestedPlugin_sound` justify the reader for
  nested collections and injected keys under the existing host laws.
  Singletons still require evidence. Compact list and singleton-key views
  retain priority over the generic collection meet.
* The runner uses the deployed plugin by `Backend.runtimePlugin_eq`.
  `Exec.verify`, `Exec.check`, `Structural.replay` and `Agreement.agrees`
  are unchanged. Only a verified graph can supply `outerRows` and
  `outerReplay` on successful decoding. The comparison requires direct
  replay too. The direct `undetermined` citation now retains part (7) as
  required by `semantics/kore/SCHEMA.md` §2.3. The scorecard checks the
  entire entry, including the part number, for all 59 such flow cases.

### Verification

Lean 4.37.0 completed `lake clean && lake build` in 91.483 s with zero
errors or warnings. `python3 tools/check.py` found no forbidden constructs,
maximum import depth 54, 72 modules in the isolated Logic closure and
42,461 library declarations in 609 modules plus 118 declarations in the
four executable roots. The transitive axiom audit allowed only `propext`,
`Classical.choice` and `Quot.sound`. `lake build tools`,
`lake env lean --run tools/Run.lean` and `python3 tools/cli_test.py` passed.
`cargo clippy -- -D warnings` passed. `cargo test -p kayo-k-frontend` passed
49 tests with one ignored.

The two scorecard commands above took 5.346 s combined including process
startup. Legacy passed 71/71 in 1.452 s and flow passed 2,847/2,847 in
3.894 s. All 71 and 2,305 finals replayed respectively. With the same
empty-map start and flags as the zero-budget check above, validation of
the new file took 2.997 s, peaked at 524,336 KiB and exited 3 as expected.

### Observations

The 30-second run gave **6/17 agreements in 71.008 s**, one replayed
disagreement and ten timeouts. Each isolated process has its own immutable
indexes and the deadline includes loading. Six workers are the default.
The extended run used a 64 MiB stack limit (`ulimit -s 65536`).
The original shared batch remains available with `--jobs 0`. Under load it
gave 1/17 in 34.824 s, with all 17 direct replays, `outerP1` and
`knownConfigKey` true. Its deadline starts after a shared load. Both modes
return failure on any missing answer, timeout, mismatch or failed replay.

All cases use the original written inputs and `readings{}()`. In particular,
`t397-default` exercises defaults. It does not request a t397 hypothesis
through `hypRead`. No case name or expected end drives evaluation.

The extended run gave **13/17 agreements** with 14 completed comparisons in
480.133 s. Every completed comparison passed both replays. Both runs
exited 1. The table gives comparator times in seconds, excluding program
load. The deadlines include load. Wall times vary with machine load.

| Family | 30 s | 480 s | Extended rows | Extended result |
|---|---:|---:|---:|---|
| priority | 8.388 | 16.572 | 43 | agree (finals) |
| rewrite | 22.875 | 36.703 | 43 | agree (finals) |
| int | 17.053 | 29.778 | 43 | agree (finals) |
| bool | timeout | 42.763 | 35 | agree (undetermined) |
| string | timeout | 86.900 | 43 | agree (finals) |
| bytes | timeout | 101.176 | 43 | agree (finals) |
| list | timeout | 86.375 | 43 | agree (finals) |
| set | 8.663 | 19.358 | 34 | agree (finals) |
| map | timeout | 55.337 | 43 | agree (finals) |
| rangemap | timeout | 231.731 | 34 | agree (finals) |
| mint | timeout | timeout | — | process timeout |
| float | timeout | 265.287 | 43 | agree (finals) |
| malformed | 1.470 | 2.411 | 7 | agree (refused) |
| nomodel | 3.098 | 6.360 | 26 | disagree |
| legacy | timeout | timeout | — | process timeout |
| legacy-hooks | timeout | timeout | — | process timeout |
| t397-default | 10.296 | 23.004 | 43 | agree (finals) |

A separate MInt run on the clean-build binary agreed in 450.737 s after
loading (453.156 s process wall), with 43 rows and successful direct and
outer replays. This brings the number of distinct inputs with a verified
agreement to **14 of 17** across runs. The extended suite still records
MInt as a timeout. Reproduce the individual check from `kore-in-lean/` with

```sh
PYTHONPATH=tools python3 -B -c 'import semantics_suite as t; print(next(r for r in t.rows(200) if r.startswith("mint\t")))' |
  .lake/build/bin/kore-lean-compare /tmp/kore-t5-fixed/definition.kore
```

Rows count expansions including the terminal expansion. `Exec.advance`
needs another tick to observe an empty queue. On the single-path priority
run, budget 43 gave `outer budget` and budget 44 agreed with replay at 43
rows (8.554 s after loading). Budget 200 sufficed for every decoded case.
The two legacy step counts remain unknown.

### Limits of this comparison

**The no-model case disagrees after both replays.** The t840 text asserts
`bottom` and `a ∧ ¬a`. Direct evaluation proves
`nomodel ["kk:t840-axiom-denotes-empty-set"]`. The lifted graph decodes to
`unsupported "unsupported:eq-off-form"` after 26 rows. The frozen program explicitly
omits the whole-theory model check in `semantics/kore/kore-step.k:440–465`.
The t840 entry keeps its P3 record beside the operational answer, and its
`kore-k.toml` allows this ticket. This still fails exact T5 agreement.

In the trace, both assertions occur as `unreadSen`. The second mentions
the start symbol `Lbla`. The `senPut` rule adds its symbols to the unread
set and `cxUnread` tests membership (`kore-eval.k:1235–1236,1554`).
`uncovered` passes this flag to `uncoveredBy`, whose true branch returns
`evStop(unsupported(ticketOffForm()))` (lines 5051–5053 and 5173). The
trace reaches `modelOf` at tick 19, `prepared(ready(.List),…)` at 20,
`startEval` at 22, `begun` at 23 and `ended(stopEnd(unsupported(…)))`
at 24. The answer cell is final at 25. Increasing fuel cannot change this
completed observation.

**Both legacy inputs remain open performance cases.** They start at 35,768
and 36,661 nodes. In separate step traces, `c01-fn-prio` and `c05-hooks`
reached `modulesChecked` at tick 5 after 198.562 and 209.438 s, then `read`
at tick 6 after 222.543 and 236.670 s. Neither trace reached tick 7
within 520 s. The lifted program was validating modules and building
the signature (`kore-validate.k:201–215,2347`).
During the module check, 1,004 of 2,706 sampled stacks included
`Collections.unique`. During `read`, 2,146 of 4,046 included `P1.nodeOK`
and 1,575 included the nested reader. These are inclusive sample counts.
The traces establish repeated key comparisons and type checks on large
terms. Both inputs remain in the denominator as unresolved timeouts.

`SelfHost.WrittenFixed` gives a conditional result from replay, decoding
and agreement. `WrittenFixed.ofConfigurations` derives the comparison from
the verified configuration image. The measurements here do not establish
a universal fixed point.
