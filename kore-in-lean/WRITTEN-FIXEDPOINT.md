# C3 written fixed points on the P1 evaluator

Measured 2026-12-18 with Lean 4.37.0, starting at `199e75d8`.
The earlier [hardening run](HARDENING.md#written-t5-on-foundation-hardening)
had 13 matches in one 480 s run and a fourteenth (MInt) in isolation.
The [P1 benchmark](CBV-BENCHMARK.md) measured different workloads. Its
KORE-NATIVE definition and this one have the same SHA-256.

## Measurement

From `kore-in-lean/`, using the release Kayo compiler and the frozen sources,
run the following. The short run was also made at the starting revision.

```sh
ulimit -s 65536
lake build && lake build tools
KAYO=${KAYO:-"$HOME/git/workspaces/matching-logic/kayo/target/release/kayo"}
D=.lake/c3-native
"$KAYO" compile ../semantics/kore/kore.k --main-module KORE-NATIVE \
  --syntax-module KORE-NATIVE-SYNTAX --emit-standard-kore -o "$D"
python3 tools/semantics_suite.py "$D/definition.kore" --jobs 17 --budget 200 --case-ms 60000 --timeout 90
python3 tools/semantics_suite.py "$D/definition.kore" --jobs 17 --budget 200 --case-ms 390000 --timeout 450
```

The generated definition has 5 modules, 21,311 sentences, 12,920,306 bytes
and SHA-256 `dbd280a0cf16a344322ac2e6dc4201ed1e41189df95b74eae30dc6176d0a67c9`.
Each case runs in its own process on a shared machine. Times are individual
observations. The comparator's clock starts after loading KORE-NATIVE and
includes direct evaluation, lifting, search, outer replay and decoding.
A timeout is the process deadline **including** load. It gives no expansion
count. Rows count expansions, including the terminal one.

`tools/semantics_suite.py` supplies inputs from the corpus without expected answers.
`Compare.lean` evaluates the direct request with fixed defaults and replay.
It reads the written input, applies `Written.lift`, checks P1 and the gate,
and calls `Exec.explore` with `Exec.scopedStep`. Before decoding, it rebuilds
the runtime plugin and checks the outer graph with `Exec.verify`. The suite
requires both replays and `Agreement.agrees`. This tests the observations
used by the conditional `SelfHost.WrittenFixed` theorem. It does not prove
a fixed point for arbitrary inputs.

## Observations

At the same 60 s deadline the number of verified matches rose from **7/17**
(60.123 s wall) to **11/17** (60.070 s wall). With 390 s per process,
**14/17** agreed in one run (390.116 s wall). The suite requires 17 agreements for success, so all three runs exited 1.
The final three columns refer to the 390 s run. All times are in seconds.

| Family | Base 60 s | New 60 s | New 390 s | Rows | Replay | Direct → decoded |
|---|---:|---:|---:|---:|---|---|
| priority | 17.573 | 8.689 | 14.116 | 43 | both | finals = finals |
| rewrite | 39.596 | 15.463 | 25.753 | 43 | both | finals = finals |
| int | 30.100 | 13.886 | 20.699 | 43 | both | finals = finals |
| bool | 44.608 | 22.834 | 34.138 | 35 | both | undetermined = undetermined |
| string | timeout | 32.879 | 63.396 | 43 | both | finals = finals |
| bytes | timeout | 39.890 | 78.047 | 43 | both | finals = finals |
| list | timeout | 32.966 | 64.606 | 43 | both | finals = finals |
| set | 17.694 | 5.691 | 11.649 | 34 | both | finals = finals |
| map | timeout | 21.539 | 41.567 | 43 | both | finals = finals |
| rangemap | timeout | timeout | 178.970 | 34 | both | finals = finals |
| mint | timeout | timeout | 303.581 | 43 | both | finals = finals |
| float | timeout | timeout | 212.628 | 43 | both | finals = finals |
| malformed | 3.399 | 2.143 | 4.546 | 7 | both | refused = refused |
| nomodel | 6.572 | 3.770 | 6.664 | 26 | both | nomodel ≠ unsupported |
| legacy | timeout | timeout | timeout | — | direct only¹ | finals → unknown |
| legacy-hooks | timeout | timeout | timeout | — | direct only¹ | finals → unknown |
| t397-default | 21.076 | 7.576 | 17.568 | 43 | both | finals = finals |

¹ A killed process supplies no replay evidence. For each of the two legacy
inputs I separately ran `.lake/build/bin/kore-lean "$file" "$module" "$start"
--fixed-defaults --budget=200 --verify --json` with the paths from
`semantics_suite.rows(200)`. Both exited zero. Neither has a decoded outer answer.

### Exact observations

Each line below records the direct and decoded JSON from the long run,
with the two independent direct checks marked by a null decoded value.
`both` means the two JSON values were identical, including the order of
finals. The comparator itself uses set equality for finals.

```jsonl
{"id":"priority","both":{"finals":["Lblb{}()"]}}
{"id":"rewrite","both":{"finals":["Lblc{}()"]}}
{"id":"int","both":{"finals":["Lblc{}(\\dv{SortN{}}(\"42\"))"]}}
{"id":"bool","both":{"undetermined":{"entry":"kk:t423-unstated-fact-conditional-end (7)"}}}
{"id":"string","both":{"finals":["Lblc{}(\\dv{SortT{}}(\"abcd\"),\\dv{SortT{}}(\"ab\"),\\dv{SortT{}}(\"ab\"),\\dv{SortT{}}(\"\"),\\dv{SortT{}}(\"abc\"))"]}}
{"id":"bytes","both":{"finals":["Lblc{}(\\dv{SortN{}}(\"3\"),\\dv{SortN{}}(\"255\"),\\dv{SortN{}}(\"0\"),\\dv{SortN{}}(\"9\"),\\dv{SortN{}}(\"24930\"),\\dv{SortB{}}(\"a\\xff\"))"]}}
{"id":"list","both":{"finals":["Lblc{}(\\dv{SortN{}}(\"2\"))"]}}
{"id":"set","both":{"finals":["ss{}(se{}(z{}()))"]}}
{"id":"map","both":{"finals":["Lblc{}(\\dv{SortKItem{}}(\"4\"))"]}}
{"id":"rangemap","both":{"finals":["Lblr{}(inj{SortN{},SortKItem{}}(\\dv{SortN{}}(\"1\")),inj{SortN{},SortKItem{}}(\\dv{SortN{}}(\"1\")),inj{SortN{},SortKItem{}}(\\dv{SortN{}}(\"2\")),inj{SortN{},SortKItem{}}(\\dv{SortN{}}(\"2\")),LblRangeMap'Coln'Range{}(inj{SortN{},SortKItem{}}(\\dv{SortN{}}(\"0\")),inj{SortN{},SortKItem{}}(\\dv{SortN{}}(\"3\"))),LblRangeMap'Coln'Range{}(inj{SortN{},SortKItem{}}(\\dv{SortN{}}(\"0\")),inj{SortN{},SortKItem{}}(\\dv{SortN{}}(\"3\"))))"]}}
{"id":"mint","both":{"finals":["Lblc{}(\\dv{SortB{}}(\"true\"),\\dv{SortB{}}(\"false\"),\\dv{SortB{}}(\"true\"),\\dv{SortB{}}(\"false\"),\\dv{SortB{}}(\"true\"),\\dv{SortB{}}(\"false\"),\\dv{SortB{}}(\"true\"),\\dv{SortB{}}(\"true\"),\\dv{SortB{}}(\"false\"),\\dv{SortB{}}(\"false\"),\\dv{SortB{}}(\"true\"),\\dv{SortM{SortEight{}}}(\"7p8\"),\\dv{SortM{SortEight{}}}(\"6p8\"))"]}}
{"id":"float","both":{"finals":["Lblc{}(\\dv{SortF{}}(\"2.0p53x11\"),\\dv{SortF{}}(\"-2.0p53x11\"),\\dv{SortF{}}(\"5.0p53x11\"),\\dv{SortF{}}(\"2.0p24x8\"),\\dv{SortF{}}(\"2.0p53x11\"),\\dv{SortF{}}(\"-3.0p53x11\"),\\dv{SortF{}}(\"1.5p24x8\"),\\dv{SortF{}}(\"1.5p53x11\"),\\dv{SortF{}}(\"0.5p24x8\"))"]}}
{"id":"malformed","both":{"refused":"kk:t412-ill-sorted-application"}}
{"id":"nomodel","direct":{"nomodel":["kk:t840-axiom-denotes-empty-set"]},"decoded":{"unsupported":"unsupported:eq-off-form"}}
{"id":"legacy","direct":{"finals":["Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortS{},SortKItem{}}(Lblout'LParUndsCommUndsCommUndsRParUnds'CASE-SYNTAX'Unds'S'Unds'Int'Unds'Int'Unds'Int{}(\\dv{SortInt{}}(\"3\"),\\dv{SortInt{}}(\"3\"),\\dv{SortInt{}}(\"4\"))),dotk{}())),Lbl'-LT-'generatedCounter'-GT-'{}(\\dv{SortInt{}}(\"0\")))"]},"decoded":null}
{"id":"legacy-hooks","direct":{"finals":["Lbl'-LT-'generatedTop'-GT-'{}(Lbl'-LT-'k'-GT-'{}(kseq{}(inj{SortS{},SortKItem{}}(Lblq'LParUndsCommUndsCommUndsCommUndsCommUndsCommUndsCommUndsCommUndsCommUndsRParUnds'CASE-SYNTAX'Unds'S'Unds'Bool'Unds'Bool'Unds'Bool'Unds'Bool'Unds'Bool'Unds'Bool'Unds'Bool'Unds'Bool'Unds'Bool{}(\\dv{SortBool{}}(\"false\"),\\dv{SortBool{}}(\"false\"),\\dv{SortBool{}}(\"false\"),\\dv{SortBool{}}(\"false\"),\\dv{SortBool{}}(\"false\"),\\dv{SortBool{}}(\"true\"),\\dv{SortBool{}}(\"false\"),\\dv{SortBool{}}(\"true\"),\\dv{SortBool{}}(\"true\"))),dotk{}())),Lbl'-LT-'generatedCounter'-GT-'{}(\\dv{SortInt{}}(\"0\")))"]},"decoded":null}
{"id":"t397-default","both":{"finals":["Lblk{}(Lblb{}())"]}}
```

## Why initialization works

The configuration keys use `inj{SortKConfigVar{},SortKItem{}}` on domain
values. Under fixed defaults `scalar?` recognizes the hookless sort through
`distinctTokens`. The old failure also depended on collection metadata.
As [the earlier trace](HARDENING.md#diagnosis-on-c1-t409-alone) records,
the Map sort lacked the element reference required by the collection
reader. The map could not be certified as a singleton, even though the
initializer takes just one Map variable. The frontend already propagates
the missing roles from the hooked concatenation in this revision.

On the unmodified baseline, the legacy trace reported a known `$DEF`
token and normalized 35,768 nodes to 35,797 nodes with `Lblstart` in the
computation cell in 1.667 s. Both legacy traces progressed past P1 and
initialization. The current Map sort carries `concat`, `unit` and `element`.
Every completed comparison reported `outerP1`,
`unaryInitializer` and `knownConfigKey`. No cast or key special case was added.

The outer context has 5,431 equation heads, so `auto` already selects CBV
(threshold 256). The comparator uses this default. As a separate check,
printing `Written.encode` for the priority input and running `kore-lean`
on that start with `--fixed-defaults --budget=200 --verify --json` took
48.028 s with `--eval-mode=auto` and 48.434 s with `--eval-mode=cbv`.
Both exited zero with identical 42,304-byte outer JSON, SHA-256
`e397071c5b55d2f7ed46f1020cd5824a40f4c8d340dd6f6b76c6e366a088b275`.
The full CLI also runs diagnostics that the graph comparator bypasses.

## Profiles and proof boundaries

Inclusive samples overlap. In the baseline legacy profile, 28.37% of
samples included `Pat.sameList`, 17.31% included `singleton` and 13.22%
included `P1.nodeOK`. For MInt, 31.37% included collection normalization,
29.12% the nested reader, 17.97% `hostEmpty` and 11.47% `unique`.
A separate CLI profile showed repeated signature construction in
`Unwritten.detect`.

* `same_eq_shared` allows pointer equality at shared application children
  with structural fallback. `closed_eq_tree` skips constructing free-variable
  lists on ordinary ground applications and retains binder handling.
* `Exec.Normalize.storedChild` and `reuseValue` prove the same closed,
  singleton, node-checked invariant for reused values. A host result alone
  cannot establish it for the children. `denyCase` uses checked lookup
  results for the variables of the guard.
* `groundEval` descends through repeated list, set and map concatenations
  and calls the host at the outer concatenation. The proof composes
  denotation-preserving child steps. CBV simplifies the logical structure
  of a collection meet without re-running hooks on every suffix.
* `KeyIndex.unique_of_distinct` and `checkKeys_eq_indexed` justify the
  hash-set check against the original pairwise comparison. The nested
  reader requires one unrestricted, provably injective unary head and
  one hookless token sort under the distinct-elements reading. Different
  payloads must imply a negative deep comparison. Duplicates, mixed keys
  and inconclusive evidence fall back to the original algorithm.
* The unwritten-result diagnostic shares the request signature across
  calls in a scan. Its candidate check and proof still apply to the same
  request. No changes were made to the codec, agreement, replay or K sources.

## Remaining cases

**t840** asserts bottom and a contradiction. The direct P3 result is
`nomodel`. The frozen `modelOf` rule explicitly omits whole-theory model
checking (`kore-step.k:440–465`). The unread assertion mentions the start
symbol `Lbla`, so `senPut` records it, `cxUnread` finds it, and
`uncoveredBy` stops with `ticketOffForm()` (`kore-eval.k:1235–1236,1554,5051–5053,5173`).
The [recorded trace](HARDENING.md#limits-of-this-comparison) and the new
26-row replay agree on the operational result. A separate P3 record is
allowed by the corpus but cannot satisfy the equality here. More fuel
cannot change that completed answer.

**Legacy** and **legacy-hooks** reached `modulesChecked` at tick 5 in
57.605 and 55.046 s, then `read` at tick 6 in 68.898 and 67.413 s in
separate search traces. The earlier hardening traces took 222.543 and
236.670 s to reach `read` on the older fixture. Neither new trace reached
tick 7 before its cutoff. A second set of isolated comparisons using the
same evaluator before the CLI diagnostic change also timed out at 540 s
for each legacy case.

The `read` rule (`kore-validate.k:2357–2359`) builds the signature,
checks overloads, reads aliases and cell declarations, and builds the
attribute census. These computations consume the same scope list.
`readSentences` recurses on the tail (lines 687–688), as do the
`owise` clauses for `cellDecls`, `symAttrs` and `aliasDefs` (2171, 2730,
2993). The two right-associated lists contain 423 and 424 sentences
(36,442 and 37,331 nodes). Summing the node counts across all nonempty
suffixes gives 7,261,031 and 7,552,189 respectively. Checking an
entire suffix at every step takes quadratic work even for bounded-size
sentences. These counts describe the input structure. The number of
actual P1 invocations depends on which checks reuse earlier results.

In a separate probe I took the actual tick-6 list from `legacy` and
ran individual calls with `groundEval` (cap 300,000, fuel 5,000).
`aliasDefs` produced a 62-node map in 32.088 s, `cellDecls` a 39-node
list in 65.420 s and `ovlArgCheck` returned `pass` in 7.437 s.
These calls were timed outside the full step. During
`read`, inclusive samples included `P1.nodeOK` (47.7%), the nested reader
(33.70%), `excluded` (19.59%) and `hostEmpty` (14.06%). The unresolved cost
is repeated validation and collection matching during a single expansion.
Both legacy cases remain open. The observations establish neither an
expansion bound nor a semantic impossibility.

## Regression checks

`lake build && lake build tools` completed without errors or warnings.
`python3 tools/check.py` passed with zero forbidden tokens, import depth
54 and 72 modules in the Logic closure. The audit covered 42,774 declarations
in 609 library modules and 118 declarations in four executable roots.
Applying the same transitive axiom check to the test imports covered
380 declarations in 11 modules. Only `propext`, `Classical.choice` and
`Quot.sound` were allowed.

`lake env lean --run tools/Run.lean` and `python3 tools/cli_test.py` passed,
including the one-head recursive CBV example, both outcomes of the 1,210-entry
priority test and the distinct, duplicate and undecided key checks.

```sh
for suite in legacy flow; do
  python3 tools/scorecard.py --suite "$suite" --budget 200 --timeout 2.0 --json-out ".lake/$suite.json"
done
```

Every JSON row had `status = pass` and `replayed = true`. LEGACY passed
71/71 in 1.203 s and FLOW passed 2,849/2,849 in 3.975 s, for 2,920/2,920
in 5.178 s of reported wall time, including 71 and 2,307 finals respectively.
