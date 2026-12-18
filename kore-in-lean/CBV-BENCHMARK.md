# KORE call-by-value evaluation and replay

Measured on 2026-12-18 with Lean 4.37.0. Baseline `fed677e450b3b0650d6ab34c7ad1561a885a4cc9`, implementation `af8fcd9ffc5dd1363dd5cd1b20e965057bd802f1`.

## End-to-end wall time

| Workload | Baseline | After | Result |
|---|---:|---:|---|
| Smoke | >601.541 s | 10.896 s | Exact ground tuple |
| Private import | >601.543 s | 11.269 s | Exact ground tuple |
| Smoke with replay | Unmeasured | 16.489 s | Verified |
| Private import with replay | Unmeasured | 15.658 s | Verified |
| KAYO-SPEC validation and indexing | 455.599 s | 2.847 s | Exit 3 at zero budget |
| KORE-NATIVE validation and indexing | 3.115 s | 2.794 s | Exit 3 at zero budget |
| Kayo comparison, 113 cases | 415.415 s | 14.044 s | 60/60 runtime, 53 static refusals |
| LEGACY | 1.721 s | 1.402 s | 71/71 passed and replayed |
| FLOW | 4.261 s | 4.047 s | 2,849/2,849 passed and replayed |

The baseline selected CBV automatically for this definition. Both plain runs were stopped without answers at the times shown. The median times imply speedups of at least 55× for smoke and 53× for private import. Each new direct run used a fresh process. The four CBV rows give medians of three runs on a shared host. Individual times in seconds follow.

| Start | CBV | CBV with replay |
|---|---|---|
| Smoke | 7.191, 12.121, 10.896 | 12.384, 19.610, 16.489 |
| Private import | 11.269, 12.054, 9.773 | 12.635, 16.484, 15.658 |

KORE-NATIVE uses three interleaved before/after pairs. KAYO-SPEC validation and the 113-case comparison each use one run per version. Both comparison legs had zero incomplete, skipped, disagreeing or erroneous cases. The scorecard used medians of nine interleaved pairs per suite with the same Python driver and each revision's corpus binary. The per-case classifications and outputs matched the baseline across every pair. All 2,920 rows passed with `replayed=true`, including 71 LEGACY and 2,307 FLOW finals.

## Exact verified results

Each new direct run exited 0 with a single JSON final. Plain and verified runs matched the expected CoreEval encodings byte for byte after JSON decoding.

`start-smoke.kore` · `LblTest0{}()`

```text
LblVTuple{}(LblVOk{}(LblVStr{}(\dv{SortString{}}("int(42)"))),LblVTuple{}(LblVErr{}(LblVStr{}(\dv{SortString{}}("non-exhaustive-match"))),LblVOk{}(LblVStr{}(\dv{SortString{}}("some(int(3))")))))
```

`start-private.kore` · `LblTest1{}()`

```text
LblVTuple{}(LblVErr{}(LblVStr{}(\dv{SortString{}}("private-import"))),LblVTuple{}(LblVOk{}(LblVStr{}(\dv{SortString{}}("ok"))),LblVTuple{}(LblVOk{}(LblVStr{}(\dv{SortString{}}("ok"))),LblVErr{}(LblVStr{}(\dv{SortString{}}("parse-error"))))))
```

## Where the time went

A native Lean harness timed each phase in seconds. The full read includes parsing, validation and elaboration. The standalone parse is an independent measurement. Index time includes context construction and forcing the equation table. Normalization excludes search, conflict checks and replay.

| Definition | Load | Parse alone | Full read | Host cache | Facts and index | Normalize |
|---|---:|---:|---:|---:|---:|---:|
| KAYO-SPEC smoke before | 0.012 | 0.918 | 1.485 | 0.081 | 422.316 | 0.520, incomplete |
| KAYO-SPEC smoke after | 0.012 | 0.956 | 1.458 | 0.060 | 1.456 | 1.504, exact |
| KAYO-SPEC private after | 0.012 | 0.944 | 1.475 | 0.068 | 1.368 | 1.656, exact |
| KORE-NATIVE before | 0.019 | 1.277 | 1.766 | 0.123 | 0.828 | Skipped |
| KORE-NATIVE after | 0.022 | 1.434 | 1.810 | 0.117 | 0.706 | Skipped |

About 98% of baseline index samples were in `EquationOrder.direct`. Families of 8,826 and 7,931 equations repeatedly scanned their siblings. The new check uses consecutive runs of identical attributes to prove first rank, retaining the ordered members and original fallback. Auxiliary indexes are lazy and diagnostic queries use stable hash-based deduplication.

The baseline smoke normalizer stopped at a 326-node residual. An `owise` premise had 7,930 guards, exceeding the evaluator's nesting bound. CBV now checks each conjunct along the right spine and proves the whole premise from those checks.

## Reproduction and assurance

Run from `kore-in-lean/` with the release Kayo binary. Omit `--verify` for plain runs and omit `--eval-mode=cbv` on the baseline.

```sh
KAYO=${KAYO:-"$HOME/git/workspaces/matching-logic/kayo/target/release/kayo"}
D=/tmp/kayo-p1-bench
for name in smoke private; do
  time .lake/build/bin/kore-lean "$D/definition.kore" KAYO-SPEC "$D/start-$name.kore" \
    --budget=100000 --json --eval-mode=cbv --verify \
    functional-attribute-meaning=functional-axiom \
    constructor-attribute-meaning=no-confusion base2string-letter-case=lowercase
done
KAYO_KORE_LEAN="$PWD/.lake/build/bin/kore-lean" "$KAYO" dsl compare ../semantics/kayo-lang/corpus --legs core-eval,kore-lean
N=.lake/kore-native-bench
"$KAYO" compile ../semantics/kore/kore.k --main-module KORE-NATIVE \
  --syntax-module KORE-NATIVE-SYNTAX --emit-standard-kore -o "$N"
printf '%s\n' "LblinitGeneratedTopCell{}(Lbl'Stop'Map{}())" > "$N/start.kore"
time .lake/build/bin/kore-lean "$N/definition.kore" KORE-NATIVE "$N/start.kore" --budget=0 --fixed-defaults
for suite in legacy flow; do
  python3 tools/scorecard.py --suite "$suite" --budget 200 --timeout 2.0
done
```

- Supplied KAYO-SPEC had 9,986,457 bytes and 3,370 equation heads. SHA-256 `7aeceeace49342aea7df3ddc32f835122cb98b75f3666e69a8649e4d8cc302fc`.
- The historical KORE-NATIVE fixture was absent. Both binaries used the same fresh build and the [zero-budget procedure](HARDENING.md). It had 12,920,306 bytes and 5,431 equation heads. SHA-256 `dbd280a0cf16a344322ac2e6dc4201ed1e41189df95b74eae30dc6176d0a67c9`.
- `lake build && lake build tools` completed with zero warnings or errors. `python3 tools/check.py` passed with zero forbidden tokens or imports, depth 54 and 72 modules in the Logic closure. The library, executable and tools audits found only `propext`, `Classical.choice` and `Quot.sound`, including for `CLI.evaluate_sound`, `Exec.verify`, `Backend.runtime_sound` and `Backend.Sound.graph`.
- `lake env lean --run tools/Run.lean` and `python3 tools/cli_test.py` passed. A one-head, 40-level recursion reaches `zero{}()` with CBV and replay. The CLI also verifies a late hit and the fallback in a 1,210-entry priority table.
- Search and replay share one mode. The default `auto` selects CBV above 256 equation heads. Explicit `cbv` and `step` bypass the threshold. Lean callers constructing `Request` positionally or destructuring `CLI.options` must account for the new trailing mode. Kayo and its padding are unchanged.
