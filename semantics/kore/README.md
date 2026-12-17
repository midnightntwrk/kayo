# KORE Specification Corpus & Frozen Stage-1 Oracle (`semantics/kore/`)

This directory holds the normative KORE ruling catalogue, open-point parameter registry, unsupported-ticket registry, differential verification corpus, and frozen Stage-1 KORE-in-K oracle (`kore*.k`) for Kayo and KORE-in-Lean.

For the full mathematical and operational specification, see [docs/kore-spec/SPEC-OVERVIEW.md](../../docs/kore-spec/SPEC-OVERVIEW.md).
For a family-grouped index of all 166 decided semantic parameters, see [docs/kore-spec/DECISION-INDEX.md](../../docs/kore-spec/DECISION-INDEX.md).
For the manifest and file schema, see [docs/kore-spec/CORPUS-SCHEMA.md](../../docs/kore-spec/CORPUS-SCHEMA.md).

## Authority Model

1. **Primary source of truth:**
   - The 440 normative ruling entries in [`texts/`](texts/).
   - The 166 decided semantic parameters in [`open-points.toml`](open-points.toml).
   - The argued expected ends in [`controls/*/end.toml`](controls/INDEX.md), [`cases/*/entry.toml`](cases/), and [`malformed/*/end.toml`](malformed/).
   - The machine-checked Lean 4 semantics and soundness proofs in [`kore-in-lean/`](../../kore-in-lean/README.md).
2. **Frozen Stage-1 empirical oracle:**
   - The 13 `.k` files (`kore.k`, `kore-syntax.k`, `kore-*.k`) and [`MUTATIONS.toml`](MUTATIONS.toml) remain frozen at git tag `stage1-kore-in-k-freeze` (`0375d0a0`), with only mechanical clean-ticket renaming and explicit partial-reason ranking applied on `main`.
   - `kore-in-lean` and `kayo` must match all unwaived expected ends across `FLOW.toml` and `LEGACY-FLOW.toml`.
   - `kore-in-lean` is expected to be strictly faster and more precise than `kore.k` on cases waived in `FLOW.toml`.

## Directory Map

| Path | Role | Status |
|---|---|---|
| [`open-points.toml`](open-points.toml) | 166 decided semantic parameters (`name`, `entry`, `default`/`policy`, rationale) | Live normative registry |
| [`TICKETS.toml`](TICKETS.toml) | 170 canonical `unsupported:<slug>` ticket IDs across 17 domain families | Live normative registry |
| [`texts/`](texts/) | 440 ruling entries (`t01`..`t851`, grouped into 14 semantic families) | Live normative catalogue |
| [`controls/`](controls/INDEX.md) | 2,766 minimal KORE verification cases (`<id>.kore`, `start.kore`, `end.toml`); see [`controls/INDEX.md`](controls/INDEX.md) | Live shared corpus |
| [`cases/`](cases/) | 71 real Reference-K 7.1.337 kompiled definitions (`LEGACY-FLOW.toml`) | Live real-definition suite |
| [`malformed/`](malformed/) | 28 ill-formed KORE syntax and validity negative cases | Live negative suite |
| [`snapshots/`](snapshots/) | Compressed Tier-0 Reference-K 7.1.337 cached oracle snapshot (`ref-k-7.1.337.zst`) | Live cached oracle |
| [`FLOW.toml`](FLOW.toml) / [`LEGACY-FLOW.toml`](LEGACY-FLOW.toml) | Differential check manifests (2,846 `FLOW` + 71 `LEGACY` cases) | Live verification gates |
| [`kayo.toml`](kayo.toml) | Kayo-native manifest with per-control policy declarations | Live manifest |
| [`READINGS.toml`](READINGS.toml) / [`coherence-policy.toml`](coherence-policy.toml) | Reading admissibility and expected-end coherence rules | Live corpus lint config |
| `kore*.k`, [`MUTATIONS.toml`](MUTATIONS.toml), [`DEFAULTS.toml`](DEFAULTS.toml), [`PREMISES.toml`](PREMISES.toml), [`STAMPS.toml`](STAMPS.toml) | Frozen Stage-1 KORE-in-K specification and mutation evidence | Frozen Stage-1 oracle |
| [`specs/SPECS.toml`](specs/SPECS.toml) | SHA-256 provenance index of external reference specifications (MPFR, WG14 C) | Frozen provenance archive |

## Common Verification Commands

Run all commands from the repository root (`/path/to/kayo`):

### Stage-2 Lean 4 (`kore-in-lean`) Differential Scorecard (~3.7 s total)
```sh
cd kore-in-lean
python3 tools/scorecard.py --suite legacy --budget 200 --timeout 2.0
python3 tools/scorecard.py --suite flow --budget 200 --timeout 2.0
```

### Stage-1 Frozen KORE-in-K Oracle & Corpus Linters (`kayo`)
```sh
kayo check semantics/kore/LEGACY-FLOW.toml
kayo check semantics/kore/FLOW.toml
kayo kore coherence semantics/kore
kayo kore rulings semantics/kore
kayo kore expect --check semantics/kore
```

### Written-Input `T5` Fixed-Point Comparison (`kore-lean` running compiled `kore.k`)
```sh
kayo compile semantics/kore/kore.k \
  --main-module KORE-NATIVE --syntax-module KORE-NATIVE-SYNTAX \
  --emit-standard-kore -o /tmp/kore-t5-def
cd kore-in-lean
python3 tools/t5_suite.py /tmp/kore-t5-def/definition.kore --budget 200 --case-ms 30000 --timeout 180
```
