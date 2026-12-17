# KORE Corpus & Registry Schema

This document describes the live TOML schemas under [`semantics/kore/`](../../semantics/kore/README.md).
The full historical schema archive remains in [`semantics/kore/SCHEMA.md`](../../semantics/kore/SCHEMA.md).

## 1. Open-Point Parameter Registry (`open-points.toml`)

Each `[[parameter]]` entry defines one semantic ambiguity with a stable kebab-case identifier:

```toml
[[parameter]]
name = "rule-blocks-with-undefined-result"
entry = "kk:t03-applied-rule-blocks"
default = "applied-blocks"          # OR: policy = "..." + picks = [...]
reason = "One-line first-principles justification."
status = "decided"
```

- `name` must be unique, lowercase kebab-case, and contain no catalogue ID (`t###`).
- `entry` cites `kk:<dir>` matching `semantics/kore/texts/<dir>/entry.toml`.
- For entries with multiple open points, `point = "<slug>"` disambiguates them (`kk:<dir>/<point>#<reading>`).
- Checked by `kayo kore rulings semantics/kore` and consumed by `kore-in-lean/KoreLean/Registry/Snapshot.lean` and `kore-in-lean/tools/scorecard.py`.

## 2. Unsupported Ticket Registry (`TICKETS.toml`)

Each `[[ticket]]` registers one canonical `unsupported:<slug>` identifier:

```toml
[[ticket]]
ticket = "unsupported:connective"
family = "syntax"
construct = "..."
function = "..."
prose = "..."
```

- Every ticket ID matches `^unsupported:[a-z0-9-]+$`.
- `family` is one of 17 plain domain families (`bytes`, `collections`, `equations`, `floats`, `hooks`, `matching`, `mint`, `overloads`, `readings`, `rendering`, `residuals`, `search`, `strings`, `syntax`, `theory`, `units`, `validity`).
- Enforced by `kayo kore coherence semantics/kore` and mirrored in `kore-in-lean/KoreLean/Registry/Tickets.lean`.

## 3. Normative Ruling Entries (`texts/t###-<slug>/entry.toml`)

Each directory under `semantics/kore/texts/` defines one numbered specification clause (`kk:t###-<slug>`):
- `family`: one of the 14 semantic families (used to generate [DECISION-INDEX.md](DECISION-INDEX.md)).
- `[[reading]]`: named candidate interpretations (`name`, summary).
- `[ruling.kore]`: the normative ruling, citing external K documentation or Reference-K evidence, with optional `end` / `default_end` for self-contained ruling texts.

## 4. Verification Controls (`controls/<id>/`) & Malformed Cases (`malformed/<id>/`)

Each control directory contains:
- `<id>.kore`: standalone KORE definition text.
- `start.kore`: KORE start pattern.
- `end.toml`: the normative argued expected end (`module`, `[end]` or `[[end]]` blocks with optional `readings = [...]`, optional `[default_end]`, and rationale).
- `kore-k*.toml` *(generated)*: sidecar documents for the Stage-1 `kore.k` oracle, regenerated and verified with `kayo kore expect --check semantics/kore`.

Supported `[end]` shapes in `end.toml`:
- `finals = ["<kore-pattern>", ...]`
- `nomodel = ["kk:...", ...]`
- `refused = "kk:..."`
- `open = ["kk:...", ...]`
- `undetermined = "kk:..."` (or `{ entry = "kk:..." }`)
- `unwritable = { sort = "<Sort>", entry = "kk:..." }`
- `unsupported = "unsupported:<slug>"`

## 5. Real Kompiled Definitions (`cases/c##-<slug>/`)

Each of the 71 `LEGACY-FLOW.toml` cases contains a real Reference-K 7.1.337 kompiled definition:
- `def.k`: original K source.
- `definition.kompile-7.1.337-haskell.kore`: kompiled KORE definition.
- `start.kore` / `pgm.kore`: initial configuration pattern.
- `entry.toml` / `kore-k.toml`: expected final configuration and metadata.

## 6. Gate Manifests (`FLOW.toml`, `LEGACY-FLOW.toml`, `kayo.toml`)

- **`FLOW.toml`:** Drives `kayo check semantics/kore/FLOW.toml` (2,846 judged programs across `texts/`, `malformed/`, `controls/`, 190 `[[same_theory]]` equivalence pairs, and 29 explicit Stage-1 `kore.k` waivers) and supplies waiver metadata to `kore-in-lean/tools/scorecard.py`.
- **`LEGACY-FLOW.toml`:** Drives the 71 real kompiled cases (`cases/*/kore-k.toml`).
- **`kayo.toml`:** Kayo-native manifest with per-control policy declarations and projections.
- **Coherence & Rulings Checks:**
  - `kayo kore coherence semantics/kore` verifies structural end-shape validity, ticket registration, and open-point coherence across all 2,794 control and malformed documents.
  - `kayo kore rulings semantics/kore` verifies all 440 ruling entries, 166 open-point parameters, `kk:` citations, and rule stamps.
