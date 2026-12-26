# Kayo

**Kayo** ("Knocking Out Obligations") is a Rust and Lean 4 verification and execution engine for **`kayo-lang`** (`.kayo`) executable semantics and Matching Logic / KORE specifications.

From a single `.kayo` / `kayo.toml` specification, `kayo` targets five differentially checked execution legs plus Z3 SMT discharge and spec-driven language tooling:

- **CoreEval (`kayo-lang-eval`)**: Direct Core-IR reference interpreter with checked fixed-width arithmetic, `kayo-budget` host resource protection, time-travel checkpoint sessions, crash-DST refinement checking, and live WebAssembly Component `extern hook` dispatch.
- **NativeLayer (`kayo-lang-verify` + `kayo-native-rt`)**: Zero-interpreter `#![no_std]` Rust/WASM AOT codegen emitting stateful `step(&mut state, &hooks)` machines, typestate coroutine APIs, `O(1)` streaming `query` evaluators, and composable WebAssembly Components (`wasmtime 51`, native Cranelift + `pulley32` on `wasm32-unknown-unknown`).
- **SymbolicLayer (`kayo-lang-kore` + `kayo-symbolic`)**: Standard Reference-K 7.1.337 KORE lowering executed by `kayo-symbolic`, including `[simplification]` axioms for terminating equational laws and live Wasm Component hooks.
- **LeanLayer (`kayo-lang-verify` + `lean/kayo-prelude` + `lean/kayo-bridge`)**: Deterministic, zero-`sorry`, zero-`axiom`, zero-`native_decide` Lean 4 extraction (`step?`, inductive `Step`, `step_sound`, `mapping <->` roundtrip proofs, `#[decreases]` termination, and inline selected equations).
- **KORE-in-Lean (`kore-in-lean/`)**: Standalone Lean 4.37.0 model-theoretic KORE specification (`KoreLean.Logic`), certified evaluator (`kore-lean`) with proof-carrying replay, and P3 model checker anchored to the normative KORE corpus in `semantics/kore/`.
- **Z3 SMT Verification (`kayo-smt-ir` + `kayo prove`)**: Deterministic `:rlimit`-bounded discharge of pure equational `law`s, 1-step inductive `M::steps` machine invariants, rule guard disjointness, and static checked-arithmetic overflow bounds.
- **Tooling V2 (`kayo serve`, `kayo build`)**: Spec-driven LSP, MCP, and DAP servers with Wasm Component sandboxing (`ide_wasm`), time-travel trace replay/fork, and generated TextMate, Tree-sitter, WIT, VS Code, and Neovim bundles from any `grammar` block.

## Prerequisites

- **Rust** >= 1.90 (`cargo`, `rustc`)
- **Optional**: `z3` (for `kayo prove` and SMT discharge), **Lean 4.37.0** / `lake` (for `kore-in-lean/`, `lean/*`, and `LeanLayer`), and `rustup target add wasm32-unknown-unknown` (for Wasm Component and browser/Pulley builds).

## Quick Start

```bash
# Build the CLI (default features: pure MIT/Apache-2.0, Stage-1 K crates quarantined)
cargo build -p kayo-cli

# Build with live WebAssembly Component guest hooks and Wasm IDE sandbox
cargo build -p kayo-cli --features wasm-hooks

# Build with opt-in Stage-1 KORE-in-K legacy crates (and optional NCSA K prelude)
cargo build -p kayo-cli --features legacy-kore-k
cargo build -p kayo-cli --features embedded-k-prelude

# Run the workspace test suite
cargo test --workspace

# Check against held-out external specifications (defaults to a sibling `semantics` directory)
KAYO_EXTERNAL_SEMANTICS_DIR=/path/to/semantics \
  cargo test -p kayo-external-tests --features kayo-external-tests/wasm-hooks

# Verify wasm32-unknown-unknown builds for the public SDK and symbolic engine
RUSTFLAGS="-D warnings" cargo check --target wasm32-unknown-unknown -p kayo-dsl -p kayo-symbolic

# Build and verify the Lean 4 KORE foundation (requires Lean 4.37.0)
(cd kore-in-lean && lake build && python3 tools/check.py)
```

## CLI Command Surface

The `kayo` CLI exposes 13 top-level command groups:

| Command | Purpose |
|---|---|
| `kayo check` | Typecheck, overlap-check, lower, and run differential/flow checks on `.kayo` files, `kayo.toml` projects, or `FLOW.toml` manifests |
| `kayo run` | Execute `.kayo` tests, functions, queries, machines, and time-travel trace sessions (`ktrc`) |
| `kayo prove` | Discharge `law`s, `M::steps` invariants, rule guard disjointness, and arithmetic overflow bounds via Z3 |
| `kayo hillclimb` | Run conformance, coverage, mutation testing, review gates, and self-hosted specification campaigns |
| `kayo fuzz` | Structure-aware property and differential fuzzing across legs |
| `kayo build` | Emit Native/Lean/KORE artifacts, WebAssembly Components, and VS Code / Neovim / TextMate / Tree-sitter editor bundles |
| `kayo fmt` | Trivia-preserving `.kayo` formatting and clean-index verification |
| `kayo diff` | Differentially compare specification revisions or execution legs (`CoreEval`, `Native`, `Symbolic`, `Lean`, `KORE-in-Lean`) |
| `kayo inspect` | Inspect lowered Core-IR, symbols, refusal diagnostics (`explain`), coverages, and trace artifacts |
| `kayo serve` | Launch spec-driven `lsp`, `mcp`, and `dap` protocol servers |
| `kayo certify` | Build, audit, replay, sign off, and verify Lean 4 proof certificates and v2 trust ledgers |
| `kayo kore` | KORE parsing, normalization, and (with `--features legacy-kore-k`) Stage-1 KORE-in-K corpus coherence, rulings, and expectation checks |
| `kayo cache` | Inspect, verify, and garbage-collect the per-user `CacheRoot` (`$KAYO_CACHE_DIR` / `$XDG_CACHE_HOME/kayo` / `$HOME/.cache/kayo`) |

### Common Examples

```bash
# Typecheck, overlap-check, and lower a .kayo file or kayo.toml project
kayo check semantics/kayo-lang/corpus/17-law-steps-invariant-term.kayo

# Discharge laws, M::steps invariants, rule guard disjointness, and arithmetic bounds via Z3
kayo prove semantics/kayo-lang/corpus/17-law-steps-invariant-term.kayo

# Run self-hosted kayo-lang conformance, coverage, and mutation checks
kayo hillclimb semantics/kayo-lang --gate

# Format .kayo sources
kayo fmt --check semantics/kayo-lang/spec/

# Start the spec-driven LSP, MCP, or DAP server
kayo serve lsp --spec semantics/kayo-lang/spec/kayo.toml

# Run KORE-in-K corpus coherence, ruling, and expectation checks (requires --features legacy-kore-k)
kayo kore coherence semantics/kore
kayo kore rulings semantics/kore
kayo kore expect --check semantics/kore
```

## Workspace Overview

The Cargo workspace contains **26 crates** organized into an acyclic 9-depth DAG (`D0`–`D8`); see [ARCHITECTURE.md](ARCHITECTURE.md) for the full dependency table:

- **Core infrastructure (`D0`–`D1`)**: `kayo-budget`, `kayo-hooks`, `kayo-native-rt`, `kayo-par`, `kayo-process`, `kayo-telemetry`, `kayo-verify`, `kayo-cas-core`, plus opt-in `kayo-k-prelude` and dev-only `kayo-external-tests`.
- **KORE & symbolic stack (`D2`–`D3`)**: `kayo-kore`, `kayo-kore-transforms`, `kayo-symbolic` (`wasm32`-clean).
- **`kayo-lang` compiler, evaluator & verification stack (`D2`–`D7`)**: `kayo-lang-core`, `kayo-lang-fmt`, `kayo-lang-kore`, `kayo-smt-ir`, `kayo-lang-eval`, `kayo-lang-verify`, `kayo-lang-flow`, and the `wasm32`-clean public facade `kayo-dsl`.
- **Quarantined Stage-1 K crates (opt-in `legacy-kore-k`)**: `kayo-k-frontend`, `kayo-check`, `kayo-verify-kore`, and `kayo-kore-corpus`.
- **CLI (`D8`)**: `kayo-cli`.

## VS Code Syntax Highlighting

A generated VS Code extension for `.kayo` lives in [editors/vscode/kayo-lang/](editors/vscode/kayo-lang).
Install it with a symlink so regenerations update in place:

```bash
ln -sfn "$(pwd)/editors/vscode/kayo-lang" ~/.vscode/extensions/kayo-generated.kayo-lang-syntax-0.1.0
```

Then run `Developer: Reload Window` in VS Code.

## Documentation & Layout

- [ARCHITECTURE.md](ARCHITECTURE.md) — 26-crate DAG (`D0`–`D8`), 5-leg execution, Lean 4 packages, `CacheRoot`, standing constraints, and workspace guardrails.
- [docs/dsl-design.md](docs/dsl-design.md) — Full `kayo-lang` language design specification.
- [docs/dsl-roadmap.md](docs/dsl-roadmap.md) — Shipped milestones and active tracks (`kore-in-kayo` -> `k-in-kayo`, Tooling V2).
- [docs/FLOAT-CONTRACT.md](docs/FLOAT-CONTRACT.md) — IEEE-754 floating-point hook contract.
- [docs/kore-spec/SPEC-OVERVIEW.md](docs/kore-spec/SPEC-OVERVIEW.md) — Normative KORE specification overview, [DECISION-INDEX.md](docs/kore-spec/DECISION-INDEX.md), and [CORPUS-SCHEMA.md](docs/kore-spec/CORPUS-SCHEMA.md).
- [kore-in-lean/README.md](kore-in-lean/README.md) — Lean 4 KORE library (`KoreLean`) and certified evaluator.
- [semantics/kayo-lang/corpus/](semantics/kayo-lang/corpus) — Executable `kayo-lang` contract corpus (409 top-level / 736 total `.kayo` files).
- [semantics/kore-in-kayo/](semantics/kore-in-kayo) — Active self-hosted KORE specification in `kayo-lang`.
- [semantics/kore/README.md](semantics/kore/README.md) — Normative KORE ruling catalogue, verification corpus, and Stage-1 KORE-in-K oracle.

## License

Dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), at your option.

Default builds of every workspace crate — including `kayo-cli`, `kayo-dsl`, `kayo-symbolic`, `kayo-kore`, `kayo-hooks`, `kayo-cas-core`, `kayo-lang-*`, `kore-in-lean`, and `lean/*` — contain only MIT/Apache-2.0 code.
Optional Reference-K 7.1.337 prelude compatibility files live in the opt-in `kayo-k-prelude` crate under the University of Illinois/NCSA Open Source License and are compiled only when the `embedded-k-prelude` feature is explicitly enabled; see [THIRD-PARTY-NOTICES.md](THIRD-PARTY-NOTICES.md).
