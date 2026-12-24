# Kayo

**Kayo** ("Knocking Out Obligations") is a Rust and Lean 4 verification and execution engine for Matching Logic / KORE specifications and **`kayo-lang`** (`.kayo`) executable semantics.

From a single `.kayo` / `kayo.toml` specification, `kayo` targets four sibling backends with differential parity plus generic language tooling:

- **CoreEval**: Direct Core-IR reference interpreter with checked fixed-width arithmetic and live WebAssembly Component `extern hook` dispatch.
- **NativeLayer**: Zero-interpreter Rust/WASM AOT codegen emitting stateful `step(&mut state, &hooks)` machines, typestate coroutine APIs, `O(1)` streaming `query` evaluators, and composable WebAssembly Components (`wasmtime 51`, native Cranelift + `pulley32` on `wasm32-unknown-unknown`).
- **SymbolicLayer**: Standard Reference-K 7.1.337 KORE lowering executed by `kayo-symbolic`, including `[simplification]` axioms for terminating equational laws and live Wasm Component hooks.
- **LeanLayer**: Deterministic, zero-`sorry`, zero-`axiom`, zero-`native_decide` Lean 4 extraction (`step?`, inductive `Step`, `step_sound`, `mapping <->` roundtrip proofs, `#[decreases]` termination).
- **Z3 SMT Verification (`kayo dsl prove`)**: Discharges pure equational `law`s, 1-step inductive `M::steps` machine laws, syntactically unresolved rule guard disjointness, and static checked-arithmetic overflow bounds.
- **ToolingLayer (`kayo dsl editor-bundle`)**: Generates TextMate, Tree-sitter, WIT, VS Code, and Neovim syntax bundles directly from any `grammar` block.
- **KORE-in-Lean (`kore-in-lean/`)**: Standalone Lean 4.37.0 model-theoretic KORE specification (`KoreLean.Logic`), certified evaluator with proof-carrying replay, and P3 model checker anchored to the normative KORE corpus in `semantics/kore/`.

## Prerequisites

- **Rust** >= 1.90 (`cargo`, `rustc`)
- **Optional**: `z3` (for `kayo dsl prove` and SMT discharge), **Lean 4.37.0** / `lake` (for `kore-in-lean/` and the `LeanLayer` backend), and `rustup target add wasm32-unknown-unknown` (for browser/Pulley builds).

## Quick Start

```bash
# Build the CLI
cargo build -p kayo-cli

# Run the full workspace test suite
cargo test --workspace

# Run the workspace test suite with live WebAssembly guest hooks
cargo test --workspace --features kayo-cli/wasm-hooks,kayo-cli/flow-adapters,kayo-external-tests/wasm-hooks

# Check the compiler against held-out specifications kept outside this repository
# (requires Lean 4.37.0 and `rustup target add wasm32-unknown-unknown`; the variable defaults to a sibling `semantics` directory)
KAYO_EXTERNAL_SEMANTICS_DIR=/path/to/semantics \
  cargo test -p kayo-external-tests --features kayo-external-tests/wasm-hooks

# Verify wasm32-unknown-unknown (Pulley + browser facade) build
cargo check --target wasm32-unknown-unknown -p kayo-dsl

# Build and verify the Lean 4 KORE foundation (requires Lean 4.37.0)
(cd kore-in-lean && lake build && python3 tools/check.py)
```

## Common CLI Commands

```bash
# Typecheck, overlap-check, and lower a .kayo file or kayo.toml project
kayo dsl check semantics/kayo-lang/corpus/17-law-steps-invariant-term.kayo

# Discharge laws, M::steps invariants, rule guard disjointness, and arithmetic bounds via Z3
kayo dsl prove semantics/kayo-lang/corpus/17-law-steps-invariant-term.kayo

# Differentially compare across CoreEval, Native, Symbolic, and Lean legs
kayo dsl compare semantics/kayo-lang/corpus/

# Run self-hosted kayo-lang conformance, coverage, and mutation checks
kayo hillclimb semantics/kayo-lang --gate

# Run KORE-in-K corpus coherence, ruling, and expectation checks
kayo kore coherence semantics/kore
kayo kore rulings semantics/kore
kayo kore expect --check semantics/kore

# Build or compose WebAssembly Components from a spec
kayo dsl build-component path/to/kayo.toml --out dist/spec.component.wasm
kayo dsl compose-components dist/spec.component.wasm dist/hook.component.wasm --out dist/composed.component.wasm

# Generate VS Code & Neovim editor bundles for any language with a `grammar` block
kayo dsl editor-bundle semantics/kayo-lang/spec/kayo.toml --out editors --ext .kayo
```

## VS Code Syntax Highlighting

A generated VS Code extension for `.kayo` lives in [editors/vscode/kayo-lang/](editors/vscode/kayo-lang). Install it with a symlink so regenerations update in place:

```bash
ln -sfn "$(pwd)/editors/vscode/kayo-lang" ~/.vscode/extensions/kayo-generated.kayo-lang-syntax-0.1.0
```

Then run `Developer: Reload Window` in VS Code. After editing [semantics/kayo-lang/spec/syntax.kayo](semantics/kayo-lang/spec/syntax.kayo), re-run `kayo dsl editor-bundle semantics/kayo-lang/spec/kayo.toml --out editors --ext .kayo` and reload VS Code.

## Documentation & Layout

- [ARCHITECTURE.md](ARCHITECTURE.md) — Crate layering (`L0`–`L6`), standing constraints, and workspace guardrails.
- [docs/dsl-design.md](docs/dsl-design.md) — Full `kayo-lang` language design specification.
- [docs/dsl-roadmap.md](docs/dsl-roadmap.md) — Shipped milestones and remaining tracks.
- [docs/FLOAT-CONTRACT.md](docs/FLOAT-CONTRACT.md) — IEEE-754 floating-point hook contract.
- [docs/kore-spec/SPEC-OVERVIEW.md](docs/kore-spec/SPEC-OVERVIEW.md) — Normative KORE specification overview, [DECISION-INDEX.md](docs/kore-spec/DECISION-INDEX.md), and [CORPUS-SCHEMA.md](docs/kore-spec/CORPUS-SCHEMA.md).
- [kore-in-lean/README.md](kore-in-lean/README.md) — Stage-2 Lean 4 KORE library (`KoreLean`) and verified evaluator.
- [semantics/kayo-lang/corpus/](semantics/kayo-lang/corpus) — 101-file executable `kayo-lang` contract corpus.
- [semantics/kore/README.md](semantics/kore/README.md) — Normative KORE ruling catalogue, verification corpus, and frozen Stage-1 KORE-in-K oracle.

## License

Dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), at your option.

Core library crates (`kayo-kore`, `kayo-hooks`, `kayo-bundle`, `kayo-symbolic`, `kayo-dsl`, `kayo-k-frontend` with default features, `kayo-check` with default features, and `kore-in-lean`) contain only MIT/Apache-2.0 code. Optional K Framework 7.1.337 prelude compatibility files live in the opt-in `kayo-k-prelude` crate under the University of Illinois/NCSA Open Source License; see [THIRD-PARTY-NOTICES.md](THIRD-PARTY-NOTICES.md).
