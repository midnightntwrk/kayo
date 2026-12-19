# Kayo Architecture

Kayo ("Knocking Out Obligations") is a clean-slate engine for executable semantics, mutation testing, differential checking, coverage, and symbolic verification.

## Macro 3-Stage Product Roadmap

1. **Stage 1 (Frozen KORE-in-K Oracle)**: Build the Kayo Rust engine and normative KORE corpus (`semantics/kore/`) with high execution speed and clean, modular architecture.
2. **Stage 2 (`kore-in-lean/`)**: Clean Lean 4 KORE foundation (`kore-in-lean/`, namespace `KoreLean`, including `KoreLean.Logic`, verified builtins, and certificate replay soundness proofs) anchored directly to `semantics/kore/` inside the Kayo monorepo.
3. **Stage 3**: Build a unified Lean codegen/proof bridge connecting `kayo-dsl`'s `LeanBackend` (`Spec.lean`) and external K/KORE definitions to `KoreLean.Logic`'s `KoreLean.Bridge.Presentation`.

## Strict Acyclic Layering

| Layer | Crate | Dependencies | Role |
|---:|---|---|---|
| L0 | `kayo-kore` | *(leaf)* | Interned KORE AST, 2-token streaming lexer, compact printer, BLAKE3 canonical digest, zero-alloc `Pattern::drop`, structural KORE-to-KAST bridge |
| L1 | `kayo-hooks` | `kayo-kore` | Single-source `HookId` + `HookDescriptor` table, zero-alloc domain math (`FloatFormat`, `SmallInt`), optional capped-pool Wasmtime guest hooks |
| L2 | `kayo-bundle` | `kayo-kore`, `kayo-hooks` | Unified `manifest.json` `CompiledBundle` (execution, proving, checking), hot `sentence_provenance` + cold `.prov.zst`, `BuildFingerprint`, `TelemetrySink` |
| L2.5 (opt) | `kayo-k-prelude` | *(leaf, optional)* | Opt-in embedded Reference-K 7.1.337 standard prelude files (NCSA-licensed), enabled only when the `embedded-k-prelude` feature is requested |
| L3 | `kayo-k-frontend` | `kayo-kore`, `kayo-hooks`, `kayo-bundle`, *(opt)* `kayo-k-prelude` | Boxed legacy K-language frontend (fail-closed lowering, hybrid-DFA lexer, token-indexed arena Earley parser, `CompiledWorkspace::patch_rules`; tracked for replacement by `semantics/k-in-kayo/`) |
| L4 | `kayo-symbolic` | `kayo-kore`, `kayo-hooks`, `kayo-bundle` | Strictly-symbolic execution, matching, simplification, Z3, confluence, `RunRequest` / `ReadingPolicy` / `ExecutionBudget` / `EvalTrace` |
| L5 | `kayo-dsl` | `kayo-kore`, `kayo-hooks`, `kayo-bundle`, `kayo-symbolic` | Standalone `kayo-lang` executable semantics compiler (`docs/dsl-design.md`): sealed Core-IR, 4 sibling backends (`CoreEval`/`Native`/`Symbolic`/`Lean`), `ToolingLayer` (TextMate/Tree-sitter/VS Code/Neovim/WIT), Wasm Components, `hillclimb.toml`/`FLOW.toml` oracle drivers, and Z3 `prove` |
| L5 | `kayo-check` | `kayo-kore`, `kayo-bundle`, `kayo-k-frontend`, `kayo-symbolic` | Generic obligation/mutation/comparison/coverage/property engine: 7 core concepts, unified binary CAS + locked fail-closed `gc`, serde lockfile, `kayo-adapter/1` JSONL, pluggable `FlowDerivationProvider` |
| L5.5 (leaf) | `kayo-kore-corpus` | `kayo-kore`, `kayo-bundle`, `kayo-k-frontend`, `kayo-symbolic`, `kayo-check` | KORE-in-K corpus tooling: corpus boundary verdicts, ruling catalogue and citation validation, expected-end coherence, `kore-k*.toml` control generation, KORE equivalence transforms, structural census, and `end.toml` case derivation; no L0–L5 core crate may depend on it |
| L6 | `kayo-cli` | `kayo-bundle`, `kayo-k-frontend`, `kayo-symbolic`, `kayo-dsl`, `kayo-check`, `kayo-kore-corpus` | Unified `clap` CLI (including `kayo hillclimb`, `kayo check`, `kayo dsl`, and `kayo kore <subcommand>`), warm JSONL daemon, benchmark harness, and 3-tier cached differential oracle |

## Standing Constraints

- **C-01 (Strictly Symbolic Backend)**: `kayo-symbolic` stays strictly symbolic-execution-focused; never build a concrete-only Rust evaluator fast path (concrete speed belongs to `kayo-dsl`'s Native/Lean layers and Stage 2/3 Lean).
- **C-02 (Decoupled Lean Package)**: Stage-2 Lean 4 lives in `kore-in-lean/` as a separate Lake package (`kore-in-lean/lakefile.toml`, zero Cargo coupling) sharing the same repository pin as `semantics/kore/`.
- **C-03 (Reference-K 7.1.337 & Standard KORE Compatibility)**: `kore.k` and `kore-syntax.k` remain valid standard K 7.1.337 with symbol-signature parity; emitted standard `definition.kore` remains valid standard KORE.
- **C-04 (First-Principles Correctness)**: Justify semantic choices from first principles; never parse, print, compare, normalize, or interpret K or KORE in Python, regex, or shell text tools.
- **C-05 (Native Symbolic Engine)**: `kayo-symbolic` executes KORE directly via its native Rust symbolic engine with zero external interpreter dependencies in the default path.
- **C-06 (Anti-Overfitting)**: Design general abstractions from first principles; keep core L0–L5 crates free of corpus-specific assumptions and validate against held-out external language specifications.
- **C-07 (Cached Reference-K Oracle by Default)**: Default differential checks (Tier 0, `<100 ms`) read frozen Reference-K snapshots and permanent content-addressed caches; live Reference-K runs only on explicit `--oracle=ref-k-live` sign-off with no TTL expiry.
- **C-08 (Clean Domain Naming)**: Never name crates, folders, modules, types, functions, fields, flags, or tests after cryptic ticket numbers or internal codename labels. Every identifier must be plain, idiomatic, domain-descriptive Rust.

## Workspace Guardrails

1. **Lints**: Every crate inherits `[lints] workspace = true`; pure crates use `#![forbid(unsafe_code)]`.
2. **Soundness & Concurrency**: Ban unpinned raw-pointer map keys, `MutexGuard` held across compilation or I/O, and per-call OS thread spawns; spawn child processes with `.process_group(0)` and a kill-pgid `Drop` guard.
3. **Memory & Serialization**: Ban recursive `#[serde(tag/flatten/untagged)]` on IR types and two-pass JSON header sniffing; use `&mut dyn FnMut` for recursive AST walkers; use atomic tempfile + rename for persistent writes; every error wrapper implements `Error::source`.
4. **Build & Tests**: Keep integration tests modular and fast; zero `build.rs` filesystem crawls or subprocesses; concise API docstrings only (no prose comment walls).
5. **Naming & Quarantine Hygiene**: Enforce C-06 and C-08 across all L0–L5 core crates via automated workspace tests; no L0–L5 core crate may depend on `kayo-kore-corpus`, reference KORE-in-K corpus identifiers or internal codenames, or hardcode machine-local filesystem paths.
