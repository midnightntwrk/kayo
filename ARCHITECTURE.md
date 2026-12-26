# Kayo Architecture

Kayo ("Knocking Out Obligations") is a Rust and Lean 4 engine for executable semantics, differential checking, mutation testing, coverage, symbolic verification, and proof-carrying certification.

## Macro Architecture & Intentional Tracks

Kayo combines a verified `kayo-lang` (`.kayo`) compiler and verification platform with two active migration tracks:

1. **5-Leg Differential Execution & SMT Verification**:
   Every `.kayo` specification lowers through a sealed Core-IR into five differentially checked execution legs plus Z3 SMT discharge:
   - `CoreEval` (`kayo-lang-eval`): Direct Core-IR reference interpreter with checked fixed-width arithmetic, `kayo-budget` host protection, time-travel checkpoint sessions, crash-DST refinement checking, and live WebAssembly Component `extern hook` dispatch.
   - `Native` (`kayo-lang-verify` + `kayo-native-rt`): Zero-interpreter `#![no_std]` Rust/WASM AOT codegen emitting stateful machines, `O(1)` streaming `query` evaluators, and composable WebAssembly Components (`wasmtime 51`, Cranelift + `pulley32`).
   - `Symbolic` (`kayo-lang-kore` + `kayo-symbolic`): Standard Reference-K 7.1.337 KORE lowering executed natively by `kayo-symbolic` with `[simplification]` axioms and live Wasm hooks.
   - `Lean` (`kayo-lang-verify` `LeanLayer`): Deterministic, zero-`sorry`, zero-`axiom`, zero-`native_decide` Lean 4 extraction emitting `step?`, inductive `Step`, `step_sound`, `mapping <->` roundtrip proofs, `#[decreases]` termination, and inline selected equations.
   - `KORE-in-Lean` (`kore-in-lean/`): Certified Lean 4.37.0 model-theoretic KORE evaluator (`kore-lean`) with proof-carrying replay and P3 model checking.
   - **Z3 SMT (`kayo-smt-ir` + `kayo-lang-verify`)**: Deterministic `:rlimit`-bounded discharge of pure `law`s, 1-step inductive `M::steps` invariants, rule guard disjointness, and static checked-arithmetic overflow bounds.
2. **Self-Hosting & Legacy-K Replacement Track (`semantics/kore-in-kayo/` -> `semantics/k-in-kayo/`)**:
   - Stage-1 KORE-in-K (`semantics/kore/`) and its Rust K-frontend crates (`kayo-k-frontend`, `kayo-check`, `kayo-verify-kore`, `kayo-kore-corpus`) are quarantined behind the opt-in `legacy-kore-k` feature on `kayo-cli`.
   - `semantics/kore-in-kayo/` replaces KORE-in-K directly in `.kayo` with Lean equivalence proofs against `kore-in-lean/`.
   - `semantics/k-in-kayo/` is the downstream replacement track for `kayo-k-frontend`, alongside self-hosted `semantics/kayo-lang/` and `semantics/kayo-lang-ir/`.
3. **Tooling V2**:
   - Spec-driven language servers (`LSP`, `MCP`, `DAP`) backed by embedded virtual contracts (`semantics/kayo-ide/`, `semantics/kayo-dap/`), Wasm Component sandboxing (`ide_wasm`), and time-travel trace replay/fork (`ktrc`).
   - TextMate, Tree-sitter, WIT, VS Code, and Neovim bundle generation from any `grammar` block.
   - Content-addressed v2 trust/refinement auditing and Lean proof certification (`kayo certify`).

## Lean 4 Packages (Decoupled Lake Workspaces)

Lean 4 packages live outside Cargo with zero build-script coupling and pin Lean 4.37.0 (`autoImplicit = false`):

| Package | Path | Role |
|---|---|---|
| `kore-in-lean` | `kore-in-lean/` | Model-theoretic KORE specification (`KoreLean.Logic`), verified builtins, certified evaluator (`kore-lean`), and P3 model checker anchored to `semantics/kore/` |
| `kayo-prelude` | `lean/kayo-prelude/` | Shared Lean 4 runtime (`KayoPrelude`, `KayoPrelude.V2`) for extracted `kayo-lang` specifications and v2 refinement combinators |
| `kayo-bridge` | `lean/kayo-bridge/` | Unified proof bridge (`KayoBridge`, `KayoBridgeCertificates`) connecting `LeanLayer` extracted specifications and `kayo-lang-ir` to `KoreLean.Logic` |
| `kayo-plausible` | `lean/kayo-plausible/` | Executable Lean 4 property and obligation falsification (`KayoPlausible`, `kayo-plausible-check`) |
| `kayo-v2-showcase` | `lean/kayo-v2-showcase/` | End-to-end v2 gate and refinement showcase package |
| Self-hosted spec proofs | `semantics/*/lean/` | Generated Lean specs + hand-written proof libraries (`kayo-lang`, `kayo-lang-ir`, `kore-in-kayo`, `kayo-regex`, `kayo-varint`, `k-in-kayo`) using inline selected equations |

## Strict Acyclic Workspace DAG (26 Crates, Depths D0–D8)

Retired crates `kayo-bundle`, `kayo-browser`, and `kayo-flow-adapters` have been removed.
`kayo-cas-core` has been slimmed to BLAKE3 CAS and filesystem primitives (no `sha2` or v2 transparency log).
Both `kayo-dsl` and `kayo-symbolic` compile cleanly on `wasm32-unknown-unknown`.

| Depth | Crate | Workspace Dependencies | Role |
|---:|---|---|---|
| D0 | `kayo-budget` | *(leaf)* | Normative cross-leg limits (`NormativeLimits`) and leg-local host resource budgets (`HostBudgetLimits`, `Budget`, `DepthGuard`, `BytesReservation`) |
| D0 | `kayo-hooks` | *(leaf)* | Single-source `HookId` + `HookDescriptor` table, domain math (`FloatFormat`, `SmallInt`), optional capped-pool `wasmtime 51` guest hooks and WIT validation |
| D0 | `kayo-k-prelude` | *(leaf, opt-in)* | Opt-in embedded Reference-K 7.1.337 standard prelude files (NCSA-licensed), enabled only via `embedded-k-prelude` |
| D0 | `kayo-native-rt` | *(leaf)* | `#![no_std]` runtime (`KayoInt`, `KayoF32`, `KayoF64`, `KayoU256`) linked by emitted native and Wasm specifications |
| D0 | `kayo-par` | *(leaf)* | Shared worker thread pool with enlarged stacks (`with_worker_stack`) |
| D0 | `kayo-process` | *(leaf)* | Single audited subprocess runner (`ProcessSpec` with `.process_group(0)` and kill-pgid `Drop` guard), `env_config`, and external tool resolution (`rustc`, `z3`, `lean`) |
| D0 | `kayo-telemetry` | *(leaf)* | Structured telemetry sink traits |
| D0 | `kayo-verify` | *(leaf)* | Shared obligation, verdict, and report verification types |
| D0 | `kayo-external-tests` | *(dev-only leaf)* | Held-out external specification conformance suite (no production crate may depend on it) |
| D1 | `kayo-cas-core` | *(opt)* `kayo-par` | Unified `CacheRoot` (`KAYO_CACHE_DIR` / `XDG_CACHE_HOME` / `HOME`), fail-closed `atomic_replace`, `FileStat` executable fingerprinting, and optional locked BLAKE3 `CasStore` |
| D2 | `kayo-kore` | `kayo-cas-core` | Interned KORE AST, streaming lexer, compact printer, BLAKE3 canonical digest, iterative `Pattern::drop`, KORE-to-KAST bridge |
| D2 | `kayo-lang-core` | `kayo-budget`, `kayo-cas-core`, `kayo-native-rt`, `kayo-par` | `kayo-lang` lexer/parser, typechecker, elaborator, sealed Core-IR, CST, canonical refusal registry, `kayo.toml` / `kayo.lock`, pure stdlib, embedded `kayo-ide` and `kayo-dap` contracts |
| D3 | `kayo-k-frontend` | `kayo-cas-core`, `kayo-hooks`, `kayo-kore`, `kayo-par`, `kayo-telemetry`, *(opt)* `kayo-k-prelude` | Stage-1 K-language frontend (quarantined behind `legacy-kore-k` on `kayo-cli`; tracked for replacement by `semantics/k-in-kayo/`) |
| D3 | `kayo-kore-transforms` | `kayo-kore` | KORE equivalence and normalization transforms |
| D3 | `kayo-lang-fmt` | `kayo-lang-core`, `kayo-par` | Trivia-preserving `kayo-lang` formatter |
| D3 | `kayo-lang-kore` | `kayo-budget`, `kayo-kore`, `kayo-lang-core`, `kayo-native-rt`, `kayo-par` | Core-IR to standard KORE lowering (`SymbolicLayer`) |
| D3 | `kayo-smt-ir` | `kayo-lang-core`, `kayo-native-rt` | Typed SMT-LIB2 IR and lowering for Z3 verification |
| D3 | `kayo-symbolic` | `kayo-hooks`, `kayo-kore`, `kayo-telemetry`, *(non-wasm32)* `kayo-process` | Strictly-symbolic KORE execution engine, matching, simplification, Z3 bridge (`wasm32-unknown-unknown` compatible) |
| D4 | `kayo-check` | `kayo-cas-core`, `kayo-hooks`, `kayo-k-frontend`, `kayo-kore`, `kayo-par`, `kayo-process`, `kayo-symbolic`, `kayo-telemetry`, `kayo-verify` | Stage-1 obligation/mutation/comparison/coverage engine (quarantined behind `legacy-kore-k` on `kayo-cli`) |
| D4 | `kayo-lang-eval` | `kayo-budget`, `kayo-cas-core`, `kayo-hooks`, `kayo-lang-core`, `kayo-lang-fmt`, `kayo-native-rt`, `kayo-par` | `CoreEval` reference interpreter with `Budget` enforcement, checkpoint/TTD sessions, crash-DST refinement checker, property reducer, and IDE semantic contracts/provider |
| D5 | `kayo-lang-verify` | `kayo-budget`, `kayo-cas-core`, `kayo-hooks`, `kayo-kore`, `kayo-lang-core`, `kayo-lang-eval`, `kayo-lang-fmt`, `kayo-lang-kore`, `kayo-native-rt`, `kayo-par`, `kayo-process`, `kayo-smt-ir`, `kayo-symbolic`, `kayo-telemetry`, `kayo-verify` | `NativeLayer`, `LeanLayer`, `SymbolicLayer` drivers, Z3 `prove`, 5-leg `compare`, `hillclimb`, Wasm Component IDE provider (`ide_wasm`), trace engine, and Lean/v2 trust auditing |
| D5 | `kayo-verify-kore` | `kayo-check`, `kayo-k-frontend`, `kayo-kore`, `kayo-verify` | Stage-1 KORE corpus verification drivers (quarantined behind `legacy-kore-k` on `kayo-cli`) |
| D6 | `kayo-kore-corpus` | `kayo-cas-core`, `kayo-check`, `kayo-k-frontend`, `kayo-kore`, `kayo-kore-transforms`, `kayo-telemetry`, `kayo-verify-kore` | Stage-1 KORE-in-K corpus tooling (quarantined behind `legacy-kore-k` on `kayo-cli`; no core crate may depend on it) |
| D6 | `kayo-lang-flow` | `kayo-cas-core`, `kayo-hooks`, `kayo-lang-core`, `kayo-lang-eval`, `kayo-lang-fmt`, `kayo-lang-verify`, `kayo-par`, `kayo-process`, `kayo-smt-ir`, `kayo-symbolic`, `kayo-verify` | `FLOW.toml` / `hillclimb.toml` orchestration, audit reports (JSON/HTML), review ledger, and IDE hillclimb |
| D7 | `kayo-dsl` | `kayo-lang-flow` | Public SDK facade re-exporting `kayo-lang-flow` (`wasm32-unknown-unknown` compatible) |
| D8 | `kayo-cli` | `kayo-cas-core`, `kayo-dsl`, `kayo-hooks`, `kayo-kore`, `kayo-lang-verify`, `kayo-par`, `kayo-process`, `kayo-symbolic`, `kayo-telemetry`; *(opt `legacy-kore-k`)* `kayo-check`, `kayo-k-frontend`, `kayo-kore-corpus`, `kayo-verify-kore` | Unified `clap` CLI (`check`, `run`, `prove`, `hillclimb`, `fuzz`, `build`, `fmt`, `diff`, `inspect`, `serve`, `certify`, `kore`, `cache`) |

## Unified Per-User Cache Layout (`CacheRoot`)

Every persistent per-user cache resolves through `kayo_cas_core::fs::CacheRoot`:

1. `$KAYO_CACHE_DIR` when set to an absolute path.
2. Else `$XDG_CACHE_HOME/kayo` when `XDG_CACHE_HOME` is an absolute path.
3. Else `$HOME/.cache/kayo` when `HOME` is an absolute path.
4. Never a working-directory-relative path or predictable shared `/tmp/kayo-*` path; callers without a resolved user root fail closed or create an exclusive `0700` `tempfile::TempDir`.

Fixed subdirectories beneath `CacheRoot`:
`cas`, `build`, `native-runners`, `fmt-clean`, `obligations`, `lean-compare`, and `ide-wasm`.

## Standing Constraints

- **C-01 (Strictly Symbolic Backend)**: `kayo-symbolic` stays strictly symbolic-execution-focused; concrete speed belongs to `CoreEval`, `NativeLayer`, `LeanLayer`, and `kore-in-lean`.
- **C-02 (Decoupled Lean Packages)**: Lean 4 packages (`kore-in-lean/`, `lean/*`, `semantics/*/lean/`) remain standalone Lake packages with zero Cargo build coupling.
- **C-03 (Reference-K 7.1.337 & Standard KORE Compatibility)**: `kore.k` and `kore-syntax.k` remain valid standard K 7.1.337 with symbol-signature parity; emitted standard `definition.kore` remains valid standard KORE.
- **C-04 (First-Principles Correctness)**: Semantic choices must be justified from first principles; never parse, print, compare, normalize, or interpret K or KORE in Python, regex, or shell text tools.
- **C-05 (Native Symbolic Engine)**: `kayo-symbolic` executes KORE directly via its native Rust symbolic engine with zero external interpreter dependencies in the default path.
- **C-06 (Anti-Overfitting)**: Keep core crates free of corpus-specific assumptions and validate against held-out external language specifications (`kayo-external-tests`).
- **C-07 (Cached Reference-K Oracle by Default)**: Default Stage-1 differential checks (Tier 0, `<100 ms`) read frozen Reference-K snapshots and content-addressed caches; live Reference-K runs only on explicit opt-in with no TTL expiry.
- **C-08 (Clean Domain Naming)**: Never name crates, folders, modules, types, functions, fields, flags, or tests after cryptic ticket numbers or internal codenames.

## Workspace Guardrails

1. **Lints**: Every crate inherits `[lints] workspace = true`; pure crates enforce `#![forbid(unsafe_code)]`.
2. **Soundness & Concurrency**: Ban unpinned raw-pointer map keys, `MutexGuard` held across compilation or I/O, and per-call OS thread spawns (e.g. `ide_wasm` uses a single lazy shared epoch watcher thread); spawn child processes exclusively via `kayo-process` with `.process_group(0)` and a kill-pgid `Drop` guard.
3. **Memory & Serialization**: Ban recursive `#[serde(tag/flatten/untagged)]` on IR types and two-pass JSON header sniffing; use `&mut dyn FnMut` for recursive AST walkers; use `kayo_cas_core::fs::atomic_replace` for persistent writes; every error wrapper must implement `Error::source`.
4. **Build & Tests**: Keep integration tests modular and fast; zero `build.rs` filesystem crawls or subprocesses; concise API docstrings only.
5. **Naming & Quarantine Hygiene**: Enforce C-06 and C-08 across all core crates via automated workspace tests; no core crate may depend on `kayo-kore-corpus`, reference KORE-in-K corpus identifiers or internal codenames, or hardcode machine-local filesystem paths.
