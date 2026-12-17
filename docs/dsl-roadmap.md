# `kayo-lang` Delivery Roadmap & Status

This roadmap tracks the implementation and verification of `kayo-lang` as specified in [dsl-design.md](dsl-design.md).

## Completed Milestones

### Self-Hosted `kayo-lang` Specification & Hill-Climbed Corpus *(Shipped)*
- [semantics/kayo-lang/spec/](../semantics/kayo-lang/spec/kayo.toml) (`ast.kayo`, `syntax.kayo`, `helpers.kayo`, `check.kayo`, `eval_base.kayo`, `eval.kayo`, `main.kayo`): full `LR(1)`-unambiguous metacircular `KayoLang` grammar (360 rules, 0 conflicts, parses all 101 corpus files + all 7 of its own spec files), static checker (all 38 refusal codes), and operational evaluator matching `crates/kayo-dsl` 101/101 across all 5 subjects (`core-eval`, `native`, `symbolic`, `lean` 4.37.0, `tooling`), with 99.3% dynamic spec coverage (284/286) and full 4-backend self-hosted bootstrap (`NativeLayer` 101/101 in 377 ms, validated 4.1 MB `SymbolicLayer` KORE, zero-`sorry` `LeanLayer` `Spec.lean` type-checked live by Lean 4.37.0).
- [semantics/kayo-lang/corpus/](../semantics/kayo-lang/corpus) (101 positive + negative refusal `.kayo` cases covering every construct), `hillclimb.toml` (spec-driven `driver = "source"`, `oracle = "kayo-dsl"`, `grammar_class = "lr1"`, 51/51 obligations), and `MUTATIONS.toml` (47/47 spec misunderstandings killed).
- Unified verification and reporting via `kayo hillclimb <dir>` (`--next`, `--gate`, `--html`, `--serve`), content-hashed sign-offs via `kayo review <dir>`, and single-compile batch differential comparison via `kayo dsl compare`.
- Compiler & architecture hardening: single-compile batch `[spec]` execution in `run_kayo_flow`, preserved `: Type` annotations on `Expr::Let` / `ComposeStmt::Let`, `PartialInferred` `Result` branch unification in `TypeCtx`, and modular decomposition of `parser/`, `core_eval/`, `compose/`, and `audit/`.

### Stage 1 & Compiler — Unified `kayo-lang` Frontend & Four Sibling Backends *(Shipped)*
- **Unified `kayo_dsl::lang` Frontend**: (`token`, `parser/`, `check`, `compose/`, `core_ir`, `project`), with strict separation of World 1 (semantics + deterministic BLAKE3 digest) and World 2 (`query`, `test`).
- **Four Sibling Backends (`CoreEval == Native == Symbolic == Lean`)**:
  - **CoreEval** (`core_eval/`): Direct Core-IR reference interpreter with checked fixed-width arithmetic, `extern hook` Wasm Component dispatch, `query` streaming, and `mapping`/`grammar` execution.
  - **NativeLayer** (`backend/native/`): Zero-interpreter Rust/WASM AOT codegen emitting stateful `step(&mut state, &hooks)` machines, session-typed `states { ... }` coroutine APIs, `O(1)` streaming queries, and composable Wasm Components (`kayo dsl build-component`, `kayo dsl compose-components`).
  - **SymbolicLayer** (`backend/symbolic/`): Standard KORE lowering executed natively by `kayo-symbolic`, emitting `[simplification]` axioms for terminating orientable pure `law`s and supporting live Wasm Component hook dispatch (`wasmtime 51` + WIT + `pulley32` on `wasm32-unknown-unknown`).
  - **LeanLayer** (`backend/lean/`): Deterministic, zero-`sorry`, zero-`axiom`, zero-`native_decide` Lean 4.37.0 extraction emitting computable `step?`, inductive `Step`, `step_sound`, `mapping <->` roundtrip theorems, `#[decreases]` termination proofs, and `law` obligations verified live by `lean`.
- **Generic Language Tooling (`ToolingLayer`, `kayo dsl editor-bundle`)**: Any language with a `tokens`/`grammar` block generates TextMate (`.tmLanguage.json`), Tree-sitter (`grammar.js` + `queries/highlights.scm`), lossless `unparse` tables, WIT packages (`kayo dsl wit`), and ready-to-install VS Code (`vscode/<lang>/`) + Neovim (`nvim/<lang>/`) extension bundles. (Checked-in `.kayo` extension in [editors/vscode/kayo-lang/](../editors/vscode/kayo-lang).)
- **Live Z3 SMT Verification (`kayo dsl prove`)**:
  - Discharges pure equational `law` obligations over fixed-width/unbounded integers, booleans, constants, and helper functions (`Proved` on `unsat`, `Refuted` with concrete Z3 counterexample on `sat`).
  - Discharges 1-step inductive machine laws (`forall [s1, s2] in M::steps. ...`) per rule across all rules of machine `M`, reporting the exact violating rule and counterexample state when refuted.
  - Discharges syntactically unresolved rule overlaps (`guard_a ∧ guard_b` `unsat` → `Disjoint`, `sat` → concrete witness state).
  - Performs static checked-arithmetic overflow/underflow verification under rule and function `requires` preconditions.
- **Unified `hillclimb.toml` Conformance, Reference Oracles & Mutation Hill-Climbing (`kayo hillclimb` & `kayo check`)**:
  - `.kayo` and `kayo.toml` projects run directly through `kayo hillclimb <dir> [--next] [--gate] [--html ...] [--serve]` and `kayo check <dir> [--mutations MUTATIONS.toml]`, with pure in-memory mutation patching across multi-file projects (legacy `FLOW.toml` manifests remain supported as fallback).
  - Built-in drivers for WebAssembly (`.wast`), Rust Stable-MIR, Ethereum EVM state tests, and generic JSONL subprocess oracles (`[oracle] kind = "command"` / `--oracle`).
- **Self-Hosting Prototypes (`semantics/k-in-kayo/` & `semantics/kayo-in-kayo/`)**:
  - [semantics/k-in-kayo/k-module-to-kore.kayo](../semantics/k-in-kayo/k-module-to-kore.kayo) compiles structured `KModule` ASTs to valid, executable Reference-K KORE verified across all 4 legs.
  - [semantics/kayo-in-kayo/kayo-in-kayo.kayo](../semantics/kayo-in-kayo/kayo-in-kayo.kayo) self-hosts a core `kayo-lang` evaluator and machine stepper across all 4 legs.
- **Browser / `wasm32-unknown-unknown` Support**: `kayo-dsl` + `kayo-hooks` + `kayo-symbolic` + `wasmtime 51` (`pulley32` + `custom-virtual-memory`) compiles cleanly for `--target wasm32-unknown-unknown` alongside `browser.rs`.

### Stage 2 — Certified KORE Foundation in Lean 4 (`kore-in-lean/`) *(Shipped)*
- Clean Lean 4.37.0 KORE semantics library (`KoreLean.Logic`), certified evaluator with proof-carrying replay (`Exec.verify` / `Rulings.Structural.replay`), and P3 model checker with zero `sorry`, zero `native_decide`, and zero custom axioms ([kore-in-lean/README.md](../kore-in-lean/README.md)).
- 100% differential parity across `semantics/kore/FLOW.toml` (2,847/2,847) and `LEGACY-FLOW.toml` (71/71) with full certificate replay.

## Remaining / Planned Work

- **Stage 3 — `kayo-dsl` ↔ `kore-in-lean/` Proof Bridge**: Connect `kayo-dsl`'s `SymbolicLayer` and `LeanLayer` (`Spec.lean`) directly to `KoreLean.Logic`'s `KoreLean.Bridge.Presentation` for machine-checked cross-leg soundness.
- **Full `.k` Surface Parser in `semantics/k-in-kayo/`**: Currently `k-module-to-kore.kayo` compiles structured `KModule` ASTs rather than parsing raw `.k` surface syntax end-to-end; `kayo-lang` itself is 100% self-hosted in `semantics/kayo-lang/spec/` with zero `.k` dependency.
- **Unifying `semantics/kore/` onto `kayo hillclimb`**: Expose `kayo-kore-corpus` checks as a `driver = "kore"` backend inside `kayo hillclimb` while keeping `semantics/kore/` frozen as the Stage-1 oracle.
- **Additive Multi-Machine `compose` & Refined Newtypes**: Desugaring reactive sync / clock schedules in `compose` and refined newtypes (`type NonZeroU64 = { x: U64 | x != 0 }`) onto Core-IR.
