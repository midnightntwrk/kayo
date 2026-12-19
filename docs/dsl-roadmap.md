# `kayo-lang` Delivery Roadmap & Status

This roadmap tracks the implementation and verification of `kayo-lang` as specified in [dsl-design.md](dsl-design.md).

## Completed Milestones

### Self-Hosted `kayo-lang` Specification & Hill-Climbed Corpus *(Shipped)*
- [The seven-module surface specification](../semantics/kayo-lang/spec/kayo.toml) defines the LR(1) grammar, static checker and evaluator.
- [The corpus](../semantics/kayo-lang/corpus/) pins both successful results and refusals. Single files exercise evaluation and static checking. Module graphs exercise import and visibility rules.
- Unified verification and reporting via `kayo hillclimb <dir>` (`--next`, `--gate`, `--html`, `--serve`), content-hashed sign-offs via `kayo review <dir>`, and single-compile batch differential comparison via `kayo dsl compare`.
- Compiler & architecture hardening: single-compile batch `[spec]` execution in `run_kayo_flow`, preserved `: Type` annotations on `Expr::Let` / `ComposeStmt::Let`, `PartialInferred` `Result` branch unification in `TypeCtx`, and modular decomposition of `parser/`, `core_eval/`, `compose/`, and `audit/`.

### Stage 1 & Compiler — Unified `kayo-lang` Frontend & Four Sibling Backends *(Shipped)*
- **Unified `kayo_dsl::lang` Frontend**: (`token`, `parser/`, `check`, `compose/`, `core_ir`, `project`), with strict separation of World 1 (semantics + deterministic BLAKE3 digest) and World 2 (`query`, `test`).
- **Four Sibling Backends (`CoreEval == Native == Symbolic == Lean`)**:
  - **CoreEval** (`core_eval/`): Direct Core-IR reference interpreter with checked fixed-width arithmetic, `extern hook` Wasm Component dispatch, `query` streaming, and `mapping`/`grammar` execution.
  - **NativeLayer** (`backend/native/`): Zero-interpreter Rust/WASM AOT codegen emitting stateful `step(&mut state, &hooks)` machines, session-typed `states { ... }` coroutine APIs, `O(1)` streaming queries, and composable Wasm Components (`kayo dsl build-component`, `kayo dsl compose-components`).
  - **SymbolicLayer** (`backend/symbolic/`): Standard KORE lowering executed natively by `kayo-symbolic`, keeping source laws separate from executable simplification rules and supporting live Wasm Component hook dispatch (`wasmtime 51` + WIT + `pulley32` on `wasm32-unknown-unknown`).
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

### Stages 3–5 — Kayo 2.0 Core, Stratified Parsing, 5-Leg Core IR Oracle & Proof Bridge *(Shipped)*
- **Kayo 2.0 Language Core & Stratified Parsing (Waves 1–3)**: N-ary tuples `(A, B, C, ...)` and real `pub` visibility; unified hierarchical `machine` + one-shot `effect`s (retiring imperative `compose` / `ComposeStmt`); `Pool<M>` + `terminal` auto-pruning; `linear`/`affine` struct checking + `discard(x)`; `|>` pipe + Futhark-style SOACs; unified bidirectional `grammar : Source <-> Ast` with Tier A Context-Aware `LR(1)`, lossless `Cst<T>`/`Span` + `*_unparse`, Tier B World-1 scanner `machine`s, Tier C data-dependent guards/parameterized nonterminals/`Bytes` framing, and per-production grammar coverage in `kayo hillclimb`.
- **Exact `Int = ℤ`, Sealed Span-Free `CoreProgram` IR & 5 Canonical Legs**: Exact mathematical `Int = ℤ` (`kayo-native-rt`), homogeneous `Map`/`Set`, sealed structurally verified span-free `CoreProgram` with per-declaration `fresh_counter = 0` as the sole backend boundary, `kayo core dump`, and the independent pure-core oracle (`semantics/kayo-lang-ir/`) verified across all 5 legs (`CoreEval == NativeLayer == SymbolicLayer == KoreLean == LeanLayer`).
- **Stage 3 Proof Bridge (`lean/kayo-bridge/`) & `lean/kayo-plausible/`**: Connects `LeanLayer` to `KoreLean.Bridge.Presentation` without leaking `KoreLean` into user proof packages under `semantics/`, plus zero-dependency randomized pre-proof falsification.
- **Compiler-Owned Diagnostics (`kayo explain`) & Hillclimb 2.0**: Canonical `KY####` refusal registry cross-checked against `refusal-matrix.toml`, multi-module `modules-check`, seeded differential fuzzing, and exact coverage, mutation, and obligation counts with `kayo hillclimb --next` listing remaining gaps.

### Stage 6 — Declarative specification checks and Lean proofs *(Shipped)*

The [nine assertion families](dsl-design.md#specification-assertions-in-hillclimbtoml) cover `determinism`, `progress`, `totality`, `step_complexity`, `codec_policy`, `allowed_effects`, `bounds`, proof verification (`lean_proofs` and `laws`) and `noninterference` with `secret_tapes`.
Each failed requirement has its own evidence in the gate report.

| Live gate | Required evidence |
| --- | --- |
| `kayo hillclimb semantics/kayo-lang --gate` | LR(1), AST and lossless CST roundtrips per positive source file, no external effects, verified Lean proofs and full compiler diagnostic coverage. |
| `kayo hillclimb semantics/kayo-lang-ir --gate` | LR(1), roundtrips, no external effects, verified Lean proofs, all laws proved and pinned Core IR outcomes on all five canonical legs. |

The corpus includes negative initial recursion measures, fixed-width overflow, exact integer arithmetic, resource transfers and module visibility.
Pure inputs have matching serialized Core IR cases.
The compiler tests retain checks on internal representations, prover behavior and backend emission.

Shared libraries live in [lean/](../lean/).
The [surface](../semantics/kayo-lang/lean/), [Core IR](../semantics/kayo-lang-ir/lean/) and [MiniK](../semantics/k-in-kayo/lean/) packages own their generated declarations, proofs and freezes under `semantics/<spec>/lean/`.
Lean 4.37.0 checks [generated codec and preservation theorems](dsl-design.md#generated-lean-statements) including `*_encode_decode_canonical`, `*_decode_encode_roundtrip`, `*_readonly_step` and `*_readonly_star`.
Refinement declarations specialize the shared `KayoRefinement` simulation obligation.
User proofs have no `KoreLean` imports.

### Content-Addressable Kayo & Formatter (`CA-01..CA-36`, `kayo fmt`) *(Shipped)*
- **Stratified Canonical Hashing & `kayo fmt`**: Exhaustive `CanonSink` (`#[deny(clippy::wildcard_enum_match_arm)]`, `Span: !CanonEncode`), `canon_surface` powering self-checking `kayo fmt [--check]` (applied across all 11 spec `.kayo` files and `MUTATIONS.toml`, excluding `driver = "source"` corpora), nominal alpha-invariant Tarjan-SCC `DefDigest { interface, semantic, transitive }`, order-independent World-1 project digest, and sidecar `manifest.json` + write-if-changed emission (stripping `kayoDigest` and embedded digests from emitted KORE, Cargo, and Lake outputs).
- **Witness-Backed `ArtifactCache`, `kayo-check` CAS Overhaul & Manifest Strictness**: `wasm32`-clean `ArtifactCache` trait + `ToolchainId` backed by $O(1)$ content-addressed `kayo-check` blobs with ref-table GC roots and RAII eviction leases; typed `hillclimb.toml` / `MUTATIONS.toml` validation (`deny_unknown_fields`).
- **Dependency Cones, Spec-EMI, Fast Mutation Re-Verification, `REVIEW.toml` v2 & Semantic Bisection**: `CaseDepSet` (including negative machine-rule dependencies) verified by Spec-EMI dead-branch checks; conic mutation filtering + 1-eval `MutantKillWitness` re-verification with deterministic non-`wall_ms` killer ordering; `REVIEW.toml` v2 (`outcome_blake3` + `semantic_blake3` + orphan detection + atomic save); 1-shot in-memory `ddmin` semantic bisection (`audit::bisect`); and `TransformAuditSummary` in audit/HTML reports.
- **Hardened Z3 Prover & Z3 CAS**: `z3_version()`, `smt.random_seed 0`, deterministic `rlimit`, `LawProofStatus::ToolError`, premises-only vacuity refusal, `core_eval` model replay, and Z3 CAS caching strictly `Proved` and replayed `Refuted` verdicts.
- **Modular Lean Incrementalism & $O(1)$ Bridge Trace Proofs**: Owner-split `Spec/<Module>.lean` types, per-root Kosaraju freeze closures with CAS-backed `LeanFreezeReceipt` skip keys in `kayo lean freeze-check`, and generic $O(1)$ `KayoBridge.Trace.replayTrace_steps` replacing $O(n)$ `Fin.cases` scripts.

### Lossless CST Spine, CST-Native `kayo fmt`, Co-Located `format { ... }`, 5-Axis Completeness, `kayo lsp` & `kayo diff` *(Shipped)*
- **Unified Lossless Green/Red `SyntaxTree` (`syntax_tree.rs`) & Resilient Parsers**: Shared immutable Green/Red CST with Roslyn/Biome trivia ownership (trailing trivia up to & including the first `\n`, leading trivia after `\n`, dangling comments on closing delimiters), single-lex resilient parsing for `kayo-lang` (`parser/cst.rs`, removing `pending_gt` via adjacent `Gt`+`Gt` composition), and production-tagged context-aware CPCT+ error recovery over `(lr_state, byte_offset)` pairs for every user-defined `CoreGrammar` (`cst.rs::parse_grammar_cst_resilient`).
- **CST-Native `zig fmt`-Style `kayo fmt`, Escape Hatch, Cleanups & CAS `--check` (`FMT-3`–`FMT-8`)**: $O(N)$ single-pass steerable formatter preserving raw token slices (`0xFF`, `|>`, bigint literals, parens), non-destructive multi-line steering (`has_trailing_comma || has_newline || has_line_comment`, zero `max_width` reflow solver), multi-line `Block` trailing-comma normalization (`struct`/`enum`/`tapes`/`states`/`tokens`/`mapping`/`match`), `// kayo-fmt: off` / `// kayo-fmt: on` verbatim escape hatch, resilient format-on-broken-file (`SyntaxKind::Error` verbatim passthrough) + LSP `textDocument/rangeFormatting`, 5-part CST oracle with $O(1)$ clean-file fast path, CAS-accelerated $O(1)$ `kayo fmt --check` keyed on `(raw_blake3, fmt_policy_blake3)`, opt-in compiler-verified `--expand-smashed` and `--sort-imports` cleanups gated on `world1_digest` invariance, structural `smashed-line` lint (0 lints across `semantics/kayo-lang/spec/`), format-aware `kayo review` (`CaseReviewStatus::FormattingOnly` + `kayo review approve --format-only`), cached `hillclimb.toml` exclusions, parallel CLI + `--staged`/`--changed`/`--spec`, and whitespace-insensitive token-sequence matching in `MUTATIONS.toml`.
- **Co-Located World-2 `format { ... }` Inside `grammar` & Differential CST Parity (`FMT-1`, `FMT-9`)**: Topiary-inspired 5-primitive declarative layout algebra (`tight`/`tight_before`/`tight_after`/`tight_around`/`space_before`/`space_after`, paired `tight_inside`/`space_inside`, `line`/`blank_line`/`group`, `block`/`inline`/`indent <Ctor.field>`, `steerable(no_trailing_sep)`/`verbatim`, plus `in Ctor { ... }` scoped overrides) co-located inside `grammar G: Lex <-> Ast`, statically validated against grammar targets and strictly excluded from World-1 `canon_core_grammar` / `world1_digest` (hashed separately via `fmt_policy_blake3`). Empirically validated across three maximally different grammars: self-hosted `semantics/kayo-lang/spec/syntax.kayo` (matching `kayo fmt` byte-for-byte with native `FMT-9` differential CST parity in `hillclimb`), KORE (`axiom{R}(...) [attrs]`), and brace-free ML (`let ... in`, `if ... then ... else`).
- **Generic 5-Axis `kayo hillclimb` `fmt` Completeness (`FMT-2`)**: Native `[[projection]] kind = "fmt"` supporting both `oracle = "kayo-dsl-fmt"` and any user-DSL `grammar = "<Name>"`, `PropertyRelation::FixedPoint`, `[hillclimb] require_fmt = true` + `require_fmt_completeness = true` enforcing 100% dirty-to-clean construct/production coverage, 100% `FmtSlot`/`format` directive coverage, 100% `FmtTokenPair`/`LR(1)` terminal-pair spacing coverage, two-sided lint coverage (positive trigger + negative anti-false-positive exemption), 100% formatter mutation killing (`FmtMutantKind::ALL` / `GenericFmtMutantKind::ALL`), and full-corpus seeded whitespace + blank-line + comment-injection perturbation fuzzing across every `[spec]` and valid corpus file.
- **Decoupled `kayo lsp`, `kayo inspect` & `kayo diff`**: Shared `wasm32`-clean `lang::ide` (`WorkspaceEngine` + `GenericDslEngine`) backed by `DefDigest{I,S,T}` + `reverse_cone` early cutoff (zero `salsa`), powering `kayo lsp --stdio [--spec <spec>]` (diagnostics, hover + Z3 CAS proof overlays, goto-def, document symbols, resilient formatting & `rangeFormatting`, `kayo/blastRadius`), `kayo inspect` (1-shot structured CLI/JSON queries for humans & AI agents), and `kayo diff` (semantic declaration diff over files or `--git <rev>`).

## Future / Unreviewed Candidates *(Pending Separate Review)*
- **Nominal `newtype` / Tuple Structs (`CA-37`)**: First-class nominal `newtype` (or `StructKind::Tuple`) distinctions in `kayo-lang` so domain wrappers remain distinct in types and `DefDigest`s without boilerplate single-field structs.
- **Self-Hosted Canonical Hashing (`hash.kayo`)**: Self-hosted canonical digest parity spec in `semantics/kayo-lang/spec/`.
- **Remaining Generic Language Workbench Tools** (catalogued in `draft-personal/dsl-rethink/kayo-workbench-product-pitch.html`): caret/SARIF diagnostics polish, `kayo agent-pack`, `kayo package`, `kayo fuzz`, `kayo debug` / Turing-machine visualizer.
- **Unifying `semantics/kore/` onto `kayo hillclimb`**: Expose `kayo-kore-corpus` checks as a `driver = "kore"` backend inside `kayo hillclimb` while keeping `semantics/kore/` frozen as the Stage-1 oracle.
- **Refined Newtypes & Full `.k` Surface Parser**: `type NonZeroU64 = { x: U64 | x != 0 }` and raw `.k` surface syntax parsing in `semantics/k-in-kayo/`.
