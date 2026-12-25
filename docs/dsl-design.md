# `kayo-lang` Design Document

IMPORTANT: the following is fully AI-generated, and therefore should not be considered the design of kayo. It should be considered as just an artifacts random LLMs wrote to (or forgot to write/update) at various points which may or may not actually capture the language or design.

> **Naming:** **Kayo** is the verification/execution engine (`kayo-kore`, `kayo-symbolic`, `kayo-check`, `kayo-cli`). **`kayo-lang`** (`.kayo` files) is the standalone executable-specification language.

---

## 1. Purpose & Motivation

`kayo-lang` is an executable-specification language so **one source of truth** serves three sibling targets without rewriting a system across languages:

1. **Shippable Native / WASM Execution (`NativeLayer`)**: AOT-compiles directly to small, zero-interpreter, `#![no_std]`/WASM-ready Rust crates exposing stateful `step(&mut state, &hooks)` APIs and `O(1)`-memory streaming queries.
2. **Symbolic Verification & Hill-Climbing (`SymbolicLayer`)**: Lowers to standard KORE for automated symbolic execution, SMT verification, differential conformance, and corpus mutation testing (`kayo-symbolic` + `kayo-check`).
3. **Mechanized Proofs (`LeanLayer`)**: Emits deterministic, zero-`sorry` Lean 4 (`set_option autoImplicit false`) with composable tape-group lenses (`Has<Group>`), computable `step?`, inductive `Step`, `step_sound`, and codec roundtrip proofs.

### Failure Modes We Design Away From

1. **Host-Language Subset Trap**: Embedding a rewrite DSL in Rust proc-macros or a proof assistant leaks host internals and breaks extraction/tooling.
2. **Interpreter Shipping Tax**: Shipping a generic KORE interpreter + JSON/KAST serialization into native/WASM apps bloats payloads and adds runtime overhead.
3. **Imperative Mutation Slop**: Sequential `state.x = ...` mutation inside rules introduces hidden ordering and half-mutated failure bugs and destroys Matching Logic's local one-step auditability.
4. **Global `[owise]` / Priority Sprawl**: Global fallback rules have non-local negated preconditions (`¬rule_1 ∧ ... ∧ ¬rule_N`) that break composition and silently swallow guard typos.

### Golden Rules (6 Evaluation Axes for Every Language Feature)

Every language construct is judged against six axes; features that fail any axis are simplified or cut:
1. **`kayo hillclimb` & Mutation-Corpus**: Local, explicit syntax where real misunderstandings map cleanly to 1-line `MUTATIONS.toml` edits and diff cleanly via `kayo compare`.
2. **Lean 4 Extraction & Proof Reuse**: Lowers to total, zero-`sorry` Lean 4 (`structure`, computable `step?`, `Has<Sub>` lenses) where invariants proved on sub-machines lift into compositions.
3. **Native Rust, WASM & `WAC` Compatibility**: Compiles fused into `#![no_std]` Rust/WASM (zero internal Canonical ABI copy tax, parallelizable confluent loops) while plugging external polyglot Wasm Components at the boundary via `wac-graph` / WIT.
4. **Symbolic / Z3 / KORE Tractability**: Deterministic by default (no *N*! interleaving blowup), keeping linearity, guard disjointness, and reducer commutativity SMT-decidable.
5. **Static Safety (Fail Fast)**: Catches wrong-`state` calls, ignored `Option` returns, missing `Map` keys, implicit globals, and dropped/double-used `linear`/`affine` values at compile time.
6. **Minimal Surface & Nestability**: Small orthogonal toolkit where there is **one** state-machine construct (`machine`), one capability/handler abstraction (one-shot `effect`), and one bidirectional syntax/wire codec shape (`mapping` / `grammar` with `: Input <-> Output`), all nesting arbitrarily.

---

## 2. Core Design Invariants

1. **Pure, Simultaneous, Atomic `before => after` Rules**: State transitions match and rewrite named `tapes` atomically. Imperative mutation is banned.
2. **Textbook Three-Tape Separation**:
   - **`readonly` input tapes**: immutable per-run inputs (e.g. fork schedule, block header, MIR program table) — readable by any rule, statically forbidden from `=>`.
   - **Read-write work `tapes`**: mutable architectural state updated atomically by rules (with untouched tapes framed automatically).
   - **`emits E` write-only output tape**: append-only, fire-and-forget semantic event log (Solidity-style `emit`) never read back by rules, enabling `O(1)` streaming downstream.
   - **Consolidated `states { ... }` typestate (optional)**: when a machine declares explicit modes (`Running`, `WaitingJoypad { dst_reg: Reg }`, `Halted`), every rule must specify its `From -> To` transition, eliminating forgotten `halted: false` frame wildcards and generating a session-typed coroutine API for Rust/WASM hosts.
3. **`fn` Is Pure, First-Order, and Total by Default**: Exhaustive `match`, safe `Option`/`Result` builtins, opt-in `partial fn` for general recursion, and an optional `#[decreases(expr)]` measure attribute for non-structurally recursive total functions (lowering to Lean's `termination_by` / `WellFoundedRelation`). Every function on an evaluation cycle is either proved to decrease along the cycle or marked `partial`, so a cycle through one `partial fn` requires `partial` on all of its functions. A cycle runs through bodies, `requires` clauses and `#[decreases]` measures, and through the constants, grammars (guards, item expressions, mappings and scanner rules) that they evaluate. A cycle that contains no source function is always refused. A `#[decreases]` measure covers only self-calls in the body. The check covers recursion and not iteration: a scanner machine whose rules never reach a terminal state ends evaluation with `fuel-exhausted`, and the Lean export refuses scanner grammars. A total `fn` may call a `partial fn` outside its own cycle and then terminates only if that call does; `totality = "total_fns"` excludes such callees. Inside `fn`, `?` propagates `Option::None` or `Result::Err`. Inside `rule` `where` blocks, `?` is allowed **only** on `Option` (match failure), never `Result`.
4. **Locked Cross-Backend Arithmetic & Pattern Semantics**:
   - `Int` denotes the mathematical integers in both execution and proofs. Addition, subtraction, multiplication, and negation are exact. The native runtime keeps small values inline and allocates additional digits as needed.
   - Fixed-width integers (`U8`, `U16`, `U32`, `U64`, `I64`, `U256`) use **checked arithmetic by default**. Use `wrapping_*`, `saturating_*`, or `checked_*` for modular, clamped, or optional results. Only fixed widths support `&`, `|`, `^`, `<<`, and `>>`.
   - Division and remainder (`/` and `%`) are **Euclidean** across all backends. For nonzero divisors, `0 <= a % b < |b|`. Division by zero refuses with `div-by-zero`. The quotient `I64::MIN / -1` refuses with `int-overflow` and its remainder is zero. Use `trunc_div` and `trunc_rem` to round the quotient toward zero.
   - Integer literals take their type from context and must fit that type. With `x: U8`, write `x + 1` or `U8::to_int(x) < 256`. Combining different numeric types requires an explicit conversion. Every `Map<K, V>` has a single key type and a single value type. Every `Set<T>` has a single element type.
   - Collection lengths, indices, slice endpoints, and `Span` fields use `U64`. `Bytes::from_u8` accepts a `U8`.
   - Non-linear patterns (repeated variables in a pattern) lower to fresh linear binders plus explicit equality guards.
   - No global `fallback rule` / `[owise]`: use local `match` / `if-else` inside a rule, factored phases (e.g., `charge_gas` before `exec_*`), or pairwise disjoint guards.
   - No nested `SubMachine::run()` inside `.kayo` rules/fns: keeps equational functions (`\equals`) cleanly separated from transition rules (`\rewrites`).
   - **Normative Cross-Leg Semantics**:
     - **Canonical Declaration-Order Total Order**: `Map<K, V>` and `Set<T>` order keys/elements structurally across every backend: `Bool` (`false < true`), numeric value order, lexicographic `Bytes`/`Str` (UTF-8 / Unicode scalar order), product/list lexicographic order, `struct` fields in **declaration order**, and `enum` variants by **declaration index** followed by arguments/fields in declaration order.
     - **Explicit `Incomplete` Resource Bounds**: Exhausting a machine step fuel budget (`200_000` steps) or host call-stack guard yields `Incomplete` on every leg (`CoreEval`, `Native`, `Symbolic`, `KoreLean`, `Lean`) — NEVER a truncated `Finished` trace and NEVER a fabricated semantic `Refused` (e.g., no arbitrary `IntGe(d, 256)` semantic depth refusal in KORE). `Incomplete`, `Error`, `NotRun`, and `NotApplicable` outcomes are never persisted to CAS.
     - **Opaque Invariant `Trace<M>`**: Generated `Trace<M>` wrappers keep their internal step buffer private (read-only accessors) so the non-empty initial-step invariant cannot be violated by host code.
     - **Refusal Propagation in Temporal Queries**: Any runtime refusal or `Incomplete` inside `TemporalMatch` (`requires`, `requires forall`, or `let`) clauses propagates immediately out of the match across all legs rather than silently failing the candidate pair.
     - **Single Byte-Specified Canonical String Escaper**: Every backend formats canonical string values with one shared escape grammar (`\\`, `\"`, `\n`, `\r`, `\t`, `\0`, other ASCII control bytes `< 0x20` or `0x7f` as lowercase `\xHH`, printable ASCII and valid UTF-8 verbatim); Rust `Debug` formatting is banned in persisted/compared payloads.
     - **Fail-Closed Pattern Compilation**: Backends never silently truncate expanded pattern alternatives; exceeding an internal expansion budget is a static backend error.
5. **Strict Separation of Semantics vs. Downstream Observers**:
   - **World 1 (Semantics — affects machine digest & proofs)**: `pub`, `struct` (including `linear struct` / `affine struct`), `enum`, `const`, `import`, `fn` / `partial fn` (with optional `#[decreases(expr)]`), `law`, `tapes`, `effect`, `machine`, `rule`, `mapping : A <-> B` / `bits!`, `tokens`, `grammar : Source <-> Ast`.
   - **World 2 (Downstream Trace Observers & Tests — cache-isolated, forbidden in `where`)**: `query f(trace: Trace<M>) -> T` and named `test name { ... }` blocks drive machines via `M::init({ ... })` + `.<input_rule>(arg)` / `.resume()` (manual stepping, 1-to-1 with `NativeLayer`) or `M::run({ ... }) [handle { StatePat => input_rule(arg) }]` (run-to-completion with mid-run effect handlers), without invalidating cached proofs or runs when edited. `test` blocks are ignored on `import`, and `M::init`/`M::run` are statically forbidden inside World 1.
6. **Bidirectional Codecs (`mapping` & `grammar`), Lossless `Cst<T>` / `Span`, & Honest Parsing Classes**: Separate data (`struct`/`enum`) from flat value bijections (`mapping : A <-> B`) and sequential stream grammars (`grammar : Source <-> Ast`). Every `grammar` drives parsing, lossless `unparse`, automatic `Cst<T>` / `Span` provenance (zero AST pollution), syntax highlighting (Tree-sitter + TextMate), formatting, and LSP generation — stratified honestly across **Tier A** (Context-Aware `LR(1)`), **Tier B** (World-1 scanner `machine` + `LR(1)`), and **Tier C** (built-in data-dependent guards & parameterized nonterminals for XML/binary framing).
7. **Stratified Content Addressing & Witness-Backed Incrementalism**: Artifact identity is split cleanly across two exhaustive, tag-framed BLAKE3 layers built on a streaming `CanonSink` (`#[deny(clippy::wildcard_enum_match_arm)]`, `Span: !CanonEncode`):
   - **Surface canonicalization (`canon_surface`)**: Preserves comments and formatting provenance at the token/CST layer, powering `kayo fmt [--check]`'s self-checking oracle (parse → format → re-parse → assert exact AST + comment equivalence and idempotence, refusing to reformat `driver = "source"` test corpora).
   - **Nominal alpha-invariant Merkle-SCC digests (`DefDigest { interface, semantic, transitive }`)**: Computed over span-free `CoreProgram` declarations via Tarjan SCC condensation, alpha-canonicalizing local binders (`de Bruijn`) while keeping declaration names nominal (`DeclKey`), paired with an order-independent World-1 project digest (module-sorted, excluding World-2 `query`/`test` blocks). Emitted KORE, Rust/Cargo, and Lean/Lake artifacts stay free of embedded global digest churn — provenance lives in sidecar `manifest.json` files paired with write-if-changed emission.

---

## 3. Locked Language Surface

### A. Data, Constants & Modules
```kayo
import word::{addmod_word};

const GAS_BASE: U64 = 2;

struct Point { x: U64, y: U64 }
linear struct TransferAsset { to: U64, amount: U64 }   // must consume exactly once
affine struct Hit { target: U64, dmg: U64 }            // consume <= 1 (or explicit `discard(h)`)

enum Expr<T> {
    Lit(T),
    Add { lhs: Expr<T>, rhs: Expr<T> },
}
```
Primitives: `Unit`, `Bool`, `U8`, `U16`, `U32`, `U64`, `I64`, `U256`, `Int`, `Str`, `Bytes`.
Containers: `Option<T>`, `Result<T, E>`, `List<T>`, `Map<K, V>`, `Set<T>`, `Pool<M>` (auto-keyed dynamic machine collection inside `tapes`), `Cst<T>` / `Span` (automatic provenance side-table from `grammar`), N-ary tuples `(A, B, C, ...)`.
Pipe & Futhark-style stdlib collection combinators: `x |> f(a, b)` desugars to `f(x, a, b)` across `List::fold`, `List::filter_map`, `Map::map_step`, `Map::retain`, `Map::reduce_by_key`, `Pool::spawn`, `Pool::map_step`, `Pool::len`, `Pool::entries`.

### B. Pure Functions, Patterns & Laws (`forall` + `==>`)
```kayo
fn eval_add(a: U8, b: U8) -> U8 { a + b }

#[decreases(e)]
fn exp_loop(acc: U256, b: U256, e: U256) -> U256 {
    if e == 0 { acc } else { exp_loop(acc * b, b * b, e >> 1) }
}

// 1. Pure equational law (simplification axiom / theorem):
law add_comm: forall a: U8, b: U8. eval_add(a, b) == eval_add(b, a);

// 2. Inductive 1-step machine law (invariants & machine termination):
law gas_decreases:
    forall [s1, s2] in Evm::steps. s2.tapes.gas < s1.tapes.gas;

// 3. Multi-step trace law (reachability + intermediate safety — no `=>*` or `unless`):
law exec_transfer:
    forall [first, mid @ .., last] in Evm::runs.
        first.tapes is { gas: g, .. } && g >= 10
    ==> last.tapes is { gas: g2, .. } && g2 <= g
        && (forall m in mid. m.tapes.gas > 0);
```
Patterns support literals, wildcards `_`, constructors, struct/struct-variant patterns (`S { f, .. }`), or-patterns (`P1 | P2`), non-linear repeated variables, list patterns (`[hd, tl @ ..]`), `expr is Pat` predicates, and general at-bindings (`x @ Pat`).

Every proof obligation uses **one** uniform model (`forall` + `==>` over values, `M::steps`, or `M::runs`/`M::traces`):
- `=>` **only** means one atomic rule step (or match arm).
- `==>` **only** means logical implication.
- Pure laws lower to KORE/SMT simplification axioms and Lean theorems; `M::steps` laws check per-rule 1-step induction; `M::runs` laws dispatch to KORE symbolic reachability and Lean 4 theorems.
- Non-structural total recursion uses `#[decreases(expr)]` (mapping to Lean `termination_by` / `WellFoundedRelation`); machine termination needs no special construct—it is just a 1-step `M::steps` `law`.

### C. Tapes, Machines, Atomic Rules & Refinement Deltas
```kayo
tapes Sm83Regs { a: U8, f: U8, pc: U16 }

machine Evm [EvmCrypto] emits EvmEvent {
    tapes {
        ..EvmHeader,
        readonly schedule: Schedule,
        pc: U64,
        stack: List<U256>,
        gas: U64,
    }

    rule exec_add {
        pc:    p                 => p + 1,
        stack: [a, b, rest @ ..] => [U256::wrapping_add(a, b), rest @ ..],
        gas:   g                 => next_g,
    } where {
        let next_g = U64::checked_sub(g, schedule.g_very_low)?;
        emit EvmEvent::OpExecuted { pc: p, gas_cost: schedule.g_very_low };
    }
}

machine FastEvm refines Evm {
    override rule exec_add { ... }
    remove rule exec_legacy;
}
```
- Reusable `tapes Group { ... }` compose commutatively via spread inside `tapes { ..GroupA, ..GroupB, local: U64 }` (statically disjoint — duplicate tape names are refused).
- Optional consolidated `states { Running, WaitingJoypad { dst_reg: Reg }, terminal Halted }` enforces explicit `rule r: From -> To { ... }` transitions on every rule (omitting the transition is statically refused), supports state-local payload fields and `terminal` halting states (reclaimed automatically by `Pool<M>`), exposes `step.state` (e.g. `Sm83::Halted`), and compiles to a zero-cost session-typed coroutine API (`init` / `resume` / state-specific methods) in `NativeLayer`.
- Clauses inside `where { ... }` evaluate top-to-bottom (`requires`, `let`), while `emit` commits atomically only if every guard succeeds.
- Input-driven rules (`rule recv_joypad(buttons: U8): WaitingJoypad { dst_reg } -> Running { ... }`) never fire implicitly; they are invoked explicitly by name either via manual stepping (`M::init({ ... }).apply_cmd(c)` / `.resume()`) or mid-run via an effect handler (`M::run({ ... }) handle { WaitingJoypad { dst_reg } => recv_joypad(40) }`).
- Symbolic nondeterminism is explicit: `unconstrained<T>()`.

### D. Unified One-Shot `effect`s & Content-Addressed Foreign Capabilities
```kayo
effect EvmCrypto {
    fn keccak256(data: Bytes) -> U256;
    law deterministic: forall d: Bytes. keccak256(d) == keccak256(d);
}

effect BusMem {
    fn read(addr: U16) -> U8;
}
```
One-shot (tail-resumptive) `effect` interfaces unify **internal sub-machine composition** and **external host / Wasm Component FFI** (replacing separate `extern hook` + imperative `compose` `handle` plumbing):
- A machine declares required effects in brackets (`machine Sm83 [BusMem]`, `machine Evm [EvmCrypto]`) and invokes them cleanly inside `where` blocks (`let op = BusMem::read(p);`).
- A parent `machine` can **handle** an effect inline against another sub-machine (`let (c', b') = handle c.step_instr() with BusMem => b;`) — zero `WaitingOp`/`WaitingImm` boilerplate states and zero scratch tapes!
- Any **unhandled** effect bubbles automatically to the module boundary as a content-addressed BLAKE3 foreign capability — binding Rust `trait EvmCryptoHooks`, **WebAssembly Components** (`[hooks.<Name>]` in `kayo.toml`, WIT-typed via `wasmtime 51` with `cranelift_nan_canonicalization(true)` on native and `pulley32` on `wasm32-unknown-unknown`), KORE `hooked-symbol`, and Lean hook records. Thus `Bus` can swap seamlessly between a pure Kayo `machine` and an external Wasm Component without touching `Sm83`!
- Specs themselves also compile to standalone or composed Wasm Components (`kayo dsl build-component`, `kayo dsl compose-components`).

### E. Downstream Trace Queries (`query f(trace: Trace<M>) -> T`)
Cache-isolated observers taking explicit `Trace<M>` (`List<Step<M::Tapes, M::Event>>`) parameters — never callable inside World-1 `where` blocks, with zero special `fold`/`final`/`on` keywords:

```kayo
// Streaming O(1)-memory metric via standard `List::fold`:
query gas_profile(trace: Trace<Evm>) -> GasProfile {
    List::fold(trace, new GasProfile { ops: 0, gas: 0 }, |acc, step| match (step.event) {
        Option::Some(EvmEvent::OpExecuted { gas_cost, .. }) =>
            new GasProfile { ops: acc.ops + 1, gas: acc.gas + gas_cost },
        _ => acc,
    })
}

// Final-state projection (just `.last.tapes`):
query remaining_gas(trace: Trace<Evm>) -> U64 {
    trace.last.tapes.gas
}

// Temporal hill-climb pattern (zero `unless`, standard Rust `mid @ ..` slice binding):
query halt_bug_then_rst(trace: Trace<Cpu>) -> Bool {
    match (trace) {
        [.., s1, mid @ .., s2, ..] where {
            requires s1.tapes.halt_bug;
            let Option::Some(CpuEvent::Read { addr, value: op }) = s2.event;
            requires addr == s1.tapes.pc && (op & 0xC7) == 0xC7;
            requires forall m in mid. !(m.tapes.k is [Step::Boundary, ..]);
        } => true,
        _ => false,
    }
}
```
Multi-trace queries (`query equiv(t1: Trace<Sm83>, t2: Trace<ZkSm83>) -> Bool`) work with the exact same syntax. Both `List::fold` and `[.., s1, mid @ .., s2, ..]` + `forall` compile to `O(1)` streaming accumulators/automata in `NativeLayer` and `kayo-check`, and directly to `List.foldl` / `List.Forall` in Lean.

### F. Bidirectional Codecs (`mapping : A <-> B` & `grammar : Source <-> Ast`), Stratified Parsing & `test` Blocks
```kayo
// 1. Flat value bijection (`mapping : A <-> B` — bitfields `bits!` OR AST<->IR):
mapping sm83_op : U8 <-> Op {
    0x00                     <-> Op::Nop,
    bits![1:2, dst:3, src:3] <-> Op::Ld { dst, src },
}

// 2. Reusable lexical token bundles (spread tokens-into-tokens, zero global K subsorting):
tokens CommonLex {
    #[skip]  Ws    = "[ \t\r\n]+",
             Num   : Int = "[0-9]+",
             Ident : Str = "[a-zA-Z_][a-zA-Z0-9_]*",
}

tokens ArithLex {
    ..CommonLex,
    #[highlight(hex)] Hex : Int = "0x[0-9a-fA-F]+",
}

// 3. Single-AST bidirectional grammar (`grammar Name : Source <-> Ast`, flat top-level rules):
grammar Arith : ArithLex <-> Expr {
    "(" a ")" <-> a;
    Hex(n)    <-> Expr::Lit(n);
    Num(n)    <-> Expr::Lit(n);
    Ident(x)  <-> Expr::Var(x);
    "-" a     <-> Expr::Neg(a);
    a "*" b   <-> Expr::Mul(a, b);
    a "+" b   <-> Expr::Add(a, b);
    a "-" b   <-> Expr::Sub(a, b);

    precedence {
        Expr::Neg;
        left Expr::Mul;
        left Expr::Add, Expr::Sub;
    }
}

// 4. Multi-nonterminal grammar (nested blocks: `Expr { ... }` when NonTerm == AstTy,
//    `Nt(p: T) -> AstTy { ... }` when they differ or take data-dependent params):
grammar MiniRust : MiniRustLex <-> Expr {
    Expr {
        Ident(x)         <-> Expr::Var(x);
        a ">>" b         <-> Expr::Shr(a, b);
        e:Expr "as" t:Ty <-> Expr::Cast(e, t);
        precedence { left Expr::Shr; }
    }
    Ty {
        Ident(n)                      <-> Ty::Named(n);
        Ident(n) "<" args:{Ty ","}+ ">" <-> Ty::Generic(n, args);  // Rascal/SDF3 sep list
    }
}

test evm_smoke {
    let t = Evm::run({ ops: [Op::Low, Op::Mid], gas: 100 });
    assert(gas_decreases(t));
    gas_profile(t)
}

test sm83_coroutine_handler {
    let t = Sm83::run({ ops: [Op::ReadJoy(Reg::A), Op::IncA, Op::Halt], a: 0 })
        handle {
            WaitingJoypad { dst_reg } => recv_joypad(40),
        };
    assert(t.last.state is Sm83::Halted);
    t.last.tapes.a
}
```
- **`mapping : A <-> B` vs. `grammar : Source <-> Ast`**: Two intentionally distinct keywords sharing one bidirectional `: Input <-> Output` shape. `mapping` is a flat, non-recursive value bijection (bit-fields or AST↔IR isomorphisms) generating `*_decode`, `*_encode`, and zero-`sorry` Lean roundtrip theorems. `grammar` is a sequential stream codec generating `*_parse`, `*_unparse`, lossless `Cst<T>` / `Span` provenance (no manual `span: Span` pollution across AST constructors), Tree-sitter/TextMate highlighters, formatter, and LSP support.
- **Canonical grammar style**: No `..Lex;` spreads inside `grammar` bodies (compose `tokens` into `tokens` instead, and pass the source in the header `grammar Name : Source <-> Ast`). Bind nonterminals without spaces (`e:Expr`, `stmts:Stmt+`), use Rascal/SDF3 separated lists (`args:{Ty ","}+`, `{Ty ","}*`), place optional data-dependent guards at the end (`... <-> Ast where { requires ...; };`) matching `machine` rules, and omit `-> AstTy` on nested nonterminal blocks when the nonterminal name matches the AST type (`Expr { ... }`).
- **Stratified Honest-Class Parsing (Zero Hardcoded Lexer Attributes)**:
  - **Tier A (Default — Context-Aware `LR(1)`)**: `grammar G : MyTokens <-> Ast`. The `LR(1)` automaton informs the DFA lexer of valid lookahead terminals per parser state (Van Wyk & Schwerdfeger GPCE '07), eliminating `Vec<Vec<T>>` (`>>` vs `> >`) hacks and contextual-keyword conflicts while staying 100% statically proved `LR(1)`.
  - **Tier B (World-1 Scanner `machine` + `LR(1)`)**: `grammar G : MyScanner <-> Ast`. Stateful lexing (Python `INDENT`/`DEDENT`, Rust `r###"..."###`, Lua `[==[...]==]`, nested comments, heredocs) is written as an ordinary World-1 Kayo `machine` (`states { Scanning, Ready(Tok), terminal Eof }`, **never** abusing World-2 `emits`). Z3 proves the scanner's rules mutually disjoint (deterministic) while `grammar_analysis` proves the `grammar` strictly `LR(1)` — giving a joint determinism/unambiguity guarantee with zero hardcoded lexer attributes.
  - **Tier C (Built-In Data-Dependent Grammars & Binary Framing)**: Trailing `where { requires ...; }` guards and parameterized nonterminals (`Nt(n: U32) -> Ast`) work out of the box for both text (XML matching tags, raw strings) and length-prefixed binary wire formats (`grammar TlvWire : Bytes <-> TlvFrame`, composing `mapping` terminals like `tag:tlv_tag` with `Bytes::u16_be` / `Bytes::take(len)`).
  - **`hillclimb.toml` Policy (Never a Feature Gate)**: All grammar features work unconditionally. `hillclimb.toml` lets a project *assert* a class invariant over the lattice `"ll1" ⊂ "lr1" ⊂ "glr" ⊂ "data_dependent" ⊂ "any"` (`grammar_class = "lr1"` plus optional per-grammar `grammar_class_overrides = { TlvWire = "data_dependent" }`) and tracks **per-production grammar coverage** on `[spec]`'s own grammar (flagging `0 hits` productions just like unreached `machine` rules).
- Named `test name { ... }` blocks (World 2, ignored on import) are plain expressions calling `fn`s, `M::init({ ... })` + `.<input_rule>(arg)` / `.resume()`, `M::run({ ... }) [handle { ... }]`, `query`s, callable `law` predicates, and `assert(cond)`.

### G. Static Safety & Compiler Guarantees (Making Bad States Unrepresentable)
Evaluated strictly from product & authoring UX (assuming implementation cost ≈ 0), `kayo-lang` adopts **Typestate + SMT Refinements + Pure Compiler Exhaustiveness** rather than full constructive dependent types (`Vec<T, n>` / `Fin` / `Eq.rec`) inside `.kayo` source:

1. **Consolidated Machine Typestate (`states { ... }`)**:
   - Eliminates forgotten `halted: false` framing bugs and nullable `Option<...>` tape soup, while compiling to a zero-cost binary session-typed Rust/WASM coroutine API (`Sm83<Running>`, `Sm83<WaitingJoypad>`, `Sm83<Halted>`).
2. **SMT Refinement Layer (Decidable Slice of Dependent Types)**:
   - Checked fixed-width arithmetic (`+`, `-`, `*`, `-x` refuse on overflow/underflow at runtime and emit Z3/Lean bounds obligations statically; explicit `wrapping_*`, `checked_*`, `saturating_*` opt-ins).
   - `requires` guards, compile-time Z3-discharged `M::steps` `law`s (catching conservation, gas, and cleanup invariants per rule without waiting for tests), and optional refinement preconditions / refined newtypes in Compiler `A1+` (`fn div_exact(a: U64, b: U64) -> U64 requires b != 0`, `type NonZeroU64 = { x: U64 | x != 0 }`).
   - Full constructive dependent proofs (inductive bisimulation, algebraic theorems) live in extracted **Lean 4** (`LeanLayer`), keeping `.kayo` specs readable and Rust/WASM FFI ergonomic.
3. **Pure Compiler Exhaustiveness (No Z3 Needed)**:
   - Exhaustive `mapping <->` (every target `enum` variant covered + static `bits!` width-sum validation).
   - Syntactic rule constructor coverage (flagging `enum Op` variants handled by zero machine rules), paired with Z3 pairwise guard disjointness on deterministic machines.
4. **Unified Hierarchical `machine` Composition + One-Shot `effect`s (Retiring Imperative `compose`)**:
   - **One state-machine construct (`machine`)**: Sub-machines (`joypad: Joypad`, `players: Map<U64, Player>`, `projectiles: Pool<Projectile>`) live directly inside `tapes { ... }` of an ordinary `machine` (mirroring K Framework's nested cells & `Map` cell multiplicity). There is **no** separate imperative `compose` keyword and no imperative `Assign`/`While`/`For` sub-language: every composition step is a pure, atomic Matching Logic `rule` whose transitions are 100% observable to Z3, Lean 4, `Trace<M>`, Whyline, and `kayo hillclimb`!
   - **Pure value sub-machine calls + one-shot `effect` handling**: Inside a parent rule's `where { ... }` block, calling a sub-machine input rule `let (c', ret) = c.step(...)` is a pure value transition (returning the updated sub-machine + result; N-ary tuples `(A, B, C)` keep multi-tape updates crisp). When a sub-machine performs one-shot `effect`s (like `BusMem::read`), the parent handles them declaratively via `let (c', b') = handle c.step_instr() with BusMem => b;` — or leaves them unhandled to bind an external Wasm Component hook! Sub-machine internal tapes stay private at runtime (while `law` and `query(trace)` inspect `s.tapes.<name>` read-only).
   - **Finite-state typestate & guard-aware rule calls**: Finite-state dataflow tracks participant `states` statically (zero dependent types; 1-state machines always callable, `match` arms narrowed, finite protocol lifecycles modeled directly via explicit `states { Init, Committed, Proved, terminal Done }` so every phase is an observable atomic `rule`). Calling a rule uses its exact declared name (no `try_` prefix): total rules within `From` return `(M', T)`; guarded rules (`requires` or partial tape pattern) automatically return `Option<(M', T)>`.
   - **Dynamic ECS collections (`Pool<M>` + `terminal` states)**: `states { Flying, terminal Despawned }` marks permanently finished halting states (fitting `kayo-lang`'s Turing-machine imagery and distinct from paused `Waiting*` states). `Pool<M>` lives inside `tapes { ... }`, allocates deterministic canonical `U64` IDs on `Pool::spawn`, auto-prunes `terminal` members at step end, narrows element typestate to non-terminal states, and exposes clean `Pool::len(p)` / `Pool::entries(p)` queries (never leaking internal fields).
   - **Type-level delivery linearity (`linear struct` / `affine struct` / copyable)**: Opt-in `linear struct` (must consume `= 1` time across all branches), `affine struct` (consume `≤ 1` time, never shared; explicit named `discard(x)`), and default copyable/broadcast `struct`. Propagates transitively through structs, tuples, options, and lists. Reading a *copyable* field (`hit.target`) borrows without consuming the enclosing resource, while reading a *linear/affine* field via `.field` is refused (`linear-field-borrow` — destructure the enclosing struct instead), and wildcard patterns (`let _ = asset;`, `..` omitting linear fields) are refused (`linear-unconsumed` / `affine-unconsumed`). Checked statically and erased cleanly before Stage 0 / Rust / Z3 / Lean 4.
   - **Futhark-style stdlib SOACs + `|>` pipe operator**: Deterministic collection combinators (`List::filter_map`, `List::fold`, `Map::map_step`, `Pool::map_step`, `Pool::len`, `Pool::entries`, `Map::retain`, `Map::reduce_by_key`) paired with `|>` (`x |> f(a)` desugars to `f(x, a)`). Element-local `map_step` loops are pure & automatically confluent (parallelizable in `NativeLayer` in canonical sorted key order, no `par` keyword), and `Map::reduce_by_key` operator commutativity/associativity is verifiable in Z3 / Lean 4.
   - **Fused internal execution + polyglot `WAC` edges**: Internal `.kayo` sub-machines compile fused into one `#![no_std]` memory (avoiding Canonical ABI copy overhead on hot loops), while external polyglot Wasm Components plug in cleanly at unhandled `effect` boundaries via `wac-graph` / WIT. *(Future tooling idea: visualize `kayo-lang` machines interactively as Turing machines with tapes, heads, and `terminal` states.)*

### H. Unified Hierarchical `machine`, One-Shot `effect`s, `Pool<M>`, Linearity & `|>` SOACs
```kayo
// 1. Hardware -> zkVM schedule refinement via one-shot `effect` (ZERO WaitingOp boilerplate!):
effect BusMem { fn read(addr: U16) -> U8; }

machine Sm83 [BusMem] {
    tapes { pc: U16, a: U8 }
    rule step_instr() {
        pc: p => p + 2,
        a: av => if op == 1 { U8::wrapping_add(av, imm) }
                 else       { U8::wrapping_sub(av, imm) },
    } where {
        let op  = BusMem::read(p);
        let imm = BusMem::read(p + 1);
    }
}

tapes GbDevices { cpu: Sm83, bus: Bus, timer: Timer, ppu: Ppu }

machine HardwareGb {
    tapes { ..GbDevices, cycles: U64 }
    rule cycle() {
        cpu: c => c', bus: b => b',
        timer: t => t.tick(8), ppu: p => p.tick(8), cycles: cy => cy + 8,
    } where {
        let (c', b') = handle c.step_instr() with BusMem => b;
    }
}

machine ZkBatchedGb refines HardwareGb {
    override rule cycle() {
        cpu: c => c2, bus: b => b2,
        timer: t => t.tick(16), ppu: p => p.tick(16), cycles: cy => cy + 16,
    } where {
        let (c1, b1) = handle c.step_instr()  with BusMem => b;
        let (c2, b2) = handle c1.step_instr() with BusMem => b1;
    }
}

// 2. Pure ECS frame rule (`Pool<M>` + `terminal`, `affine` + `discard(x)`, N-ary tuples & `|>` SOACs):
machine Battle {
    tapes {
        joypad:      Joypad,
        players:     Map<U64, Player>,
        projectiles: Pool<Projectile>,   // auto-IDs + auto-prunes `terminal Despawned`
        score:       Score,
    }
    rule frame() {
        joypad:      jp => jp1,
        projectiles: pr => pr1,
        players:     ps => ps1,
        score:       sc => sc1,
    } where {
        let (jp1, _mask) = jp.poll();
        let (pr1, hits)  = Pool::map_step(pr, (_, proj) => proj.advance(100, 1));
        let dmg_by_target = hits
            |> List::filter_map((_, h) => h)
            |> Map::reduce_by_key(h => h.target, 0, (acc, h) => acc + h.dmg);
        let (ps1, sc1) = List::fold(dmg_by_target, (ps, sc), |(ps_acc, sc_acc), (target, dmg)|
            match (Map::get(ps_acc, target)) {
                Option::Some(p) => match (p) {
                    Player::Alive => {
                        let (p1, killed) = p.take_damage(dmg);
                        let sc2 = if killed { sc_acc.add_kill() } else { sc_acc };
                        (Map::insert(ps_acc, target, p1), sc2)
                    },
                    Player::Dead => { discard(dmg); (ps_acc, sc_acc) },
                },
                Option::None => { discard(dmg); (ps_acc, sc_acc) },
            });
    }
}

// 3. Finite sequential protocol (each round is an observable atomic Matching Logic rule!):
machine SigmaProtocol {
    tapes  { p: Prover, v: Verifier, com: U64, chal: U64 }
    states { Init, Committed, Challenged, terminal Done }

    rule round_commit(nonce: U64) : Init -> Committed {
        p: p => p1, com: _ => c,
    } where { let (p1, c) = p.compute_commit(nonce); }

    rule round_challenge() : Committed -> Challenged {
        v: v => v1, chal: _ => ch,
    } where { let (v1, ch) = v.sample_challenge(com); }

    rule round_verify() : Challenged -> Done {
        p: p => p2, v: v => v1,
    } where {
        let (p1, prf) = p.compute_proof(chal);
        let (v1, ok)  = v.verify(com, chal, prf);
        let p2 = if ok { p1.accept() } else { p1.reject() };
    }
}
```

---

## 4. Verification, Conformance & Bootstrap Architecture

`kayo-lang` compiles a single `.kayo` / `kayo.toml` source of truth through one sealed, span-free, structurally verified `CoreProgram` IR (with formatting-invariant World-1 BLAKE3 digests and per-declaration `fresh_counter = 0`) into **five canonical legs** verified differentially against each other and against external reference oracles:

```text
  .kayo / kayo.toml  ──►  CoreProgram (span-free, verified, World-1 BLAKE3 digest)
                             │
    ┌────────────────┬───────┴─────────┬──────────────────┬──────────────────┐
    ▼                ▼                 ▼                  ▼                  ▼
 CoreEval       NativeLayer      SymbolicLayer        KoreLean           LeanLayer
(ref. IR)    (Rust/Wasm +      (KORE + Z3 +        (certified KORE    (Lean 4.37.0 +
              kayo-native-rt)   Wasmtime hooks)     in kore-in-lean)   kayo-bridge /
    │                │                 │                  │            kayo-plausible)
    └────────────────┴─────────────────┴──────────────────┴──────────────────┘
                                       │
      kayo hillclimb <dir>    (5-leg parity, static/modules-check, coverage, mutations, Z3, --next, --gate, --html/--serve)
      kayo core dump <spec>   (canonical CoreProgram dump fed into the independent semantics/kayo-lang-ir oracle)
      kayo review <dir>       (v2 REVIEW.toml sign-offs & waivers bound to outcome_blake3 + semantic_blake3)
      kayo check <dir>        (fast inner-loop check + optional --mutations MUTATIONS.toml)
      kayo fmt [--check]      (CST-native zig-fmt steerable formatter + 5-part CST oracle + --staged/--changed/--spec)
      kayo lsp [--spec <g>]   (LSP 3.17 server over unified lossless CST + DefDigest early cutoff + Z3 CAS overlays)
      kayo inspect <file>     (1-shot structured human/agent query CLI: diagnostics, symbols, hover, blast-radius, Z3)
      kayo diff <a> <b>       (semantic declaration diff over DefDigest{I,S,T} and reverse-cone blast radius)
      kayo explain <KY####>   (compiler-owned diagnostic code registry + corpus-exercised refusal examples)
      kayo lean audit <dir>   (Lean kernel replay, axiom and declaration checks)
      kayo dsl emit <spec>    (Native, KORE, Lean 4, Tooling; `dsl wit`, `dsl build-component`, `dsl editor-bundle`)
```

1. **Self-Hosted Surface Spec + Independent Narrow Core IR Oracle (Zero K Compiler Bloat)**: `kayo-lang` specifies its surface syntax, static checker, and operational semantics in `semantics/kayo-lang/spec/` (`kayo.toml` + `ast.kayo`, `syntax.kayo`, `helpers.kayo`, `check.kayo`, `eval_base.kayo`, `eval.kayo`, `main.kayo`) with a strictly `LR(1)` grammar — zero `.k` dependency. In parallel, `semantics/kayo-lang-ir/` is a small, independent pure-core oracle that parses and executes serialized `kayo core dump` output across all 5 canonical legs, catching compiler/lowering blind spots without duplicating the full surface language.
2. **Corpus contracts** live in [the surface manifest](../semantics/kayo-lang/hillclimb.toml) and [the Core IR manifest](../semantics/kayo-lang-ir/hillclimb.toml).
   Each surface program pins a result or refusal code.
   The `static-check` and `modules-check` projections compare the self-hosted checker with the Rust compiler for single files and module graphs respectively.
   The Rust matrix runner also checks both implementations against each entry of [refusal-matrix.toml](../semantics/kayo-lang/corpus/refusal-matrix.toml).
   For pure programs, add the matching `kayo core dump` output to the Core IR corpus under the same case ID.
   A differential test regenerates every dump and checks both interpreters against the original program.
   The independent IR gate executes those dumps on `core-eval`, `native`, `symbolic`, `kore-lean` and `lean`.
   - **Witness-backed `ArtifactCache` & `ToolchainId`**: `kayo-dsl` stays `wasm32-unknown-unknown`-clean by programming against a storage-agnostic `ArtifactCache` trait, which `kayo-cli` backs with `kayo-check`'s $O(1)$ content-addressed blob store (ref-table GC roots, RAII eviction leases, and mandatory `ToolchainId` scoping).
   - **Sound dependency cones, Spec-EMI, conic mutation filtering & 1-eval re-verification**: `CaseDepSet` tracks positive declaration dependencies plus *negative* machine-rule dependencies (guard-failing rules whose edits can alter execution), validated via Spec-EMI dead-branch verification. Mutation testing filters unaffected cases by each mutant's dependency cone, persists `MutantKillWitness` records for deterministic 1-eval re-verification (sorting killers deterministically without wall-clock `wall_ms` nondeterminism), and binds `REVIEW.toml` v2 approvals/waivers to `outcome_blake3` + `semantic_blake3` with orphan detection and atomic saves. When a semantic diff breaks a case, in-memory `ddmin` semantic bisection (`audit::bisect`) isolates the minimal culpable declaration subset in one shot without `git bisect`, and `TransformAuditSummary` records transform-stability accounting in CLI/HTML audit reports.
   - **Hardened Z3 prover & Z3 CAS**: `kayo dsl prove` lowers strictly through closed `SmtIr` with `smt.random_seed 0`, deterministic `rlimit`, explicit `LawProofStatus::ToolError` separation, premises-only vacuity detection (refusing vacuously true laws), and `core_eval` counterexample model replay; Z3 CAS keys include `z3_version()` and cache strictly `Proved` and replayed `Refuted` verdicts (never `Unknown` or `ToolError`).
   - External language specifications use the exact same `hillclimb.toml` + `MUTATIONS.toml` workflow against live reference oracles (`wasmtime`, `rustc`, Ethereum JSON state tests, or any JSONL `--oracle` command).
3. **Lean packages** separate shared libraries under [lean/](../lean/) from the generated modules and proofs owned by each `semantics/<spec>/lean/` package.
   The shared prelude defines machine relations and proof combinators.
   `lean/kayo-plausible/` supplies randomized falsification.
   Only the shared `lean/kayo-bridge/` adapter connects generated code to `KoreLean.Bridge.Presentation` and supplies `KayoBridge.Trace.replayTrace_steps`.
   User proof packages must not import `KoreLean`, except in a library that relates the specification to it.
   `kayo lean audit --allow-kore-lean-root <root>` and the `lean_kore_equiv_roots` key of `[hillclimb]` name such a library.
   Every module outside the named roots must not reach `KoreLean`, directly or transitively, and a named root cannot discharge a law.
   The roots `Spec`, `Proofs`, `KayoSpec`, `KoreLean`, `KayoPrelude`, `Init`, `Std` and `Lean` and any root that holds generated modules are refused, also when no proof is checked.
   Run Lake and Lean from the package containing its `lean-toolchain`, pinned to `leanprover/lean4:v4.37.0`.
   The audit permits only `propext`, `Classical.choice` and `Quot.sound` as axioms.
   The emitter splits declarations into `Spec/<Module>.lean` by source owner.
   `kayo lean audit <dir>` checks the exported declarations and replays the same export through the kernel.
   It builds a clean copy of the sources of the package and of each package that it requires by path, so prebuilt artifacts of these packages are never evidence.
   It refuses a Lake manifest or override that resolves a requirement differently from the Lake configuration, and a package whose configuration builds a module from another file than the audited one.
   A package that redefines a standard constant such as `Nat.add` or `propext` must be audited with `--paranoid`, because the default audit trusts those names and can accept a proof of `False` from them.
   Hillclimb also uses `lake comparator` to compare law theorem statements with generated propositions.

### NativeLayer batch execution

The [NativeLayer runner](../crates/kayo-lang-verify/src/lang/native_runner.rs) compiles the sealed World 1 library and a JSONL driver with `rustc -C opt-level=2`.
The executable persists in `~/.cache/kayo/native-runners` (override with `KAYO_NATIVE_RUNNER_CACHE`).
Its BLAKE3 key covers the semantic digest, generated library and driver, runtime sources, compiler version and build flags.
Supported literal calls arrive as data, so `result`, `static-check`, `modules-check` and fuzz batches can reuse a runner across processes.
Warm runs of both the surface and Core IR specifications spent **0 s recompiling** the runner.

Coverage collection opts into a separate instrumented build whose key also includes the coverage slot layout.
Each worker drains its thread-local counters and edges after each request, returning the case outcome and sparse hits together.
CoreEval supplies coverage for unsupported cases, including scanner machines and data-dependent grammars.
Native outcomes and coverage matched CoreEval exactly on all 634 supported cases (244 results, 244 static checks, 50 module checks and 96 Core IR cases).

[Native mutant schemata](../crates/kayo-lang-flow/src/lang/flow/schemata.rs) compile the baseline and compatible mutants once per campaign.
Each JSONL request selects a variant by ID, with zero reserved for the baseline.
Native workers propose a killing case and CoreEval replays it before recording a kill.
If no proposal checks out, CoreEval searches the affected cases.
Native and CoreEval identified the same killing case for each of 119 mutants.
The remaining mutant failed static checking.

### Certificate scope

`kayo lean certify` reports `Certification.evidence` before it writes the project.
Use `--require-equations` to reject a downgrade and `--build --audit` to check the generated evidence.
`GeneralEquations` covers autonomous rule and dispatch equations.
The emission audit removes every certified clause exactly once and checks that the remaining definitions match the digest-bound symbolic prelude in `runtime.kore`.
The simulation uses the bridge interpretation of those builtins and assumes the supplied Lean input relation for callable edges.
`EffectComposition` establishes conditional composition of component simulations.
It does not verify handler equations.
`TraceOnly` establishes concrete replay.

### Generated Lean statements

| Generated name | Contract |
| --- | --- |
| `*_encode_decode_canonical` | If decoding `raw` returns `some val`, encoding `val` recovers exactly `raw`. |
| `*_decode_encode_roundtrip` | Decoding the encoding of `val` returns `some val`. A packed byte layout can require a `*_well_formed val` hypothesis restricting field widths and excluding reserved encodings. |
| `*_readonly_step` | One successful autonomous transition preserves the tuple of readonly tapes. |
| `*_readonly_star` | Every finite sequence of autonomous transitions, including zero steps, preserves those tapes. |
| `*_readonly_input` | A successful invocation of the named callable rule preserves the readonly tapes. |
| `<child>_refines_<base>` | The generated abbreviation instantiates `KayoRefinement` with the two step relations and a user-supplied relation between configurations. |

The emitter generates codec theorems for supported pure mapping shapes and preservation theorems for machines with readonly tapes.
For refinement, the proof author must show that each child step from related configurations has a matching sequence of zero or more base steps ending in related configurations.
`KayoRefinement.star` extends that proof to finite executions.
Emission alone does not establish that Lean checked a declaration.

### Specification assertions in `hillclimb.toml`

The nine assertion families below apply independently to the sealed specification.
The proof family has two independent settings for the Lean package and law discharge.
`grammar_class` constrains parser construction separately from codec behavior.
The JSON report lists effective requirements, subjects, witnesses and waivers under `spec_properties`.
The dashboard shows these rows under **Formal Proofs → Spec Property Assertions**.
Failed assertions appear in `--next` and fail `--gate`.
Required solver checks still run when optional proof collection is disabled.

```toml
[hillclimb]
determinism = "strict"
determinism_overrides = { Dispatcher = "ordered" }
progress = "deadlock_free"
progress_overrides = { Dispatcher = "no_dead_rules" }
totality = "total_fns"
step_complexity = "o1"
step_complexity_overrides = { Loader = "any" }
codec_policy = "bijective"
codec_policy_overrides = { Text = "roundtrip" }
allowed_effects = []
bounds = "strict"
lean_proofs = "verified"
laws = "all_proved"
noninterference = "strict"
secret_tapes = { Worker = ["key"] }
```

Machine and codec overrides replace their corresponding global requirement.
The default is `any` except for `lean_proofs` (`advisory`), `laws` (`no_refutations`) and `allowed_effects` (unrestricted when omitted).

| Assertion | Evidence required |
| --- | --- |
| `determinism` | `ordered` excludes `unconstrained<T>()`. `strict` also requires disjoint autonomous rules, with no inconclusive pairs. Concrete evaluation refuses an unconstrained choice. |
| `progress` | `no_dead_rules` checks structural reachability from the first declared state and a successful execution for each rule under ordered dispatch. `deadlock_free` additionally requires successful transition coverage of every nonterminal state, including the implicit state of a stateless machine. A callable rule can cover a configuration when some well-typed argument permits it to complete. Refusals abort dispatch. Unsupported bodies fail the check. |
| `totality` | `total_fns` excludes every declared partial function. |
| `step_complexity` | `o1` requires acyclic function and constant dependencies. It excludes collection folds, quantifiers and operations outside the constant-cost allowlist. |
| `codec_policy` | `roundtrip` requires decoding each encoded value to recover that value. `bijective` also requires canonical encoding of each accepted raw input (failing closed when a Tier B `TokVariant` or Tier C grammar lacks canonical-unparse or corpus raw-input evidence). For primary string grammars both policies require at least one positive source file, AST equality after unparsing and reparsing, Van Wyk CST highlight totality, and byte-for-byte CST recovery of every file in each positive source case (supplemented by synthesized Tier A/C probes). |
| `allowed_effects` | Every external hook namespace and machine effect header must appear in the list. An empty list requires a self-contained specification. |
| `bounds` | `strict` or the legacy `fail_on_bounds_warnings = true` rejects checked-arithmetic warnings, unsupported checked operations and inconclusive solver results. |
| `lean_proofs`, `laws` | `verified` requires a kernel, declaration and axiom audit. Generated modules must match the sealed spec. Reusing an audit requires unchanged local dependencies. Refuted laws fail, including effect-local laws. Under `all_proved`, a Z3 unknown requires a theorem checked against the generated law proposition including callable transitions, or an explicit law waiver. |
| `noninterference` | `strict` compares two copies of each configured rule with shared public tapes, state and arguments. Each configured secret set must be nonempty. Independent secrets must preserve ordered dispatch, refusal codes, successful execution, public updates, emitted events, return values and control state. |

For multi-file inputs the codec checks each member separately.
Only the review ledger uses the concatenated bundle with file headers.
The surface and IR manifests both require LR(1), roundtrips, an empty effect allowlist and verified Lean packages.
The IR manifest also requires `laws = "all_proved"`.

`require_compiler_diagnostics = true` requires evidence for every static code in the compiler catalog.
The surface manifest supplements program outcomes with `compiler_cases` for compiler operations outside the self-hosted evaluator.
Each entry pins a relative `file` and an exact `expect` code.
The default action elaborates the file with imports.
`strict_compile` checks unresolved overlaps and `rename_missing` requests a nonexistent function from the alpha-renamer.
`duplicate_function` and `mistype_integer` inject a defect into a valid in-memory core and invoke the core verifier.
Success or a different refusal fails the check.

The solver reports unsupported expressions as inconclusive and fails the required progress or noninterference assertion.
Mapping checks use the synthesized encoder and decoder on finite domains, with structural handling of identity mappings and literal or bitfield wire patterns.
When the checker cannot establish a complete domain it reports the obligation as unproved.

#### Corpora, domains and subjects

A `[[corpus]]` owns every file that its globs discover, and a `[[case]]` owns the files that it lists.
A file has one owner.
Loading fails when two owners claim a file or two cases share an ID.

```toml
[[corpus]]
name = "core"
glob = "corpus/core/*.kayo"
expect_ext = ".expect"
budget = { call_fuel = 100_000 }

[[corpus]]
name = "regression"
glob = "corpus/regression/**/*.kayo"
exclude = ["corpus/regression/draft"]
tags = ["regression"]
expectations = "corpus/regression/expectations.toml"

[domain.reviewed]
any = ["core", { tags = ["signed-off"] }]

[[subject]]
kind = "native"

[[subject]]
kind = "core-eval"
domain = "core"

[[subject]]
kind = "expected"
role = "oracle"

[coverage]
domain = "core"

[mutations]
domain = "core"

[review]
domain = "reviewed"
```

The ID of a discovered case is its path below the literal directory prefix of the glob, without the extension.
`*` does not cross `/`, and `**` does.
Discovered cases follow the explicit ones and are sorted by manifest-relative path.
An `expectations` index maps a case ID or path to `expect`, `gap`, `waive`, `tags` and `budget`.
`expect_ext` reads the expected outcome from a file beside the case instead.
A `budget` holds only normative limits, and `call_depth` must be between 1 and 8192.

A domain is `"all"`, a corpus name, a `[domain.<name>]` name, or an inline predicate.
A case matches a predicate when it satisfies every key: `corpus`, `corpora`, `glob`, `globs`, `exclude_glob`, `regex`, `tags`, `any_tags`, `exclude_tags`, `shape`, `cases`, `any` and `all`.
Domains only select cases, so they reject `budget`, `expect` and every other case field.

A `[[subject]]` is one participant in the comparison.
A manifest without any evaluates every case on `core-eval`.
Its `role` is `spec` (the default), `oracle` or `object`.
A subject reports `n/a` for a case outside its domain, which does not fail the gate.
Every case must be in the domain of at least one `spec` subject.
`time_ms` limits a `kore-lean` batch or a `command` query, and `jobs` limits object and mutation workers.
`memory_mb` is accepted but not enforced.

`[coverage]`, `[mutations]`, `[fmt]`, `[proofs]` and `[review]` each take a `domain` that defaults to `"all"`.
Mutants are graded on `core-eval`, so `[mutations].domain` needs cases in the domain of that subject.
Cases outside `[review].domain` are not hashed and need no sign-off.

#### Declared gaps and stale pins

A `[[case]]` entry whose `expect` is not implemented yet declares the outcome it currently produces with `gap`.
An `[[end]]` rule with `incomplete = true` and a `prefix` classifies the projected outcomes that mark unimplemented behavior.

```toml
[[end]]
class = "incomplete"
prefix = "ok:unsupported:"
incomplete = true

[[case]]
id = "choice"
file = "corpus/choice.txt"
expect = "ok:done(1)"
gap = "ok:unsupported:t409-choice"
```

`gap = true` accepts any outcome of an `incomplete` rule.
A string accepts only that outcome, which must also match an `incomplete` rule when the manifest declares one.
Every leg in the domain must agree on the outcome.

| Determination | Condition | `--gate` |
| --- | --- | --- |
| `Holds` | The outcome matches `expect` and the entry has no pin. An expected `ok:unsupported:*` outcome holds. | passes |
| `Gap` | Every leg produces the declared gap. | passes unless `[hillclimb] fail_on_gaps = true` |
| `Waived` | The entry has `waive` and differs from `expect`. | passes |
| `XPass` | The outcome matches `expect` although the entry has `gap` or `waive`. The pin must be removed. | fails |
| `Failed` | Any other outcome, including a different ticket or a leg disagreement. | fails |

Each `Gap` appears in `--next`.
Only `Holds` cases earn coverage, obligation, refusal, mutation and property credit.
A pin covers every vector of its entry and becomes stale when no vector of the entry needs it.

A `[[property]]` fails when a member case is not `Holds`.
`waive = "<reason>"` on the property accepts that failure, and the waiver is an `XPass` once the property holds.

Law waivers in `REVIEW.toml` use the specification label and law name shown in the report.
Each waiver requires a nonempty reason.

```toml
[law_waivers]
"spec::identity_list" = "Reviewed pending the list induction proof"
```

### From one step to constant-time runs

Z3 checks `noninterference = "strict"` one step at a time.
To lift that contract in [Lean](../lean/kayo-prelude/KayoPrelude/Machine.lean), prove `StepNonInterferent R Obs EqPub` for the chosen machine relation.
Publicly related states must agree on `Obs`, and every step on either side must have a matching step on the other side that preserves `EqPub`.
The solver verdict alone does not supply this Lean proof.

`StepNonInterferent.terminal_iff` shows that related states agree on whether they can step.
`StepNonInterferent.stepsN` matches every finite run with one of exactly the same length, so a terminating run has a terminating match.
Given `Deterministic R`, `StepNonInterferent.same_steps` proves that any two terminal runs from related inputs take the same number of transitions and end in related states with equal observations.
`StepNonInterferent.to_noninterferent` forgets the counts and yields the existing `NonInterferent` property over `Star`.
For labeled transitions that determine both the event and successor, `StepEventNonInterferent.same_trace` proves equality of the entire event lists when matching steps preserve labels.
Constant time here measures machine transitions.
It gives no bound on the hardware time of a transition.
The [countdown example](../lean/kayo-prelude/KayoPrelude/Tests.lean) keeps a private bit and proves that either value takes exactly two steps from a public count of two.

## 5. Design Lineage, Inspirations & Rejected Alternatives

Preserved so future contributors and agents understand **what we drew from** and **why rejected alternatives were dropped**:

### Inspirations (What We Kept vs. Left Behind)
| Tradition / Prior Art | Kept in `kayo-lang` | Left Behind |
|---|---|---|
| **K Framework (Cell Multiplicity)** | Sub-machines, `Map<K, M>`, and `Pool<M>` live directly inside `tapes { ... }` (mirrors `<cell multiplicity="*" type="Map">`). | XML cell syntax and unencapsulated cross-cell mutation. |
| **Synchronous FRP (Conal Elliott, Lustre, Yampa)** | Explicit per-tick signal reads (zero ambient globals), glitch-free element-local loops, bounded cursor streams for multi-rate consumers (full history in offline `Trace<M>`), and dynamic entity collections (Yampa `pSwitch`). | Callback graphs (RxJS) and unbounded runtime history retention. |
| **Futhark SOACs & Bird–Meertens Formalism (BMF)** | Deterministic parallel stdlib combinators (`List::fold`, `List::filter_map`, `Map::map_step`, `Map::reduce_by_key` inspired by Futhark `reduce_by_index`) + `|>` pipe operator, with associative/commutative operators verifiable in Z3/Lean and BMF fusion. | Dense fixed-size GPU array restrictions. |
| **Bloom / Dedalus / LVars (CALM Theorem)** | Commutative fan-in reducers (`Map::reduce_by_key`) proving order independence across concurrent entity updates. | Monotonic-only state (by CALM, non-monotonic checks like `hp == 0` still sit behind sequential step boundaries). |
| **ECS (Bevy / Flecs)** | ID-keyed machine maps/pools in `tapes`, ordered frame stages in `step`, and element-local confluent loops staging outputs cleanly. | Pointer-aliasing archetype runtime machinery in the spec language. |
| **Kôika / Bluespec (ORAAT)** | Deterministic one-rule-at-a-time cycle schedules (`step cycle`) swappable via `refines` + `override step` (HW vs. zkVM batching without touching sub-machines). | Hardware-only bit-vector restrictions. |
| **Algebraic Effects & Interaction Trees (Plotkin & Pretnar '09, Xia et al. POPL '20 / Vellvm)** | One-shot (tail-resumptive) `effect` interfaces unifying internal sub-machine `handle` and external Wasm Component hooks, compiling cleanly to finite states / Rust traits / KORE hooks / Lean records. | Multi-shot delimited continuations (don't fit `#![no_std]` Rust/KORE/Z3 cleanly). |
| **Context-Aware Scanning (Van Wyk & Schwerdfeger GPCE '07 — Copper)** | Unified Tier A `LR(1)`-guided DFA scanning on `G_parse_str` across `CoreEval`, lossless `CST`, `Native` (`__kayo_scan_at`), and `Lean` (`Parser.lean` `dfaPrefix`/`parseStrLoop` over `ByteArray`) via closed `TokenDecoder` (`Str \| Bool \| Int(IntWidth)`), unified exact signed/hex int-token decoding (rejecting double signs), uniform zero-skip ASCII whitespace (including `\x0c`), and SSOT `grammar_has_slash_star_block_comment` unterminated `/*` rejection — eliminating `Vec<Vec<T>>` (`>>`) hacks, non-C token drift (floats, `$var`, `#`/`--` comments), and contextual keyword collisions with 100% static `LR(1)` decidability. (`G_lex` retains its tested C-like generic tokenization contract across all 4 legs; `Symbolic` `G_parse_str` migration off `GLex` is tracked as a follow-up.) | Global greedy regex lexing blind to parser state, hardcoded C-like pre-tokenizers in Native/Lean `G_parse_str`, and string-sniffed `/*` / double-sign integer heuristics. |
| **Finite-State Automata & Algebraic Regex Derivatives (Thompson '68, Brzozowski '64, Antimirov '96, Russ Cox / RE2 / `regex-automata`, Owens–Reppy–Turon JFP '09)** | Precompiled, bounded (`<= 4096` states), serializable byte-level `TokenDfa` / dense `[state * 256 + byte]` `FastDfa` tables emitted uniformly across `CoreEval`, `Native`, `Symbolic`, `Lean`, and the CST formatter (with lazy hybrid-DFA runtime fallback in `CoreEval` / `check.rs` when a valid portable token regex exceeds 4096 explicit DFA states, and fail-closed diagnostics on explicit AOT `TokenDfa` backends) — guaranteeing $O(n)$ backtracking-free scanning, zero ReDoS, and DFA-native token-merge, Purdom/negative witness synthesis, and multi-candidate hex unparse (`0x`/`0X`, sign-specific case, decimal fallback). For the pure-functional self-hosted `.kayo` → Lean 4 Meta-Spec (`semantics/kayo-regex/` and `eval_base.kayo`), **Antimirov partial derivatives** provide the executable algebraic matcher with 3-way parity against Rust `regex-automata`. | Backtracking PCRE/Oniguruma runtime engines inside generated targets, unbounded powerset state blowup, and regex string-sniffing heuristics. |
| **Data-Dependent Grammars & Layout Parsing (Yakker POPL '10, Iguana OOPSLA '15, P4DDG GPCE '25, Adams POPL '13, Vasudevan SLE '13)** | Stratified honest-class parsing: World-1 scanner `machine`s (Tier B) + built-in parameterized nonterminals & trailing `where { requires ...; }` guards unifying text & length-prefixed binary wire formats (Tier C) + bounded ambiguity checking. | Hardcoded compiler lexer attributes (`#[layout]`, `#[balanced]`) and silently breaking `LR(1)` guarantees. |
| **Rascal / SDF3 & Lossless CST Workbenches (Roslyn, Biome, Ruff, Tree-sitter, Pombrio PLDI '14 Resugaring, Visser Scope Graphs)** | `{Ty ","}+` separated-list syntax, unified Green/Red lossless CST with Roslyn/Biome trivia ownership, resilient format-on-broken-file + LSP `rangeFormatting`, automatic `Cst<T>` / `Span` provenance side-tables, and generic language workbench tooling (diagnostics/SARIF, `kayo fmt`, `kayo lsp`, `kayo inspect`, resugared debugging, scope-graph rename/nav, fuzzing, `kayo agent-pack`) generated from any `.kayo` spec. | Polluting every AST constructor with manual `span: Span` fields or writing one-off IDE/formatter/fuzzer glue per language. |
| **Tweag Topiary, Biome (`LineSuffix`), Ruff, Ormolu, `gofmt` / `zig fmt`, Spoofax `Box` & Diekmann–Tratt CPCT+ (OOPSLA '20)** | Two-axis formatter design: (1) **author-steered no-max-width layout** (`gofmt`/`zig fmt`) paired with structural `smashed-line` lints (`> 140` chars, opt-in `--expand-smashed`) and co-located World-2 `format { ... }` blocks inside `grammar` (stripped from World-1 `canon_core_grammar`), avoiding Wadler-Lindig/Oppen `Doc`-IR reflow and fragile comment-attachment heuristics around break points while generalizing across any Kayo DSL; (2) **Ormolu-inspired 6-part self-checking oracle enabled by default** (re-parse, token-spelling fidelity, AST equivalence on separator edits, comment-attachment fidelity, **verbatim `kayo-fmt: off..on` region byte fidelity**, and zero-alloc streaming `VerifySink` Pass-2 idempotence), made fast via one unified 3-stage streaming engine over `SyntaxArena` + embedded AOT `KLT3` tables (`kayo_lang_tables.bin`, `wasm32`-clean): **Stage 0** `ProdLayoutPlan` (precompiling balanced delimiters, brace kinds, statically verified steerable spans, and exact CFG `can_accept_trailing_sep` reachability), **Stage 1** streaming CST lowering (`OpSink` over 8-byte `Copy` `FmtOp` IR with 1-op peephole and zero intermediate `Vec<FmtOp>` allocation), and **Stage 2** single linear printer monomorphized over `Emit \| Verify \| LintOnly` with Biome-inspired `pending_trailing: TokenId`, **`zig fmt`/`gofmt`-style item-by-item linear trivia state machine + exhaustive `LeftBoundary`** over Roslyn-view `SyntaxArena` (flipping `kayo-fmt: off/on` at the exact `ArenaTrivia` item with zero scalar toggle summarization and zero retroactive `strip_one` newline patching, while keeping `O(1)` Roslyn leading/trailing views for `format_range`/`sort_imports`/future LSP), CRLF-safe trivia-only newline normalization, and `CleanIndexStore` CAS. | Wadler-Lindig / Oppen `max_width` `Doc`-IR reflow solvers and their comment-anchoring complexity, trusting the printer silently at runtime without semantic/verbatim verification, collapsing a token's leading/trailing trivia into a single scalar `fmt-off` bool or retroactive newline stripping, external Tree-sitter query files that drift on grammar renames, flat global-only spacing rules, inline `~`/`@nl` BNF noise, monolithic single-pass mutable formatter engines (~2,944 LOC deleted), retroactive `String::insert_str` patching, and competing style-configuration knobs (`FormatOptions`). |
| **Purdom '72, Tribble (Havrikov & Zeller ASE '19), Pottier LR(1) Error States & Lämmel Grammar Testing (2001)** | Shared deterministic `wasm32`-clean in-memory grammar verification engine (`lang::grammar_gen`) operating on `CompiledGrammarRuntime`, organized under a **3-tier verification ratchet** (Tier-0 compiler/`verify_core` static invariants → Tier-1 deterministic Purdom/Tribble/Metamorphic/Adversarial-Grammar-Schema engines → Tier-2 bounded normative/aesthetic corpus): Purdom '72 $k=1$ (`SHORT`/`PARENT_PATH` with whitespace-skip probing, skip-token/co-occurrence disambiguation, and `token_val` range validation), parent-child slot-checked precedence-prioritized Tribble $k=2$ (guaranteeing looser-inside-tighter `(a + b) * c` and associativity overrides), Pottier LR(1) reachable error-state + `NonAssocReject` + Lämmel boundary negatives + DFA non-accepting prefixes (including skip block comments), Tier A/B/C automatic grammar codec laws (L1–L4 using Van Wyk CST tokens for L3 + AST-first Tier C `Bytes`/`Str` + fail-closed `bijective`), Purdom-first `CoreDigestTable::transitive_closure`-sliced CAS-cached Tier-1/Tier-2 cross-leg grammar parity (`CoreEval == Native` + capped `Lean`), `GrammarLiteralClasses` SSOT across all 5 layers (`CoreEval`/`Native`/`Lean`/`Symbolic`/`Tooling`), family-balanced round-robin symmetric-Purdom grammar auto-mutants (`prec-swap`/`assoc-flip`/`ebnf-flip`/`drop-rule`, classified prior to resealing) with lazy baseline ASTs and Stage 1–3 distinguishability (`[narrowing]`/`[widening]`/`[ast-changing]`), pure-Rust `ToolingLayer` TextMate/Tree-sitter/highlights verifier wired directly into `--gate`, and strictly anti-anchored `--next` guidance (abstract BNF signatures + `[prec-interaction]`-prioritized `syntax_path` clusters; zero copy-pasteable dummy sentences; never credited toward `[coverage]`). | Hand-enumerating hundreds of synthetic disk fixtures, crediting synthetic probes as corpus coverage, leaking copy-pasteable dummy sentences into AI coverage prompts, hand-rolled wildcard IR slicers, or relying on unguided depth-bounded random fuzzing alone. |
| **Starstream** | Lexically scoped `handle` expressions and stateful composition over encapsulated sub-machines. | Stateless-only coordination scripts and stray top-level handlers. |
| **Céu (`pool`)** | `Pool<M>` dynamic spawning with automatic reclamation of `terminal` instances and lexical cleanup when an enclosing machine finishes `run`. | Imperative `par/or` + `await` trails (CPS/PC lowering hurts Lean 4 proofs & hillclimb mutations). |
| **Linear / Affine Types & Typestate** | Finite-state typestate tracking on `states` (no dependent types) + opt-in type-level `linear struct` / `affine struct` + named `discard(x)`. | Borrow-checker lifetimes across ordinary pure functions. |
| **Bytecode Alliance `wac` (Wasm Components)** | Unhandled yield bubbling (like `wac`'s `...`), WIT world generation, and plugging external polyglot Wasm Components via `wac-graph` / `wasm-encoder`. | Paying Canonical ABI copy overhead between internal `.kayo` sub-machines; raw `.wac`'s acyclic-only ceiling. |
| **CompCert / CakeML / Lean 4 Kernel** | Single span-free, structurally verified `CoreProgram` IR as the sole backend boundary (zero `ast::Expr` or `Span` in backends), plus an independent narrow pure-core oracle (`semantics/kayo-lang-ir/` consuming `kayo core dump`). | Duplicated per-backend AST walking / type-inference side-tables (`CodegenTypes`), or maintaining two monolithic full-language specs. |
| **Dafny / Lean / K Framework (Mathematical `Int`)** | Exact mathematical `Int = ℤ` across execution and proofs (small-inline + arbitrary-precision `#![no_std]` `kayo-native-rt`), separated cleanly from checked fixed-width machine integers (`U8`–`U256`, `I64`), Euclidean `/`/`%`, and homogeneous collections. | Checked `i128` silently approximating `ℤ`, implicit cross-width coercion, and heterogeneous numeric `Map`/`Set` keys. |
| **Lean 4 `Plausible` / QuickChick** | Zero-dependency randomized pre-proof falsification (`lean/kayo-plausible/`) wired directly into extracted Lean specs to falsify broken conjectures in milliseconds before proving. | Heavy Mathlib/Batteries dependencies in extracted proof packages. |
| **Grammar-Aware & Differential Fuzzing (STITCH++, Gramatron / Nautilus / LibAFL, Bolero, PerfFuzz, Csmith)** | `.kayo`-first differential fuzzing and seeded multi-backend + Z3 checking that feeds discovered witnesses directly back into `hillclimb.toml` corpora. | Disconnected per-language fuzzing DSLs or Rust-only fuzz targets that miss cross-backend divergence. |
| **Unison (Content-Addressed Code)** | Merkle-SCC structural hashing over `CoreProgram` with alpha-invariant local binders (`DefDigest { interface, semantic, transitive }`) enabling fine-grained early cutoff across build, audit, Z3, and Lean caches. | Storing source code inside an opaque hash database or anonymizing declaration names inside SCC skeletons (nominal `DeclKey`s + git-friendly `.kayo` files + `kayo fmt` keep diffs, errors, and reviews human-readable). |
| **Nix / Bazel / Adapton / Salsa / Racy-Git Indexing (Incremental Build & Query Systems)** | Mandatory `ToolchainId` cache keys (`pinned_exe_stat` + pinned-fd BLAKE3), $O(1)$ content-addressed blob stores with ref-table GC roots & RAII leases, sidecar `manifest.json` + write-if-changed emission, witness-backed early cutoff (`I`/`S`/`T` digests + `CaseDepSet`), and Git-style racily-clean `CleanIndexStore` (`FileStat` `(dev, ino, mtime, ctime, len)` + fail-closed `mtime < index_mtime` guard + lazy post-open `fstat` manifest exclusion caching). | Trusting bare cached pass/fail booleans without witnesses, `(mtime, len)`-only stat caches vulnerable to atomic replacement/coarse ticks, or running unleased background GC sweeps. |
| **Equivalence Modulo Inputs (Le et al., PLDI '14) & Delta Debugging (Zeller, `ddmin`)** | Spec-EMI dead-branch verification validating `CaseDepSet` soundness (including negative machine-rule dependencies) for conic mutation filtering, plus 1-shot in-memory semantic bisection (`audit::bisect`) isolating minimal breaking declaration sets without `git bisect`. | Blind random code deletion without coverage/dependency guidance, or git-commit-only bisection. |

### Rejected Alternatives (And Why)
- **Embedding global digests inside emitted KORE (`kayoDigest`), `Cargo.toml`, or `lakefile.lean`**: A single unrelated comment or sibling edit churned every generated artifact and defeated downstream build caches (`cargo`, `lake`); replaced by sidecar `manifest.json` files + write-if-changed emission.
- **`serde_json` hashing or wildcard enum match arms in canonical encoders**: Serialization-format quirks and `_ =>` arms silently dropped new AST/Core variants from digests; replaced by exhaustive, tag-framed streaming `CanonSink` encoders with `#[deny(clippy::wildcard_enum_match_arm)]` and `Span: !CanonEncode`.
- **Pulling `kayo-check` / `zstd-sys` into `kayo-dsl`**: Would break `wasm32-unknown-unknown` browser builds; solved with a storage-agnostic `ArtifactCache` trait in `kayo-cas-core` implemented by the on-disk `CasStore` behind the non-default `kayo-cas-core/store` feature, which only native crates (`kayo-check`, `kayo-cli`) enable.
- **Trusting bare cached booleans or sorting mutation killers by `wall_ms`**: Bare booleans hide verifier/cache regressions and `wall_ms` makes killer selection flaky across machines; replaced by full persisted witnesses, 1-eval `MutantKillWitness` re-verification, deterministic non-timing killer ordering, and `REVIEW.toml` v2 (`outcome_blake3` + `semantic_blake3` + orphan detection).
- **Merkle edge-deduplication in `kayo certify` and $O(n)$ per-step `Fin.cases` proof scripts**: Terminating deterministic traces have pairwise distinct configurations (0% dedup hits), while per-step `Fin.cases` scaled linearly in trace length; replaced by one generic $O(1)$ `KayoBridge.Trace.replayTrace_steps` lemma.
- **Treating Z3 unsat cores as standalone proof certificates or caching `Unknown`/`ToolError`**: Unsat cores are kept strictly for premises-only vacuity detection (refusing vacuously true laws), and Z3 CAS caches only `Proved` and `core_eval`-replayed `Refuted` verdicts — never `Unknown` or `ToolError`.
- **Monolithic `Spec/Types.lean` in modular Lean emission**: Any leaf struct/enum edit invalidated every generated Lean module; split by owning `.kayo` module into `Spec/<Module>.lean`.
- **Percentage cutoffs** obscure which obligation failed. Gates use concrete expectations, solver evidence and explicit review decisions. The report lists exact counts and `--next` identifies uncovered cases.
- **Checked `i128` `Int`, implicit cross-width coercion & heterogeneous numeric `Map`/`Set` keys**: Neither Rust, Lean, nor K supports heterogeneous numeric map keys or silent mixed-width arithmetic, and `i128` broke mathematical `ℤ` parity between Lean/Z3 and runtime execution; replaced by exact `Int = ℤ` (`kayo-native-rt`), explicit width conversions, and strictly homogeneous `Map`/`Set`.
- **Hardcoded C-like pre-tokenizers in Native & Lean (`Lexer.lean` / `__kayo_tokenize`)**: Pre-splitting source strings with a context-free C-like tokenizer caused silent divergence from `CoreEval`/`CST` on floats (in Lean), non-C regex tokens (`$var`, kebab-case), non-C skip comments (`#`/`--`), unterminated block comments, and co-occurring width-bounded tokens (`U8` vs `Int`); replaced on `G_parse_str` by generated Van Wyk context-aware DFA scanners operating directly over UTF-8 bytes in both Native and Lean (`Parser.lean` `dfaPrefix`/`parseStrLoop`).
- **Trusting the formatter printer without runtime verbatim-region verification**: Checking only AST/token/comment/idempotence invariants still allowed whitespace/newline loss inside `/* kayo-fmt: off */` blocks to pass silently; closed by adding verbatim-region byte fidelity as the 6th runtime oracle invariant.
- **Surface-AST side-tables (`CodegenTypes`) & duplicated backend AST walking**: Re-inferring types or walking raw `ast::Expr` independently in each backend caused recurring multi-leg drift; replaced by one sealed, span-free, structurally verified `CoreProgram` IR (`verify_core`) consumed by all 5 legs.
- **Raw AST fallback in Z3 `prove.rs`**: Translating unlowered AST expressions directly in the prover diverged from lowered backend semantics; Z3 proving lowers exclusively through closed `SmtIr` derived from `CoreProgram`.
- **Global `fresh_counter` & `Span` fields on Core IR**: Caused 1-line formatting or helper edits to churn thousands of emitted KORE/Lean lines and invalidate caches; replaced by span-free Core nodes and per-declaration `fresh_counter = 0`.
- **Isolated Rust unit tests as the default for language/checker bugs**: Rust-only unit tests exercise a single leg and miss self-hosted, Lean, KORE, and Native divergence; language, checker, and backend bugs default to `semantics/kayo-lang/corpus/` (and `.core` when pure-core) entries verified across all 5 legs.
- **Duplicating the full surface language in `semantics/kayo-lang-ir/`**: A second full-language specification would double maintenance churn; `semantics/kayo-lang-ir/` remains a narrow, independent pure-core oracle consuming serialized `kayo core dump` output.
- **CI workflows (`ci_policy = "banned"`)**: CI encourages delayed whack-a-mole checks instead of fast, deterministic, content-addressed local gates (`kayo hillclimb --gate`, `kayo review`).
- **Imperative `compose` keyword & `ComposeStmt` (`Assign` / `While` / `For` / mutable `step` / `run`)**: Split the language into two incompatible mental models (atomic Matching Logic `machine` vs. imperative `compose`), collapsed multi-step interactions into opaque steps for Z3/Lean/Trace/Whyline, and added ~5,600 LOC of parallel compiler code. Replaced by **unified hierarchical `machine` + pure value calls + one-shot `effect`s** (plus N-ary tuples).
- **Separate `extern hook` vs. internal sub-machine `handle`**: Duplicated capability abstractions; unified under one-shot `effect` so an unhandled `effect` binds directly to a Wasm Component / Rust trait hook and a handled `effect` binds to another Kayo `machine`.
- **Hardcoded lexer attributes (`#[layout]`, `#[balanced]`, `#[delimited]`)**: Whack-a-mole hacks that break on Lua `[==[...]==]`, Bash heredocs, and length-prefixed binary formats. Replaced by the Stratified Honest-Class Architecture (Context-Aware `LR(1)` + World-1 scanner `machine` + built-in data-dependent rules).
- **Overloading World-2 `emits` for World-1 runtime scanners**: Violated the strict World-1/World-2 boundary (`emit` is observer-only); Tier B scanners use ordinary World-1 `machine` states (`Scanning -> Ready(Tok)`) + `take()` pull rule.
- **Spreading `..Tokens;` inside `grammar` bodies & `args:Ty,+` punctuation**: Mixed lexical declarations into grammar blocks and looked visually ambiguous; replaced by unified `grammar Name : Source <-> Ast` (spreading `tokens` only inside `tokens`), no-space `var:NonTerm`, and Rascal/SDF3 `args:{Ty ","}+`.
- **Flat global-only formatting keywords, inline `~`/`@nl` BNF cues, or separate `format.kayo` files**: Global-only token spacing breaks on context-sensitive tokens (`.` in `x.y` vs `forall x. e`, `:` in `x: T` vs `items:KTopItem*`, symmetric `|` in `|x|` vs `a | b`); inline layout punctuation pollutes BNF readability; separate files hurt AI/human context locality. Replaced by co-located World-2 `format { ... }` blocks inside `grammar` (mirroring `precedence { ... }` and `#[highlight(...)]`) with constructor-scoped `in Ctor { ... }` overrides, stripped before World-1 `canon_core_grammar` hashing and empirically validated across `syntax.kayo`, KORE, and brace-free ML.
- **`hillclimb.toml` gating built-in language features**: Built-in grammar features (like data-dependent guards/parameters) work unconditionally; `hillclimb.toml` strictly enforces project-level class assertions (`grammar_class` lattice + `grammar_class_overrides`).
- **General typeclasses / unrestricted closures / mutable refs**: High 5-leg complexity that undermines Z3 decidability, Lean positivity, and KORE simplicity; keep the core language disciplined (N-ary tuples + `pub` yes; Haskell/Rust typeclass machinery no).
- **Separate `schedule` / `choreography` / `protocol` keywords**: Overlapping top-level constructs; unified under hierarchical `machine` + `states` + `effect`.
- **Floating participant fields outside `tapes { ... }`**: Redundant "global variable" state concept; placing sub-machines inside `tapes` unifies `..Group` spreads, `::init`, `law`, `query`, and Lean lenses.
- **Event-wired `sync a.emits -> b.rule`**: Overloaded passive observation (`emit`) with control flow and couldn't return synchronous values.
- **Top-level stray `handle` / static `on`**: Mixed implicit ambient execution with explicit rule execution.
- **Lingua Franca declarative `wire` (`->` / `~>`) & `step_wires()`**: Implicit DAG-root starts, awkward override interaction, and mismatched `kayo-lang`'s pattern-matched rules (which can fail to fire mid-chain).
- **Explicit phase barriers (`quiesce` / `settle ... dispatch`)**: Obscure jargon, manual barrier boilerplate, coarse lockstep for tight request/reply, redundant with pure rules + confluent SOACs.
- **Céu `par/or` + `await` trails & `par for` keyword**: Bad for Lean 4 proofs & hillclimb mutations; element-local loops are automatically confluent without a `par` keyword.
- **Magic `try_` rule prefix, `until`/`terminal when`, bare `drop;`, ad-hoc `group_reduce`, LINQ/SQL query keywords**: `try_` collides with user rule names (guarded rules simply return `Option<T>` under their exact name); `terminal when` patched around `wire`/`run` mismatch; bare `drop;` was ambiguous in nested blocks (replaced by named `discard(x)`); `|>` + Futhark stdlib SOACs beat ad-hoc keywords and 7-keyword LINQ syntax.
