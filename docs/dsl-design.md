# `kayo-lang` Design Document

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
6. **Minimal Surface & Nestability**: Small orthogonal toolkit where every `compose` *is* a `machine` and can nest arbitrarily.

---

## 2. Core Design Invariants

1. **Pure, Simultaneous, Atomic `before => after` Rules**: State transitions match and rewrite named `tapes` atomically. Imperative mutation is banned.
2. **Textbook Three-Tape Separation**:
   - **`readonly` input tapes**: immutable per-run inputs (e.g. fork schedule, block header, MIR program table) — readable by any rule, statically forbidden from `=>`.
   - **Read-write work `tapes`**: mutable architectural state updated atomically by rules (with untouched tapes framed automatically).
   - **`emits E` write-only output tape**: append-only, fire-and-forget semantic event log (Solidity-style `emit`) never read back by rules, enabling `O(1)` streaming downstream.
   - **Consolidated `states { ... }` typestate (optional)**: when a machine declares explicit modes (`Running`, `WaitingJoypad { dst_reg: Reg }`, `Halted`), every rule must specify its `From -> To` transition, eliminating forgotten `halted: false` frame wildcards and generating a session-typed coroutine API for Rust/WASM hosts.
3. **`fn` Is Pure, First-Order, and Total by Default**: Exhaustive `match`, safe `Option`/`Result` builtins, opt-in `partial fn` for general recursion, and an optional `#[decreases(expr)]` measure attribute for non-structurally recursive total functions (lowering to Lean's `termination_by` / `WellFoundedRelation`). Inside `fn`, `?` propagates `Option::None` or `Result::Err`. Inside `rule` `where` blocks, `?` is allowed **only** on `Option` (match failure), never `Result`.
4. **Locked Cross-Backend Arithmetic & Pattern Semantics**:
   - Fixed-width integers (`U8`, `U16`, `U32`, `U64`, `I64`, `U256`) use **checked arithmetic by default** (`+`, `-`, `*`, `-x` refuse on overflow/underflow at runtime and emit Z3/Lean bounds obligations statically); `Int` is unbounded. Explicit `wrapping_add`/`wrapping_sub`/`wrapping_mul`, `saturating_*`, and `checked_* -> Option<T>` are provided for hardware ALU wrapping, clamped counters, and guarded rule updates.
   - Division and remainder by zero are total across all backends (`x / 0 = 0`, `x % 0 = x`).
   - Non-linear patterns (repeated variables in a pattern) lower to fresh linear binders plus explicit equality guards.
   - No global `fallback rule` / `[owise]`: use local `match` / `if-else` inside a rule, factored phases (e.g., `charge_gas` before `exec_*`), or pairwise disjoint guards.
   - No nested `SubMachine::run()` inside `.kayo` rules/fns: keeps equational functions (`\equals`) cleanly separated from transition rules (`\rewrites`).
5. **Strict Separation of Semantics vs. Downstream Observers**:
   - **World 1 (Semantics — affects machine digest & proofs)**: `struct` (including `linear struct` / `affine struct`), `enum`, `const`, `import`, `fn` / `partial fn` (with optional `#[decreases(expr)]`), `law`, `tapes`, `machine`, `compose`, `rule`, `step`, `run`, `extern hook`, `mapping <->` / `bits!`, `tokens`, `grammar`.
   - **World 2 (Downstream Trace Observers & Tests — cache-isolated, forbidden in `where`)**: `query f(trace: Trace<M>) -> T` and named `test name { ... }` blocks drive machines via `M::init({ ... })` + `.<input_rule>(arg)` / `.resume()` (manual stepping, 1-to-1 with `NativeLayer`) or `M::run({ ... }) [handle { StatePat => input_rule(arg) }]` (run-to-completion with mid-run effect handlers), without invalidating cached proofs or runs when edited. `test` blocks are ignored on `import`, and `M::init`/`M::run` are statically forbidden inside World 1.
6. **Single-AST Tooling & Concrete Syntax Generation**: Separate data (`struct`/`enum`) from binary encodings (`mapping <->`) and concrete textual syntax (`grammar`). Tagged `grammar` definitions drive parsing, lossless `unparse`, and generated syntax highlighters (Tree-sitter + TextMate) for `.kayo` itself and for every language specified in `kayo-lang`.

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
Containers: `Option<T>`, `Result<T, E>`, `List<T>`, `Map<K, V>`, `Set<T>`, `Pool<M>` (auto-keyed dynamic machine collection inside `tapes`), tuples `(A, B)`.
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

machine FastEvm refines Evm via project_fast {
    override rule exec_add { ... }
    remove rule exec_legacy;
}
```
- Reusable `tapes Group { ... }` compose commutatively via spread inside `tapes { ..GroupA, ..GroupB, local: U64 }` (statically disjoint — duplicate tape names are refused).
- Optional consolidated `states { Running, WaitingJoypad { dst_reg: Reg }, terminal Halted }` enforces explicit `rule r: From -> To { ... }` transitions on every rule (omitting the transition is statically refused), supports state-local payload fields and `terminal` halting states (reclaimed automatically by `Pool<M>`), exposes `step.state` (e.g. `Sm83::Halted`), and compiles to a zero-cost session-typed coroutine API (`init` / `resume` / state-specific methods) in `NativeLayer`.
- Clauses inside `where { ... }` evaluate top-to-bottom (`requires`, `let`), while `emit` commits atomically only if every guard succeeds.
- Input-driven rules (`rule recv_joypad(buttons: U8): WaitingJoypad { dst_reg } -> Running { ... }`) never fire implicitly; they are invoked explicitly by name either via manual stepping (`M::init({ ... }).apply_cmd(c)` / `.resume()`) or mid-run via an effect handler (`M::run({ ... }) handle { WaitingJoypad { dst_reg } => recv_joypad(40) }`).
- Symbolic nondeterminism is explicit: `unconstrained<T>()`.

### D. Content-Addressed Foreign Capabilities (`extern hook`)
```kayo
extern hook EvmCrypto {
    fn keccak256(data: Bytes) -> U256;
    law deterministic: forall d: Bytes. keccak256(d) == keccak256(d);
}
```
Every hook carries a BLAKE3 content digest over its signature and laws, binding Rust `trait EvmCryptoHooks`, **WebAssembly Components** (`[hooks.<Name>]` in `kayo.toml`, WIT-typed via `wasmtime 51` with `cranelift_nan_canonicalization(true)` on native and `pulley32` on `wasm32-unknown-unknown`), KORE `hooked-symbol`, and Lean hook records. Specs themselves also compile to standalone or composed Wasm Components (`kayo dsl build-component`, `kayo dsl compose-components`).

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

### F. Binary Codecs (`mapping <->` + `bits!`), Reusable `tokens` / `grammar`, and `test` Blocks
```kayo
mapping sm83_op : U8 <-> Op {
    0x00                     <-> Op::Nop,
    bits![1:2, dst:3, src:3] <-> Op::Ld { dst, src },
}

// Reusable lexical token bundle (composed via `..` spread, zero global K subsorting):
tokens CommonLex {
    #[skip]  Ws    = "[ \t\r\n]+",
             Num   : Int = "[0-9]+",
             Ident : Str = "[a-zA-Z_][a-zA-Z0-9_]*",
}

grammar Arith -> Expr {
    ..CommonLex;
    #[highlight(hex)] token Hex : Int = "0x[0-9a-fA-F]+";

    "(" a ")" => a;
    Hex(n)    => Expr::Lit(n);
    Num(n)    => Expr::Lit(n);
    Ident(x)  => Expr::Var(x);
    "-" a     => Expr::Neg(a);
    a "*" b   => Expr::Mul(a, b);
    a "+" b   => Expr::Add(a, b);
    a "-" b   => Expr::Sub(a, b);

    precedence {
        Expr::Neg;
        left Expr::Mul;
        left Expr::Add, Expr::Sub;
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
- `mapping <->` (both exact literals and `bits![val:width, field:width, ...]` bit-fields) generates `*_decode -> Option<T>`, `*_encode -> U8`, and a zero-`sorry` Lean roundtrip theorem.
- `tokens Group { ... }` bundles reusable regex-typed lexical tokens (`#[skip]`, `#[highlight(scope)]`, smart defaults) composed into any `grammar` via `..Group` (same spread idiom as `tapes { ..Group }`), keeping AST types free of K-style subsorting. Flat `syntax => AST;` grammar rules + a statically-checked, constructor-keyed `precedence { ... }` block (tightest → loosest, with `left`/`right`/`non_assoc`) generate parsers, lossless `unparse`, and editor syntax highlighters (`*_highlight`, Tree-sitter, TextMate) with zero `::=`, zero `%prec` hacks, and zero per-rule precedence attributes.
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
4. **Stateful Multi-Machine Composition (`compose` — Locked Design)**:
   - **Single unified `compose` construct**: replaces separate `schedule`, `choreography`, and `protocol` proposals, elaborating down to one Stage 0 `machine` so compositions nest arbitrarily and work uniformly across `refines`, `law`, `query`, `CoreEval`, `NativeLayer`, `SymbolicLayer`, and `LeanLayer`. (Use `compose` for shared-nothing systems like Foldiboy, Real-Time Battle, Wasm Component Model, Starstream, and ZK protocols; keep flat `machine` + `tapes { ..Group }` for genuinely shared mutable heaps like a Core Wasm 3.0 Store.)
   - **Sub-machines live directly inside `tapes { ... }`**: mirroring K Framework's nested cells & `Map` cell multiplicity, encapsulated sub-machines (`joypad: Joypad`, `players: Map<U64, Player>`, `projectiles: Pool<Projectile>`) live inside `tapes { ... }` with `..Group` spread support. Sub-machine internal tapes stay private at runtime (no implicit global state; `emit` remains strictly passive observation; unbounded tape history remains in offline `Trace<M>`), while `law` and `query(trace)` inspect `s.tapes.<name>` read-only.
   - **One execution model (`step` / `run` + lexical `handle`)**: explicit repeatable `step <name> { ... }` (overridable via `override step <name>` in `refines`) and finite sequential `run { ... }` (ending in `terminal Done`), composed with lexical `handle { StatePat => ... }` on `states`. No separate declarative `wire`, no explicit `quiesce`/`settle` barriers, no Céu `par/or` trails.
   - **Finite-state typestate & guard-aware rule calls**: finite-state dataflow tracks participant `states` statically (zero dependent types; 1-state machines always callable, `handle` arms narrowed, straight-line `run` transitions tracked, multi-state `Map` entries require `match`). Calling a rule uses its exact declared name (no `try_` prefix): total rules within `From` return `T`; guarded rules (`requires` or partial tape pattern) automatically return `Option<T>`.
   - **Dynamic ECS collections (`Pool<M>` + `terminal` states)**: `states { Flying, terminal Despawned }` marks permanently finished halting states (fitting `kayo-lang`'s Turing-machine imagery and distinct from paused `Waiting*` states). `Pool<M>` lives inside `tapes { ... }`, allocates deterministic canonical `U64` IDs on `Pool::spawn`, auto-prunes `terminal` members at step end, narrows element typestate to non-terminal states, and exposes clean `Pool::len(p)` / `Pool::entries(p)` queries (never leaking internal fields).
   - **Type-level delivery linearity (`linear struct` / `affine struct` / copyable)**: opt-in `linear struct` (must consume `= 1` time across all branches), `affine struct` (consume `≤ 1` time, never shared; explicit named `discard(x)`), and default copyable/broadcast `struct`. Propagates transitively through structs, tuples, options, and lists. Reading a *copyable* field (`hit.target`) borrows without consuming the enclosing resource, while reading a *linear/affine* field via `.field` is refused (`linear-field-borrow` — destructure the enclosing struct instead), and wildcard patterns (`let _ = asset;`, `..` omitting linear fields) are refused (`linear-unconsumed` / `affine-unconsumed`). Checked statically and erased cleanly before Stage 0 / Rust / Z3 / Lean 4.
   - **Futhark-style stdlib SOACs + `|>` pipe operator**: deterministic collection combinators (`List::filter_map`, `List::fold`, `Map::map_step`, `Pool::map_step`, `Pool::len`, `Pool::entries`, `Map::retain`, `Map::reduce_by_key`) paired with `|>` (`x |> f(a)` desugars to `f(x, a)`). Element-local `map_step` loops are automatically confluent (parallelizable in `NativeLayer` in canonical sorted key order, no `par` keyword), and `Map::reduce_by_key` operator commutativity/associativity is verifiable in Z3 / Lean 4. Nested `while` loops inside `compose` lower cleanly to recursive helpers, and `compose Name emits Ev` supports `emit ev;` statements lowered directly into Stage-0 event traces.
   - **Fused internal execution + polyglot `WAC` edges**: internal `.kayo` sub-machines compile fused into one `#![no_std]` memory (avoiding Canonical ABI copy overhead on hot loops), while external polyglot Wasm Components plug in cleanly at the boundary via `wac-graph` / WIT. *(Future tooling idea: visualize `kayo-lang` machines & compositions interactively as Turing machines with tapes, heads, and `terminal` states.)*

### H. Stateful Multi-Machine Composition (`compose`), `Pool<M>`, Linearity & `|>` SOACs
```kayo
// 1. Hardware -> zkVM schedule refinement (sub-machines live in `tapes { ... }`):
tapes GbDevices { cpu: Sm83, bus: Bus, timer: Timer, ppu: Ppu }

compose HardwareGb {
    tapes { ..GbDevices }
    step cycle {
        cpu.mcycle() handle {
            WaitingMem { addr } => cpu.recv_mem(bus.read(addr)),
        };
        timer.tick(4);
        ppu.tick(4);
    }
}

compose ZkBatchedGb refines HardwareGb via project_gb {
    override step cycle {
        let m = cpu.instr() handle {
            WaitingMem { addr } => cpu.recv_mem(bus.read(addr)),
        };
        timer.tick(m * 4);
        ppu.tick(m * 4);
    }
}

// 2. ECS dynamic collections (`Pool<M>` + `terminal`), `affine` + `discard(x)`, & `|>` SOACs:
compose Battle {
    tapes {
        joypad:      Joypad,
        players:     Map<U64, Player>,
        projectiles: Pool<Projectile>,   // auto-IDs + auto-prunes `terminal Despawned`
        score:       Score,
    }
    step frame {
        let mask = joypad.poll();
        let hits = Pool::map_step(projectiles, (_, proj) => proj.advance(100, 1));
        let dmg_by_target = hits
            |> List::filter_map((_, h) => h)
            |> Map::reduce_by_key(h => h.target, 0, (acc, h) => acc + h.dmg);
        for (target, dmg) in dmg_by_target {
            match (Map::get_mut(players, target)) {
                Option::Some(p) => match (p) {
                    Player::Alive => if (p.take_damage(dmg)) { score.add_kill(); },
                    Player::Dead  => discard(dmg),
                },
                Option::None => discard(dmg),
            }
        }
    }
}

// 3. Finite sequential lifecycle / multi-party script (finite-state typestate, zero re-assertions):
compose SigmaProtocol {
    tapes { p: Prover, v: Verifier }
    run {
        let com  = p.compute_commit();        // Init -> Committed
        let chal = v.sample_challenge(com);   // Init -> Challenged
        let prf  = p.compute_proof(chal);     // Committed -> Proved
        if (v.verify(com, chal, prf)) { p.accept(); } else { p.reject(); }
    }
}
```

---

## 4. Verification, Conformance & Bootstrap Architecture

`kayo-lang` compiles a single `.kayo` / `kayo.toml` source of truth through one sealed `CoreProgram` IR into four sibling legs verified differentially against each other and against external reference oracles:

```text
  .kayo / kayo.toml  ──►  CoreProgram (World-1 BLAKE3 digest)
                             │
        ┌────────────────────┼────────────────────┬────────────────────┐
        ▼                    ▼                    ▼                    ▼
    CoreEval            NativeLayer         SymbolicLayer          LeanLayer
  (reference IR)     (Rust / Wasm Comp.)   (KORE + Wasmtime)     (Lean 4.37.0)
        │                    │                    │                    │
        └────────────────────┴────────────────────┴────────────────────┘
                                      │
          kayo hillclimb <dir>    (unified parity, coverage, mutations, proofs, --next, --gate, --html/--serve)
          kayo review <dir>       (content-hashed BLAKE3 sign-offs & waivers in REVIEW.toml)
          kayo check <dir>        (fast inner-loop check + optional --mutations MUTATIONS.toml)
          kayo build <spec>       (Native, Wasm Component, KORE, Lean 4, WIT, VS Code & Neovim bundles)
```

1. **Zero K compiler bloat in `kayo` (100% Self-Hosted)**: `kayo-lang` specifies itself in `semantics/kayo-lang/spec/` (`kayo.toml` + `ast.kayo`, `syntax.kayo`, `helpers.kayo`, `check.kayo`, `eval_base.kayo`, `eval.kayo`, `main.kayo`) with an `LR(1)`-unambiguous grammar, full static checker, and operational semantics verified against `crates/kayo-dsl` via `semantics/kayo-lang/hillclimb.toml` and `MUTATIONS.toml` — zero `.k` dependency.
2. **The corpus *is* the contract**: `semantics/kayo-lang/corpus/` contains small, readable `.kayo` programs (101 positive + negative refusal cases covering core expressions, machines, `compose`, `Pool<M>`, `linear`/`affine`, `|>` SOACs, and multi-nonterminal grammars) covering every agreed construct and edge case, paired with 47 live `MUTATIONS.toml` misunderstandings. External language specifications use the exact same `hillclimb.toml` + `MUTATIONS.toml` workflow through `kayo hillclimb` and `kayo check` against live reference oracles (`wasmtime`, `rustc`, Ethereum JSON state tests, or any JSONL `--oracle` command).
3. **Preserves `ARCHITECTURE.md` `C-01` & `C-06`**: `kayo-symbolic` remains strictly symbolic; in-repo tests check general language invariants and public specifications. Stage-2 certified KORE semantics lives in `kore-in-lean/`, with Stage-3 connecting `kayo-dsl` to `KoreLean.Bridge.Presentation`.

---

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
| **Starstream & Algebraic Effects** | Sequential `run { ... }` coordination scripts + lexically scoped `handle` on `states`. | Stateless-only coordination scripts (our `compose` is stateful) and stray top-level handlers. |
| **Céu (`pool`)** | `Pool<M>` dynamic spawning with automatic reclamation of `terminal` instances and lexical cleanup when an enclosing `compose` finishes `run`. | Imperative `par/or` + `await` trails (CPS/PC lowering hurts Lean 4 proofs & hillclimb mutations). |
| **Linear / Affine Types & Typestate** | Finite-state typestate tracking on `states` (no dependent types) + opt-in type-level `linear struct` / `affine struct` + named `discard(x)`. | Borrow-checker lifetimes across ordinary pure functions. |
| **Bytecode Alliance `wac` (Wasm Components)** | Unhandled yield bubbling (like `wac`'s `...`), WIT world generation, and plugging external polyglot Wasm Components via `wac-graph` / `wasm-encoder`. | Paying Canonical ABI copy overhead between internal `.kayo` sub-machines; raw `.wac`'s acyclic-only ceiling. |

### Rejected Alternatives (And Why)
- **Separate `schedule` / `choreography` / `protocol` keywords**: Overlapping top-level constructs; unified under stateful `compose` + existing `states`/`handle`.
- **Floating participant fields outside `tapes { ... }`**: Redundant "global variable" state concept; placing sub-machines inside `tapes` unifies `..Group` spreads, `::init`, `law`, `query`, and Lean lenses.
- **Event-wired `sync a.emits -> b.rule`**: Overloaded passive observation (`emit`) with control flow and couldn't return synchronous values.
- **Top-level stray `handle` / static `on`**: Mixed implicit ambient execution with explicit `step`/`run` execution.
- **Lingua Franca declarative `wire` (`->` / `~>`) & `step_wires()`**: Implicit DAG-root starts, awkward override interaction with `run`, and mismatched `kayo-lang`'s pattern-matched rules (which can fail to fire mid-chain).
- **Explicit phase barriers (`quiesce` / `settle ... dispatch`)**: Obscure jargon, manual barrier boilerplate, coarse lockstep for tight request/reply, redundant with `step`/`run` + confluent loops.
- **Céu `par/or` + `await` trails & `par for` keyword**: Bad for Lean 4 proofs & hillclimb mutations; element-local loops are automatically confluent without a `par` keyword.
- **Magic `try_` rule prefix, `until`/`terminal when`, bare `drop;`, ad-hoc `group_reduce`, LINQ/SQL query keywords**: `try_` collides with user rule names (guarded rules simply return `Option<T>` under their exact name); `terminal when` patched around `wire`/`run` mismatch; bare `drop;` was ambiguous in nested blocks (replaced by named `discard(x)`); `|>` + Futhark stdlib SOACs beat ad-hoc keywords and 7-keyword LINQ syntax.
