# kayo-v2-showcase

A four-package Lean 4.37 refinement chain checked by `lake comparator --paranoid` on six kernels.

```toml
[[stage]]
id = 0
package = "packages/crypto-spec"
root = "CryptoSpec"
role = "root constant-time spec"

[[stage]]
id = 1
package = "packages/opt-ir"
root = "OptIrPkg"
role = "constant folding and dead-code elimination, allow_undef = { div_zero }"

[[stage]]
id = 2
package = "packages/batched-rv"
root = "BatchedRvPkg"
role = "two-instruction batched emulator, allow_undef = {}"

[[stage]]
id = 3
package = "packages/zk-air"
root = "ZkAirPkg"
role = "AIR trace verifier with a folded residual check"

[[sidecar]]
package = "packages/fri-sidecar"
root = "FriSidecar"
discharges = "ZkAirPkg.FriFoldingPremise"

[[premise]]
name = "CryptoSpec.HashROPremise"
status = "assumed"
form = "explicit hypothesis h_ro"
witness = "CryptoSpec.hashRO_satisfiable"

[[premise]]
name = "ZkAirPkg.FriFoldingPremise"
status = "proved"
proof = "FriSidecar.fri_folding"
```

## Model boundary

`Hash` is a parameter of every stage.
`HashROPremise H` states that `H` is injective on the domain-separated input type `HashIn`.
No stage defines or axiomatizes a hash function.

`disclosed H s = (s.env.pubIo, commitDigest H s.env.key)` is the root-owned projection.
Every other component of a state is secret.

Stage 0 returns `undef(div_zero)` when `pubIo.modulus = 0`.
`(stage0 H).absorbUB (· = divZeroCode)` is not non-interferent, because its chaos state emits arbitrary events.
Constant-time transfer therefore holds on `Sem.onDomain UBFree`, where `UBFree q` is `q.pubIo.modulus ≠ 0`.
`UBFreeOn.strip` derives the `onDomain` simulation from the same `SimUp` that proves the functional refinement.
The Stage 2 edge `BatchedRvPkg.edge` holds on the whole domain.

The Stage 3 verifier checks the AIR transition constraints on the witness rows directly.
It binds the claimed events and outcome shape through `H`, and binds the claimed result value through `foldCheck`.
`foldCheck α e o` accepts when `e ≡ 0` and `e + α·o ≡ 0` modulo `p = 65537`.
The challenge `α = 0` accepts a forged result value, so the bad set is `{0}` and `ε = 1/65537`.
`ProbRef` requires one bad set for all requests and all witnesses.
The verifier does not model a polynomial commitment scheme, proximity testing, or Fiat–Shamir.

`Sem.onDomain`, `Refines.onDomain`, `UBFreeOn`, and `NonInterferent.postLeak` are declared in `lean/kayo-prelude` (`KayoPrelude/Refine.lean`, `KayoPrelude/Leak.lean`).

`NonInterferent` compares the leak views of two `Sem.Run` observations.
The outcome kind (`ret`, `abort`, `call q`) is public.
The returned value and the abort code are not public.
`CryptoSpec.hashRO_satisfiable` proves `∃ H, HashROPremise H`, so the hypothesis `h_ro` is satisfiable.

## Gate

```bash
flock /tmp/kayo-v2-run/lake.lock env LEAN_NUM_THREADS=4 lake build
flock /tmp/kayo-v2-run/lake.lock env LEAN_NUM_THREADS=4 lake exe showcase-plausible
flock /tmp/kayo-v2-run/lake.lock env LEAN_NUM_THREADS=4 lake check --paranoid
flock /tmp/kayo-v2-run/lake.lock env LEAN_NUM_THREADS=4 lake comparator --config comparator-showcase.json --paranoid --json
```
