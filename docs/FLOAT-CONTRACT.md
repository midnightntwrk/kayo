# Kayo Floating-Point Contract (`kayo-hooks` KORE `FLOAT.*` & `kayo-lang` `F32`/`F64`)

This document states the exact behavioral contract guaranteed by:
1. The shared arbitrary-precision `FLOAT.*` pure engine in [`kayo-hooks::float_exact`](../crates/kayo-hooks/src/float_exact.rs) (dispatched from `kayo-symbolic`'s thin KORE `ReadingPolicy` adapter in [`hooks_eval.rs`](../crates/kayo-symbolic/src/native/hooks_eval.rs)).
2. The deterministic IEEE-754 `F32` / `F64` language primitives in `kayo-lang` ([`semantics/kayo-lang/spec/`](../semantics/kayo-lang/spec/), [`semantics/kayo-lang-ir/spec/`](../semantics/kayo-lang-ir/spec/), [`kayo-native-rt::float`](../crates/kayo-native-rt/src/float.rs), [`KayoPrelude/Float.lean`](../lean/kayo-prelude/KayoPrelude/Float.lean), KORE symbolic runtime, and Z3 `FloatingPoint` SMT-LIB2 encoder).

Semantics definitions (such as `semantics/kore/kore-float.k`) may rely on host `FLOAT.*` evaluation **only** within the format box, rounding guarantees, and special-value rules specified below.

---

## 1. Architecture & Global Guarantees

- **100% Pure Rust, `wasm32-unknown-unknown` clean, zero `unsafe`, zero FFI**: all arithmetic is implemented over arbitrary-precision integers (`num_bigint::BigUint` / `BigInt`) with no dependence on host `libm` or binary64 (`f64`) intermediates.
- **Single Rounding (Zero Double Rounding)**: every operation that returns a floating-point datum rounds the exact mathematical real value **once** directly into the target IEEE 754 format `(precision, exp_bits)` using **`roundNearestTiesToEven`**. Intermediate binary64 rounding is never performed, including for precisions strictly below 53 (e.g. `p52x11`, `p40x8`, `p24x8`) and above 53 (e.g. `p64x15`, `p113x15`, `p16384x17`).
- **Provably Correct Transcendentals**: transcendental hooks (`sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `atan2`, `exp`, `log`, `pow`) and high-degree irrational roots use rigorous closed fixed-point interval arithmetic `[lo / 2^W, hi / 2^W]` with **Ziv's adaptive precision refinement** (starting at `precision + 44` bits and doubling guard bits up to `precision + 4096` bits). A datum is returned **only** after both interval endpoints round to the **identical** IEEE 754 datum in the target format (and agree on sign), providing a constructive proof of correct nearest-even rounding.
- **Canonical KORE Output Spelling**:
  - Special values: `NaNp<P>x<E>`, `Infinityp<P>x<E>`, `-Infinityp<P>x<E>`, `0.0p<P>x<E>`, `-0.0p<P>x<E>`.
  - Finite values with canonical odd representation `(-1)^s * m * 2^e`: exact non-scientific decimal within the spelling box (`fSpellBox`: magnitude up to `M <= 20` / `|e| <= 24000`), and round-trip-exact scientific notation (`1.0e+1000000001p53x11` for extreme overflow magnitudes) outside it.
  - `STRING.floatFormat` uses arbitrary-precision `ExactFloat::format_mpfr` directly with zero `f64` truncation and explicit `HostRefused` refusal on extreme width/precision requests outside the host box.

---

## 2. Host Format Boxes & Refusal Policy

IEEE-like formats `(P, E)` support general `P >= 2, E >= 2` as well as thin formats (`P >= 1, E >= 1`) in exact decimal parsing and canonicalization (`UnruledP1Tie` left symbolic when `P = 1` tie-breaking is unspecified by KORE). Standard host boxes (`emax = 2^(E-1) - 1`, `emin = 1 - emax`, `min_subnormal_exp = emin - P + 1`):

| Box | Precision `P` | Exponent Bits `E` | Applies To |
|---|---|---|---|
| **Metadata Box** | `P >= 2` | `2 <= E <= 62` | `FLOAT.precision`, `FLOAT.exponentBits`, `FLOAT.isNaN` |
| **Exact / Rational Box** | `2 <= P <= 16384` | `2 <= E <= 17` (`emax <= 65535`) | `add`, `sub`, `mul`, `div`, `rem`, `int2float`, `rat2float`, `round`, `float2int`, `ceil`, `floor`, `trunc`, `abs`, `neg`, `min`, `max`, `eq`, `lt`, `le`, `gt`, `ge`, `exponent`, `sign`, `maxValue`, `minValue`, direct `root`, exact-power `pow` |
| **Transcendental / Ziv Box** | `2 <= P <= 1024` | `2 <= E <= 17` | `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `atan2`, `exp`, `log`, general irrational `pow`, high-degree irrational `root` (`n * (P + 6) > 131072`) |

### Out-of-Box, Domain Error, and Symbolic Rules

- **`HookEval::HostRefused`**: returned when concrete arguments are syntactically valid and domain-valid but exceed a host capacity bound:
  - Format `(P, E)` outside the applicable box (`P > 16384`, `E > 17`, or `P > 1024` for transcendentals);
  - `FLOAT.float2int` whose truncated integer exceeds `2^24` bits;
  - `FLOAT.sin` / `FLOAT.cos` / `FLOAT.tan` with binary exponent `floor(log2(|x|)) > 16384` (Payne-Hanek range-reduction bound);
  - Ziv refinement failing to separate a Table-Maker's Dilemma bracket within `4096` guard bits.
- **`HookEval::Symbolic`**: returned whenever:
  - Any operand is non-concrete (symbolic) or not a valid float literal;
  - A binary arithmetic/transcendental hook receives operands of **different** formats;
  - An operation's IEEE result is `NaN` (except `FLOAT.min`/`FLOAT.max` on two `NaN`s of the same format, which returns `NaNp<P>x<E>`);
  - `FLOAT.min` / `FLOAT.max` compares `+0.0` against `-0.0` of the same format;
  - `FLOAT.atan2(±0.0, ±0.0)`;
  - `FLOAT.exp(±Infinity)` when the hooked KORE symbol is neither `total` nor `functional`;
  - `FLOAT.maxValue(1, E)` with `E >= 1` (thin `p = 1` format).
- **Domain Error (`Bottom` for partial symbols, `Symbolic` for `total`/`functional` symbols)**:
  - Invalid format fields (`P < 2` or `E < 2` or `E > 62`, except `maxValue(1, E)` and `round(±Inf, P >= 2, E >= 1)`);
  - `FLOAT.rat2float` with denominator `0`;
  - `FLOAT.root` with non-positive degree `n <= 0`.

---

## 3. Per-Hook Contract Specification

### 3.1 Format & Metadata Queries

| Hook | Signature | Box | Method & Guarantee | Special Values |
|---|---|---|---|---|
| `FLOAT.precision` | `(Float) -> Int` | Metadata | Exact `P` from format suffix. | Works on all literals including `NaN`, `±Inf`, `±0.0`. |
| `FLOAT.exponentBits` | `(Float) -> Int` | Metadata | Exact `E` from format suffix. | Works on all literals including `NaN`, `±Inf`, `±0.0`. |
| `FLOAT.isNaN` | `(Float) -> Bool` | Metadata | Exact `true` iff literal is `NaN`; falls back to symbolic class inference. | Finite/infinite/zero literals always return `false`. |
| `FLOAT.sign` | `(Float) -> Bool` | Exact | Exact sign bit (`true` iff negative). | `sign(-0.0) = true`, `sign(+0.0) = false`, `sign(NaN) = false`. |
| `FLOAT.exponent` | `(Float) -> Int` | Exact | Exact unbiased IEEE exponent: `floor(log2(|x|))` for normals, `emin - 1` for subnormals and `±0.0`, `emax + 1` for `±Inf`. | `NaN` -> `Symbolic`. |
| `FLOAT.maxValue` | `(Int, Int) -> Float` | Exact | Exact largest finite datum `(2^P - 1) * 2^(emax - P + 1)`. | `P = 1, E >= 1` -> `Symbolic`; other invalid `(P, E)` -> domain error. |
| `FLOAT.minValue` | `(Int, Int) -> Float` | Exact | Exact smallest positive subnormal `2^(emin - P + 1)`. | Invalid `(P, E)` -> domain error. |

### 3.2 Exact Conversions & Format Rounding

| Hook | Signature | Box | Method & Guarantee | Special Values |
|---|---|---|---|---|
| `FLOAT.int2float` | `(Int, Int, Int) -> Float` | Exact | Exact single rounding (`roundNearestTiesToEven`) from `BigInt` via bit + trailing-zeros sticky bit (`O(1)` extra memory). | `0 -> +0.0`; overflow -> `±Infinity`. |
| `FLOAT.rat2float` | `(Int, Int, Int, Int) -> Float` | Exact | Exact single rounding (`roundNearestTiesToEven`) of `numer / denom` via `BigUint` division + exact `2 * rem` comparison. | `denom == 0` -> domain error; `numer == 0` -> `+0.0`; overflow -> `±Infinity`; underflow -> `±0.0` preserving quotient sign. |
| `FLOAT.round` | `(Float, Int, Int) -> Float` | Exact | Exact single rounding (`roundNearestTiesToEven`) from source dyadic to target `(P, E)`. | `NaN` -> `Symbolic`; `±Inf` with `P >= 2, E >= 1` (within box) -> `±InfinitypPxE`; `±0.0` preserves sign; overflow -> `±Infinity` preserving sign; underflow of a nonzero finite operand to zero preserves operand sign (`+0.0` for positive operands, `-0.0` for negative operands, matching IEEE 754). |
| `FLOAT.float2int` | `(Float) -> Int` | Exact | Exact truncation toward zero (`BigUint` shift). | `NaN`, `±Inf` -> `Symbolic`; `|x| < 1` -> `0`; result `> 2^24` bits -> `HostRefused`. |

### 3.3 Unary Algebraic & Integer-Rounding Operations

| Hook | Signature | Box | Method & Guarantee | Special Values |
|---|---|---|---|---|
| `FLOAT.abs` | `(Float) -> Float` | Exact | Exact sign clear. | `NaN` -> `Symbolic`; `abs(-0.0) = +0.0`; `abs(-Inf) = +Inf`. |
| `FLOAT.neg` | `(Float) -> Float` | Exact | Exact sign flip. | `NaN` -> `Symbolic`; `neg(+0.0) = -0.0`; `neg(-0.0) = +0.0`. |
| `FLOAT.ceil` | `(Float) -> Float` | Exact | Exact integer ceiling in `self.format` (`+Infinity` if integer overflows `emax`), matching IEEE 754 `roundToIntegralTowardPositive`. | `NaN` -> `Symbolic`; `±Inf` -> `±Inf`; `±0.0` -> `±0.0`; zero results preserve operand sign (`ceil(x) = -0.0` for `-1 < x < 0`, including `-0.5` and `-minValue`; note `kk:t247` leaves zero's sign unspecified while the host deterministically preserves operand sign). |
| `FLOAT.floor` | `(Float) -> Float` | Exact | Exact integer floor in `self.format` (`-Infinity` if integer overflows `emax`), matching IEEE 754 `roundToIntegralTowardNegative`. | `NaN` -> `Symbolic`; `±Inf` -> `±Inf`; `±0.0` -> `±0.0`; zero results preserve operand sign (`floor(x) = +0.0` for `0 < x < 1`, including `+0.5` and `+minValue`; note `kk:t247` leaves zero's sign unspecified while the host deterministically preserves operand sign). |
| `FLOAT.trunc` | `(Float) -> Float` | Exact | Exact truncation toward zero in `self.format`, matching IEEE 754 `roundToIntegralTowardZero`. | `NaN` -> `Symbolic`; `±Inf` -> `±Inf`; `±0.0` -> `±0.0`; zero results preserve operand sign (`trunc(x) = +0.0` for `0 < x < 1`, `trunc(x) = -0.0` for `-1 < x < 0`, including `±0.5` and `±minValue`; note `kk:t247` leaves zero's sign unspecified while the host deterministically preserves operand sign). |

### 3.4 Comparisons & Min/Max

| Hook | Signature | Box | Method & Guarantee | Special Values |
|---|---|---|---|---|
| `FLOAT.eq` | `(Float, Float) -> Bool` | Exact | Exact mathematical comparison across arbitrary formats (`+0.0 == -0.0` is `true`). | Either `NaN` -> `false`. |
| `FLOAT.lt` | `(Float, Float) -> Bool` | Exact | Exact mathematical `<` across arbitrary formats. | Either `NaN` -> `false`. |
| `FLOAT.le` | `(Float, Float) -> Bool` | Exact | Exact mathematical `<=` across arbitrary formats. | Either `NaN` -> `false`. |
| `FLOAT.gt` | `(Float, Float) -> Bool` | Exact | Exact mathematical `>` across arbitrary formats. | Either `NaN` -> `false`. |
| `FLOAT.ge` | `(Float, Float) -> Bool` | Exact | Exact mathematical `>=` across arbitrary formats. | Either `NaN` -> `false`. |
| `FLOAT.min` | `(Float, Float) -> Float` | Exact | Exact IEEE `minNum` (returns non-`NaN` operand when one is `NaN`). | Both `NaN` (same format) -> `NaN`; `+0.0` vs `-0.0` -> `Symbolic`; unequal-format equal values or mixed-format `NaN` -> `Symbolic`. |
| `FLOAT.max` | `(Float, Float) -> Float` | Exact | Exact IEEE `maxNum` (returns non-`NaN` operand when one is `NaN`). | Same rules as `FLOAT.min`. |

### 3.5 Binary Rational Arithmetic & Exact Remainder

All hooks below require `lhs.format == rhs.format` (otherwise `HookEval::Symbolic`) and return `HookEval::Symbolic` whenever the IEEE result is `NaN`.

| Hook | Signature | Box | Method & Guarantee | Special Values |
|---|---|---|---|---|
| `FLOAT.add` | `(Float, Float) -> Float` | Exact | Exact dyadic alignment (with `O(1)` exponent-gap short-circuit for `gap > P + 4`) + single `roundNearestTiesToEven`. | `(+Inf) + (-Inf)` -> `Symbolic`; `(-0.0) + (-0.0) = -0.0`; `x + (-x) = +0.0`. |
| `FLOAT.sub` | `(Float, Float) -> Float` | Exact | Exact `add(lhs, neg(rhs))` + single `roundNearestTiesToEven`. | `(+Inf) - (+Inf)` -> `Symbolic`; `x - x = +0.0`. |
| `FLOAT.mul` | `(Float, Float) -> Float` | Exact | Exact `BigUint` product `sa * sb` at `ea + eb` + single `roundNearestTiesToEven`. | `0 * Inf` -> `Symbolic`; sign is XOR of operand signs. |
| `FLOAT.div` | `(Float, Float) -> Float` | Exact | Exact rational `sa / sb` at `ea - eb` + single `roundNearestTiesToEven`. | `0 / 0`, `Inf / Inf` -> `Symbolic`; finite / `±0.0` -> `±Inf`; sign is XOR. |
| `FLOAT.rem` | `(Float, Float) -> Float` | Exact | Exact IEEE 754 `remainder(x, y) = x - n * y` where `n = roundNearestTiesToEven(x / y)`. Uses `modpow` modulo `2 * my` when `ex > ey` (`O(log(ex - ey))` time, exact parity for ties). | `±Inf % y`, `x % ±0.0` -> `Symbolic`; `x % ±Inf = x`; exact `0` remainder preserves `lhs` sign. |

### 3.6 Exact & High-Degree N-th Root

| Hook | Signature | Box | Method & Guarantee | Special Values |
|---|---|---|---|---|
| `FLOAT.root` | `(Float, Int) -> Float` | Exact (direct); Ziv (`n * (P + 6) > 131072`) | 1. Exact power-of-2 reduction when `m == 1` and `n \| e`. 2. Exact `BigUint::nth_root` + exact sticky bit (`r^n < scaled`) + single `roundNearestTiesToEven` whenever `n * (P + 6) <= 131072` (binary64 up to `n = 2221`). 3. Provable asymptotic-to-1 bound for huge `n` (e.g. `10^30`). 4. Ziv's `exp(ln(|x|) / n)` for intermediate high degrees. | `n <= 0` -> domain error; `NaN` -> `Symbolic`; negative `x` with even `n` -> `Symbolic`; `root(±0.0, n) = ±0.0` (preserves operand sign); `root(+Inf, n) = +Inf`; `root(-Inf, odd n) = -Inf`. |

### 3.7 Correctly Rounded Transcendentals (Ziv's Strategy)

All transcendental hooks require `2 <= P <= 1024`, `2 <= E <= 17`, return `HookEval::Symbolic` on `NaN` results or mismatched binary formats, and guarantee **provably correct single rounding (`roundNearestTiesToEven`)** via closed interval arithmetic + Ziv refinement.

| Hook | Signature | Method & Range Reduction | Special Values |
|---|---|---|---|
| `FLOAT.sin` | `(Float) -> Float` | Payne-Hanek exact range reduction modulo `pi/2` (for `log2(|x|) <= 16384`) + argument halving + Taylor + double-angle + Ziv. Fast `O(1)` tiny-`|x|` short-circuit. | `sin(±0.0) = ±0.0`; `sin(±Inf)` -> `Symbolic`. |
| `FLOAT.cos` | `(Float) -> Float` | Same Payne-Hanek + halving + Taylor + double-angle + Ziv. | `cos(±0.0) = 1.0`; `cos(±Inf)` -> `Symbolic`. |
| `FLOAT.tan` | `(Float) -> Float` | Exact interval quotient `sin(x) / cos(x)` from Payne-Hanek reduced angle + Ziv. | `tan(±0.0) = ±0.0`; `tan(±Inf)` -> `Symbolic`. |
| `FLOAT.asin` | `(Float) -> Float` | Zero-cancellation `atan(x / sqrt((1 - |x|)(1 + |x|)))` + half-angle reduction + Ziv. | `asin(±0.0) = ±0.0`; `asin(±1.0) = ±pi/2`; `|x| > 1` -> `Symbolic`. |
| `FLOAT.acos` | `(Float) -> Float` | Zero-cancellation `2 * atan(sqrt((1 - x)/(1 + x)))` for `x > 0`, `pi - acos(|x|)` for `x < 0` + Ziv. | `acos(1.0) = +0.0`; `acos(±0.0) = pi/2`; `acos(-1.0) = pi`; `|x| > 1` -> `Symbolic`. |
| `FLOAT.atan` | `(Float) -> Float` | `pi/2 - atan(1/|x|)` for `|x| > 1`; 6-step half-angle reduction `atan(u) = 2 * atan(u / (1 + sqrt(1 + u^2)))` + Taylor + Ziv; relative-precision path for tiny `|x|`. | `atan(±0.0) = ±0.0`; `atan(±Inf) = ±pi/2`. |
| `FLOAT.atan2` | `(Float, Float) -> Float` | 4-octant exact rational ratio `|y|/|x|` or `|x|/|y|` + `atan` + quadrant adjustment (`pi`, `pi/2`), with relative-precision tiny-ratio path preserving subnormal accuracy. | `atan2(±0.0, ±0.0)` -> `Symbolic`; handles all `±0.0` / `±Inf` quadrant combinations per IEEE 754. |
| `FLOAT.exp` | `(Float) -> Float` | Range reduction `x = k * ln(2) + r` (`|r| <= ln(2)/2`) + 8-step halving + Taylor + squaring + Ziv. Fast `O(1)` overflow/underflow/tiny-`|x|` bounds. | `exp(±0.0) = 1.0`; `exp(+Inf) = +Inf` / `exp(-Inf) = +0.0` (when symbol is `total`/`functional`, else `Symbolic`). |
| `FLOAT.log` | `(Float) -> Float` | Zero-cancellation relative-precision `2 * atanh(d / (2 + d))` near `x = 1`; `x = f * 2^k` + 5-step `sqrt` halving + `atanh` Taylor + `k * ln(2)` + Ziv. | `log(1.0) = +0.0`; `log(±0.0) = -Inf`; `log(+Inf) = +Inf`; `x < 0` -> `Symbolic`. |
| `FLOAT.pow` | `(Float, Float) -> Float` | 1. Exact power-of-2 base `2^(ex * y)`. 2. Exact `2^k`-th root reduction when `ey < 0` and `x` is a perfect `2^k`-th power (eliminates every algebraic midpoint!). 3. Exact integer `BigUint::pow` + single rounding when `|y| * bits(m) <= 131072`. 4. Fast `O(1)` overflow/underflow/near-1 bounds. 5. General Ziv `exp(y * ln(|x|))`. | `pow(x, ±0.0) = 1.0` (non-`NaN` `x`); `pow(+1.0, y) = 1.0` (non-`NaN` `y`); negative `x` with non-integer `y` -> `Symbolic`; negative `x` with odd/even integer `y` preserves exact sign; all IEEE `±0.0` and `±Inf` combinations handled. |

---

## 4. Verification & Regression Suite

Every hook above has dedicated unit tests in [`float_exact.rs`](../crates/kayo-symbolic/src/native/float_exact.rs) and hook-dispatch tests in [`hooks_eval.rs`](../crates/kayo-symbolic/src/native/hooks_eval.rs), verifying:

- **R18FS-01 (`F1-*`)**: exact roots (`rootFloat(1048576.0, 5) == 16.0`, `rootFloat(0.0009765625, 5) == 0.25`, cubes & fifth roots).
- **R18FS-02 (`F2-*`, `rootgrid.tsv`, `o1-*-root-*`)**: inexact nearest-even roots (`rootFloat(10.0, 5)`, `rootFloat(3.0, 53)`, degree-54 `7.796e289`, degree-1000, degree-1074, degree-`10^6`, degree-`10^30`).
- **R18FS-03 (`F3-*`, `o1-*-rem-*`)**: exact IEEE remainders across huge quotients (`1e20 % 3.0 == 1.0`, `1e17 % 7.0 == -2.0`, `2^54 % 3.0 == 1.0`, ties-to-even, 400-bit exponent gaps).
- **R18FS-04 (`F4-*`)**: exact single-rounded `rat2float` (`27021597764222979 / 3` tie-to-even `2^53`, non-tie `27958145362221390125131641749 / 4578783864303225471`, `2^100000` operands).
- **R18FS-05 (`F5-*`, `trans-1.tsv`, `trans-7.tsv`)**: every libm-misrounded operand for `exp`, `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `atan2`, plus `log`.
- **R18FS-08 (`F8-*`, `dbl.tsv`, `b3-*`)**: zero double rounding at `p52x11`, `p40x8`, `p24x8` for `add`, `sub`, `mul`, `div`, `int2float`, `rat2float`, `round`.
- **Extended Formats (`F9-*`, `p64x15`, `p113x15`, `p16384x17`)** and **`j-pow-*`** probes.
- **Signed-zero integral rounding (`FLOAT.floor`, `FLOAT.ceil`, `FLOAT.trunc`)**: exact value and sign-bit preservation at `+0.5`, `-0.5`, `+minValue`, `-minValue`, `+0.0`, and `-0.0` across `p53x11`, `p24x8`, `p52x11`, and `p64x15`.
- **Host box refusal (`HostRefused`)** and **all 39 `FLOAT.*` hooks** through `eval_pure_hook`.


---

## 4. `kayo-lang` `F32` / `F64` Language Primitive Contract

`kayo-lang` exposes deterministic IEEE-754 `F32` (binary32) and `F64` (binary64) types across all five legs (`CoreEval`, `Native`, `Symbolic KORE`, `Lean 4`, and `Z3` SMT-LIB2 `FloatingPoint`):

- **Canonical Quiet NaN**: every `NaN` value is canonicalized to `0x7fc0_0000` (`F32`) or `0x7ff8_0000_0000_0000` (`F64`) on construction (`from_bits`) and after every operation.
- **Canonical Value Spelling (`kayo-val/1`)**: injective bit-pattern formatting `f32(0x{:08x})` and `f64(0x{:016x})`, identical across `CoreEval`, `Native`, `Symbolic`, `Lean`, and `kayo-lang-ir`.
- **Structural Equality & Ordering**: `==`, `!=`, `<`, `<=`, `>`, `>=`, pattern matching, `Map<F32/F64, V>`, and `Set<F32/F64>` use bitwise equality on canonicalized bits and IEEE-754 `totalOrder` (`-Inf < -finite < -0.0 < +0.0 < +finite < +Inf < NaN`). Thus `NaN == NaN` is `true`, `-0.0 == +0.0` is `false`, and `-0.0 < +0.0` is `true`.
- **IEEE-754 Operations & Comparisons**: `F32::*` and `F64::*` provide `from_bits`, `to_bits`, `is_nan`, `is_infinite`, `neg`, `abs`, `sqrt`, `add`, `sub`, `mul`, `div`, `rem` (IEEE-754 `remainder`), `ieee_eq`, `ieee_lt`, `ieee_le`, `ieee_gt`, `ieee_ge`, and `F32::to_f64` / `F64::to_f32`. Arithmetic operators (`+`, `-`, `*`, `/`, `%`, unary `-`) lower directly to these deterministic `roundNearestTiesToEven` operations.
- **Bitwise Operators Disallowed**: `&`, `|`, `^`, `<<`, `>>` are rejected on `F32`/`F64` by the typechecker; callers convert explicitly via `to_bits`/`from_bits`.
- **Zero Host `libm` Dependence**: `CoreEval` and `Native` execute pure `#![no_std]` software IEEE-754 (`kayo-native-rt::float`), `Lean` executes pure `BitVec`/`Nat` software IEEE-754 (`KayoPrelude.Float`), `Symbolic` executes pure `INT.*` KORE equations (`VF32`/`VF64`, matching `KayoBridge/Encode.lean`), and `Z3` encodes directly into SMT-LIB2 `Float32`/`Float64` (`RNE`, `fp.rem`, canonical quiet NaN `kayo_f{32,64}_to_bv`, and `totalOrder` bit-key `kayo_f{32,64}_key`, `Z3_ENC_VERSION = 3`).
