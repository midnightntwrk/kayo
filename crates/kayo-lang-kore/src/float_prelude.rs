#![forbid(unsafe_code)]
//! Deterministic IEEE-754 `F32`/`F64` KORE runtime equations in pure `INT.*`/`BOOL.*` `kdsl`.
//!
//! Works identically across `kayo-symbolic`, `kore-lean`, and Reference-K without custom float hooks,
//! matching `kayo-native-rt::KayoF32`/`KayoF64` and `KayoPrelude/Float.lean` bit-for-bit.

/// KORE DSL symbol declarations and equations for IEEE-754 `F32` and `F64`.
#[must_use]
#[expect(clippy::too_many_lines, reason = "static KORE DSL runtime table")]
pub const fn float_runtime_dsl() -> &'static str {
    r#"
sym FUNan() : V ctor
sym FUInf(B) : V ctor
sym FUZero(B) : V ctor
sym FUFin(B, I, I) : V ctor

sym FKey32(I) : I
sym FKey64(I) : I
sym FCanon32(I) : I
sym FCanon64(I) : I
sym FIsNan32(I) : B
sym FIsNan64(I) : B
sym FIsInf32(I) : B
sym FIsInf64(I) : B
sym FNeg32(I) : I
sym FNeg64(I) : I
sym FAbs32(I) : I
sym FAbs64(I) : I
sym FIeeeEq32(I, I) : B
sym FIeeeEq64(I, I) : B
sym FIeeeLt32(I, I) : B
sym FIeeeLt64(I, I) : B

sym FBitLen(I) : I
sym FExpBits(I) : I
sym FPackNan(I) : I
sym FPackZero(B, I) : I
sym FPackInf(B, I) : I
sym FUnpack(I, I, I) : V
sym FUnpack1(B, I, I, I, I, I, I) : V
sym FPack(B, I, I, I, I) : I
sym FPack1(B, I, I, I, I, I, I, I) : I
sym FPack2(B, I, I, I, I, I, I) : I
sym FPack3(B, I, I, I, I, I, I, I, I) : I
sym FPack4(B, I, I, I, I, I) : I
sym FPack5(B, I, I, I, I, I, I) : I

sym FAdd(I, I, I, I) : I
sym FSub(I, I, I, I) : I
sym FMul(I, I, I, I) : I
sym FDiv(I, I, I, I) : I
sym FRem(I, I, I, I) : I
sym FSqrt(I, I, I) : I
sym FToF64(I) : I
sym FToF32(I) : I
sym FToF64U(V) : I
sym FToF32U(V) : I

sym FAddU(V, V, I, I) : I
sym FAddFin(B, I, I, B, I, I, I, I) : I
sym FAddAligned(B, I, B, I, I, I, I) : I
sym FMulU(V, V, I, I) : I
sym FDivU(V, V, I, I) : I
sym FDivFin(B, I, I, I, I, I, I) : I
sym FDivFin1(B, I, I, I, I, I) : I
sym FRemU(V, V, I, I) : I
sym FRemFin(B, I, I, I, I, I, I) : I
sym FRemScale(B, I, I, I, I, I) : I
sym FRemFinish(B, I, I, I, I, I) : I
sym FPow2Mod(I, I, I, I) : I
sym FSqrtU(V, I, I) : I
sym FSqrtFin(I, I, I, I) : I
sym FSqrtFin1(I, I, I, I) : I
sym FIsqrt(I) : I
sym FIsqrtLoop(I, I) : I
sym FIsqrtStep(I, I, I) : I
sym FBoolXor(B, B) : B
sym FAbsInt(I) : I

FBoolXor(true, true) => false @20
FBoolXor(false, false) => false @20
FBoolXor(a, b) => true @owise

FAbsInt(n) => IntSub(0, n) @20 if IntLt(n, 0)
FAbsInt(n) => n @owise

FKey32(b) => IntSub(4294967295, b) @20 if IntGe(b, 2147483648)
FKey32(b) => IntAdd(b, 2147483648) @owise

FKey64(b) => IntSub(18446744073709551615, b) @20 if IntGe(b, 9223372036854775808)
FKey64(b) => IntAdd(b, 9223372036854775808) @owise

FCanon32(raw) => 2143289344 @20 if BoolAnd(IntEq(IntAnd(IntEMod(raw, 4294967296), 2139095040), 2139095040), IntNe(IntAnd(IntEMod(raw, 4294967296), 8388607), 0))
FCanon32(raw) => IntEMod(raw, 4294967296) @owise

FCanon64(raw) => 9221120237041090560 @20 if BoolAnd(IntEq(IntAnd(IntEMod(raw, 18446744073709551616), 9218868437227405312), 9218868437227405312), IntNe(IntAnd(IntEMod(raw, 18446744073709551616), 4503599627370495), 0))
FCanon64(raw) => IntEMod(raw, 18446744073709551616) @owise

FIsNan32(b) => IntEq(b, 2143289344) @20
FIsNan64(b) => IntEq(b, 9221120237041090560) @20
FIsInf32(b) => IntEq(IntAnd(b, 2147483647), 2139095040) @20
FIsInf64(b) => IntEq(IntAnd(b, 9223372036854775807), 9218868437227405312) @20

FNeg32(b) => 2143289344 @20 if IntEq(b, 2143289344)
FNeg32(b) => IntXor(b, 2147483648) @owise

FNeg64(b) => 9221120237041090560 @20 if IntEq(b, 9221120237041090560)
FNeg64(b) => IntXor(b, 9223372036854775808) @owise

FAbs32(b) => 2143289344 @20 if IntEq(b, 2143289344)
FAbs32(b) => IntAnd(b, 2147483647) @owise

FAbs64(b) => 9221120237041090560 @20 if IntEq(b, 9221120237041090560)
FAbs64(b) => IntAnd(b, 9223372036854775807) @owise

FIeeeEq32(a, b) => false @20 if BoolOr(FIsNan32(a), FIsNan32(b))
FIeeeEq32(a, b) => true @21 if IntEq(IntAnd(IntOr(a, b), 2147483647), 0)
FIeeeEq32(a, b) => IntEq(a, b) @owise

FIeeeEq64(a, b) => false @20 if BoolOr(FIsNan64(a), FIsNan64(b))
FIeeeEq64(a, b) => true @21 if IntEq(IntAnd(IntOr(a, b), 9223372036854775807), 0)
FIeeeEq64(a, b) => IntEq(a, b) @owise

FIeeeLt32(a, b) => false @20 if BoolOr(FIsNan32(a), FIsNan32(b))
FIeeeLt32(a, b) => false @21 if IntEq(IntAnd(IntOr(a, b), 2147483647), 0)
FIeeeLt32(a, b) => IntLt(FKey32(a), FKey32(b)) @owise

FIeeeLt64(a, b) => false @20 if BoolOr(FIsNan64(a), FIsNan64(b))
FIeeeLt64(a, b) => false @21 if IntEq(IntAnd(IntOr(a, b), 9223372036854775807), 0)
FIeeeLt64(a, b) => IntLt(FKey64(a), FKey64(b)) @owise

FBitLen(0) => 0 @20
FBitLen(n) => IntAdd(64, FBitLen(IntShr(n, 64))) @21 if IntGe(n, 18446744073709551616)
FBitLen(n) => IntAdd(32, FBitLen(IntShr(n, 32))) @22 if IntGe(n, 4294967296)
FBitLen(n) => IntAdd(16, FBitLen(IntShr(n, 16))) @23 if IntGe(n, 65536)
FBitLen(n) => IntAdd(8, FBitLen(IntShr(n, 8))) @24 if IntGe(n, 256)
FBitLen(n) => IntAdd(1, FBitLen(IntShr(n, 1))) @owise

FExpBits(24) => 8 @20
FExpBits(p) => 11 @owise

FPackNan(24) => 2143289344 @20
FPackNan(p) => 9221120237041090560 @owise

FPackZero(true, 24) => 2147483648 @20
FPackZero(true, p) => 9223372036854775808 @21
FPackZero(false, p) => 0 @22

FPackInf(true, 24) => 4286578688 @20
FPackInf(false, 24) => 2139095040 @21
FPackInf(true, p) => 18442240474082181120 @22
FPackInf(false, p) => 9218868437227405312 @23

FUnpack(24, emax, bits) => FUnpack1(IntNe(IntShr(bits, 31), 0), IntAnd(IntShr(bits, 23), 255), IntAnd(bits, 8388607), 23, 255, 8388608, emax) @20
FUnpack(p, emax, bits) => FUnpack1(IntNe(IntShr(bits, 63), 0), IntAnd(IntShr(bits, 52), 2047), IntAnd(bits, 4503599627370495), 52, 2047, 4503599627370496, emax) @owise

FUnpack1(neg, rawExp, frac, fb, maxExp, implicitBit, emax) => FUNan() @20 if BoolAnd(IntEq(rawExp, maxExp), IntNe(frac, 0))
FUnpack1(neg, rawExp, frac, fb, maxExp, implicitBit, emax) => FUInf(neg) @21 if IntEq(rawExp, maxExp)
FUnpack1(neg, 0, 0, fb, maxExp, implicitBit, emax) => FUZero(neg) @22
FUnpack1(neg, 0, frac, fb, maxExp, implicitBit, emax) => FUFin(neg, frac, IntSub(IntSub(1, emax), fb)) @23
FUnpack1(neg, rawExp, frac, fb, maxExp, implicitBit, emax) => FUFin(neg, IntOr(frac, implicitBit), IntSub(IntSub(rawExp, emax), fb)) @owise

FPack(neg, 0, exp, p, emax) => FPackZero(neg, p) @20
FPack(neg, sig, exp, p, emax) => FPack1(neg, sig, exp, p, emax, IntSub(IntSub(1, emax), IntSub(p, 1)), IntSub(IntAdd(exp, FBitLen(sig)), 1), IntSub(p, 1)) @owise

FPack1(neg, sig, exp, p, emax, minSub, floorLog2, fb) => FPackInf(neg, p) @20 if IntGt(floorLog2, emax)
FPack1(neg, sig, exp, p, emax, minSub, floorLog2, fb) => FPackZero(neg, p) @21 if IntLt(floorLog2, IntSub(minSub, 1))
FPack1(neg, sig, exp, p, emax, minSub, floorLog2, fb) => FPack2(neg, sig, exp, p, emax, minSub, IntMax(IntAdd(IntSub(floorLog2, p), 1), minSub)) @owise

FPack2(neg, sig, exp, p, emax, minSub, targetExp) => FPack4(neg, IntShl(sig, IntSub(exp, targetExp)), targetExp, p, emax, minSub) @20 if IntLe(targetExp, exp)
FPack2(neg, sig, exp, p, emax, minSub, targetExp) => FPack3(neg, sig, IntSub(targetExp, exp), targetExp, p, emax, minSub, IntShr(sig, IntSub(targetExp, exp)), IntAnd(sig, IntSub(IntShl(1, IntSub(targetExp, exp)), 1))) @owise

FPack3(neg, sig, shift, targetExp, p, emax, minSub, q0, rem) => FPack4(neg, IntAdd(q0, 1), targetExp, p, emax, minSub) @20 if BoolOr(IntGt(rem, IntShl(1, IntSub(shift, 1))), BoolAnd(IntEq(rem, IntShl(1, IntSub(shift, 1))), IntEq(IntAnd(q0, 1), 1)))
FPack3(neg, sig, shift, targetExp, p, emax, minSub, q0, rem) => FPack4(neg, q0, targetExp, p, emax, minSub) @owise

FPack4(neg, q1, targetExp, p, emax, minSub) => FPack5(neg, IntShr(q1, 1), IntAdd(targetExp, 1), p, emax, minSub, IntSub(p, 1)) @20 if IntGe(q1, IntShl(1, p))
FPack4(neg, q1, targetExp, p, emax, minSub) => FPack5(neg, q1, targetExp, p, emax, minSub, IntSub(p, 1)) @owise

FPack5(neg, sig, exp, p, emax, minSub, fb) => FPackInf(neg, p) @20 if IntGe(IntAdd(IntAdd(exp, fb), emax), IntSub(IntShl(1, FExpBits(p)), 1))
FPack5(neg, sig, exp, p, emax, minSub, fb) => IntOr(FPackZero(neg, p), sig) @21 if BoolAnd(IntEq(exp, minSub), IntLt(sig, IntShl(1, fb)))
FPack5(neg, sig, exp, p, emax, minSub, fb) => IntOr(FPackZero(neg, p), IntOr(IntShl(IntAdd(IntAdd(exp, fb), emax), fb), IntAnd(sig, IntSub(IntShl(1, fb), 1)))) @owise

FAdd(p, emax, a, b) => FAddU(FUnpack(p, emax, a), FUnpack(p, emax, b), p, emax) @20
FSub(24, 127, a, b) => FAdd(24, 127, a, FNeg32(b)) @20
FSub(p, emax, a, b) => FAdd(p, emax, a, FNeg64(b)) @owise

FAddU(FUNan(), u, p, emax) => FPackNan(p) @20
FAddU(u, FUNan(), p, emax) => FPackNan(p) @21
FAddU(FUInf(sa), FUInf(sb), p, emax) => FPackInf(sa, p) @22 if BoolEq(sa, sb)
FAddU(FUInf(sa), FUInf(sb), p, emax) => FPackNan(p) @23
FAddU(FUInf(sa), u, p, emax) => FPackInf(sa, p) @24
FAddU(u, FUInf(sb), p, emax) => FPackInf(sb, p) @25
FAddU(FUZero(sa), FUZero(sb), p, emax) => FPackZero(BoolAnd(sa, sb), p) @26
FAddU(FUZero(sa), FUFin(sb, mb, eb), p, emax) => FPack(sb, mb, eb, p, emax) @27
FAddU(FUFin(sa, ma, ea), FUZero(sb), p, emax) => FPack(sa, ma, ea, p, emax) @28
FAddU(FUFin(sa, ma, ea), FUFin(sb, mb, eb), p, emax) => FAddFin(sa, ma, ea, sb, mb, eb, p, emax) @29

FAddFin(sa, ma, ea, sb, mb, eb, p, emax) => FAddAligned(sa, IntShl(ma, IntSub(ea, eb)), sb, mb, eb, p, emax) @20 if BoolAnd(IntGe(ea, eb), IntLe(IntSub(ea, eb), IntAdd(p, 4)))
FAddFin(sa, ma, ea, sb, mb, eb, p, emax) => FAddAligned(sa, IntShl(ma, IntAdd(p, 4)), sb, 1, IntSub(ea, IntAdd(p, 4)), p, emax) @21 if IntGe(ea, eb)
FAddFin(sa, ma, ea, sb, mb, eb, p, emax) => FAddAligned(sa, ma, sb, IntShl(mb, IntSub(eb, ea)), ea, p, emax) @22 if IntLe(IntSub(eb, ea), IntAdd(p, 4))
FAddFin(sa, ma, ea, sb, mb, eb, p, emax) => FAddAligned(sa, 1, sb, IntShl(mb, IntAdd(p, 4)), IntSub(eb, IntAdd(p, 4)), p, emax) @owise

FAddAligned(sa, ma, sb, mb, e, p, emax) => FPack(sa, IntAdd(ma, mb), e, p, emax) @20 if BoolEq(sa, sb)
FAddAligned(sa, ma, sb, mb, e, p, emax) => FPackZero(false, p) @21 if IntEq(ma, mb)
FAddAligned(sa, ma, sb, mb, e, p, emax) => FPack(sa, IntSub(ma, mb), e, p, emax) @22 if IntGt(ma, mb)
FAddAligned(sa, ma, sb, mb, e, p, emax) => FPack(sb, IntSub(mb, ma), e, p, emax) @owise

FMul(p, emax, a, b) => FMulU(FUnpack(p, emax, a), FUnpack(p, emax, b), p, emax) @20
FMulU(FUNan(), u, p, emax) => FPackNan(p) @20
FMulU(u, FUNan(), p, emax) => FPackNan(p) @21
FMulU(FUInf(sa), FUZero(sb), p, emax) => FPackNan(p) @22
FMulU(FUZero(sa), FUInf(sb), p, emax) => FPackNan(p) @23
FMulU(FUInf(sa), FUInf(sb), p, emax) => FPackInf(FBoolXor(sa, sb), p) @24
FMulU(FUInf(sa), FUFin(sb, mb, eb), p, emax) => FPackInf(FBoolXor(sa, sb), p) @25
FMulU(FUFin(sa, ma, ea), FUInf(sb), p, emax) => FPackInf(FBoolXor(sa, sb), p) @26
FMulU(FUZero(sa), FUZero(sb), p, emax) => FPackZero(FBoolXor(sa, sb), p) @27
FMulU(FUZero(sa), FUFin(sb, mb, eb), p, emax) => FPackZero(FBoolXor(sa, sb), p) @28
FMulU(FUFin(sa, ma, ea), FUZero(sb), p, emax) => FPackZero(FBoolXor(sa, sb), p) @29
FMulU(FUFin(sa, ma, ea), FUFin(sb, mb, eb), p, emax) => FPack(FBoolXor(sa, sb), IntMul(ma, mb), IntAdd(ea, eb), p, emax) @30

FDiv(p, emax, a, b) => FDivU(FUnpack(p, emax, a), FUnpack(p, emax, b), p, emax) @20
FDivU(FUNan(), u, p, emax) => FPackNan(p) @20
FDivU(u, FUNan(), p, emax) => FPackNan(p) @21
FDivU(FUInf(sa), FUInf(sb), p, emax) => FPackNan(p) @22
FDivU(FUZero(sa), FUZero(sb), p, emax) => FPackNan(p) @23
FDivU(FUInf(sa), FUZero(sb), p, emax) => FPackInf(FBoolXor(sa, sb), p) @24
FDivU(FUInf(sa), FUFin(sb, mb, eb), p, emax) => FPackInf(FBoolXor(sa, sb), p) @25
FDivU(FUFin(sa, ma, ea), FUZero(sb), p, emax) => FPackInf(FBoolXor(sa, sb), p) @26
FDivU(FUZero(sa), FUInf(sb), p, emax) => FPackZero(FBoolXor(sa, sb), p) @27
FDivU(FUZero(sa), FUFin(sb, mb, eb), p, emax) => FPackZero(FBoolXor(sa, sb), p) @28
FDivU(FUFin(sa, ma, ea), FUInf(sb), p, emax) => FPackZero(FBoolXor(sa, sb), p) @29
FDivU(FUFin(sa, ma, ea), FUFin(sb, mb, eb), p, emax) => FDivFin(FBoolXor(sa, sb), ma, mb, IntSub(ea, eb), IntAdd(IntMax(0, IntSub(FBitLen(mb), FBitLen(ma))), IntAdd(p, 3)), p, emax) @30

FDivFin(neg, ma, mb, exp, shift, p, emax) => FDivFin1(neg, IntEDiv(IntShl(ma, shift), mb), IntEMod(IntShl(ma, shift), mb), IntSub(exp, shift), p, emax) @20
FDivFin1(neg, q, 0, exp, p, emax) => FPack(neg, q, exp, p, emax) @20
FDivFin1(neg, q, rem, exp, p, emax) => FPack(neg, IntOr(IntShl(q, 1), 1), IntSub(exp, 1), p, emax) @owise

FPow2Mod(0, base, m, acc) => acc @20
FPow2Mod(e, base, m, acc) => FPow2Mod(IntShr(e, 1), IntEMod(IntMul(base, base), m), m, IntEMod(IntMul(acc, base), m)) @21 if IntEq(IntAnd(e, 1), 1)
FPow2Mod(e, base, m, acc) => FPow2Mod(IntShr(e, 1), IntEMod(IntMul(base, base), m), m, acc) @owise

FRem(p, emax, a, b) => FRemU(FUnpack(p, emax, a), FUnpack(p, emax, b), p, emax) @20
FRemU(FUNan(), u, p, emax) => FPackNan(p) @20
FRemU(u, FUNan(), p, emax) => FPackNan(p) @21
FRemU(FUInf(sa), u, p, emax) => FPackNan(p) @22
FRemU(u, FUZero(sb), p, emax) => FPackNan(p) @23
FRemU(FUZero(sa), u, p, emax) => FPackZero(sa, p) @24
FRemU(FUFin(sa, ma, ea), FUInf(sb), p, emax) => FPack(sa, ma, ea, p, emax) @25
FRemU(FUFin(sa, ma, ea), FUFin(sb, mb, eb), p, emax) => FRemFin(sa, ma, ea, mb, eb, p, emax) @26

FRemFin(sa, ma, ea, mb, eb, p, emax) => FRemScale(sa, IntEMod(IntMul(ma, FPow2Mod(IntSub(ea, eb), 2, IntMul(2, mb), 1)), IntMul(2, mb)), mb, eb, p, emax) @20 if IntGe(ea, eb)
FRemFin(sa, ma, ea, mb, eb, p, emax) => FRemScale(sa, IntEMod(ma, IntMul(2, IntShl(mb, IntSub(eb, ea)))), IntShl(mb, IntSub(eb, ea)), ea, p, emax) @owise

FRemScale(sa, r2, d, e, p, emax) => FRemFinish(sa, IntSub(r2, IntMul(2, d)), d, e, p, emax) @20 if IntGe(IntMul(2, r2), IntMul(3, d))
FRemScale(sa, r2, d, e, p, emax) => FRemFinish(sa, IntSub(r2, d), d, e, p, emax) @21 if IntGt(IntMul(2, r2), d)
FRemScale(sa, r2, d, e, p, emax) => FRemFinish(sa, r2, d, e, p, emax) @owise

FRemFinish(sa, 0, d, e, p, emax) => FPackZero(sa, p) @20
FRemFinish(sa, rem, d, e, p, emax) => FPack(BoolNot(sa), IntSub(0, rem), e, p, emax) @21 if IntLt(rem, 0)
FRemFinish(sa, rem, d, e, p, emax) => FPack(sa, rem, e, p, emax) @owise

FIsqrt(0) => 0 @20
FIsqrt(n) => FIsqrtLoop(n, IntShl(1, IntEDiv(IntAdd(FBitLen(n), 1), 2))) @owise
FIsqrtLoop(n, x) => FIsqrtStep(n, x, IntShr(IntAdd(x, IntEDiv(n, x)), 1)) @20
FIsqrtStep(n, x, y) => x @20 if IntGe(y, x)
FIsqrtStep(n, x, y) => FIsqrtLoop(n, y) @owise

FSqrt(p, emax, a) => FSqrtU(FUnpack(p, emax, a), p, emax) @20
FSqrtU(FUNan(), p, emax) => FPackNan(p) @20
FSqrtU(FUZero(sa), p, emax) => FPackZero(sa, p) @21
FSqrtU(FUInf(false), p, emax) => FPackInf(false, p) @22
FSqrtU(FUInf(true), p, emax) => FPackNan(p) @23
FSqrtU(FUFin(true, ma, ea), p, emax) => FPackNan(p) @24
FSqrtU(FUFin(false, ma, ea), p, emax) => FSqrtFin(IntAdd(ea, IntSub(FBitLen(ma), 1)), ma, ea, p) @25

FSqrtFin(e2, ma, ea, 24) => FSqrtFin1(IntShl(ma, IntSub(ea, IntMul(2, IntSub(IntEDiv(e2, 2), 26)))), IntSub(IntEDiv(e2, 2), 26), 24, 127) @20 if IntGe(ea, IntMul(2, IntSub(IntEDiv(e2, 2), 26)))
FSqrtFin(e2, ma, ea, 24) => FSqrtFin1(IntShr(ma, IntSub(IntMul(2, IntSub(IntEDiv(e2, 2), 26)), ea)), IntSub(IntEDiv(e2, 2), 26), 24, 127) @21
FSqrtFin(e2, ma, ea, p) => FSqrtFin1(IntShl(ma, IntSub(ea, IntMul(2, IntSub(IntEDiv(e2, 2), 55)))), IntSub(IntEDiv(e2, 2), 55), 53, 1023) @22 if IntGe(ea, IntMul(2, IntSub(IntEDiv(e2, 2), 55)))
FSqrtFin(e2, ma, ea, p) => FSqrtFin1(IntShr(ma, IntSub(IntMul(2, IntSub(IntEDiv(e2, 2), 55)), ea)), IntSub(IntEDiv(e2, 2), 55), 53, 1023) @owise

FSqrtFin1(scaled, halfExp, p, emax) => FPack(false, FIsqrt(scaled), halfExp, p, emax) @20 if IntEq(IntMul(FIsqrt(scaled), FIsqrt(scaled)), scaled)
FSqrtFin1(scaled, halfExp, p, emax) => FPack(false, IntOr(IntShl(FIsqrt(scaled), 1), 1), IntSub(halfExp, 1), p, emax) @owise

FToF64(a) => FToF64U(FUnpack(24, 127, a)) @20
FToF64U(FUNan()) => 9221120237041090560 @20
FToF64U(FUInf(neg)) => FPackInf(neg, 53) @21
FToF64U(FUZero(neg)) => FPackZero(neg, 53) @22
FToF64U(FUFin(neg, sig, exp)) => FPack(neg, sig, exp, 53, 1023) @23

FToF32(a) => FToF32U(FUnpack(53, 1023, a)) @20
FToF32U(FUNan()) => 2143289344 @20
FToF32U(FUInf(neg)) => FPackInf(neg, 24) @21
FToF32U(FUZero(neg)) => FPackZero(neg, 24) @22
FToF32U(FUFin(neg, sig, exp)) => FPack(neg, sig, exp, 24, 127) @23

EqB(VF32(x), VF32(y)) => IntEq(x, y) @20
EqB(VF64(x), VF64(y)) => IntEq(x, y) @20
Cmp(VF32(a), VF32(b)) => CmpI(FKey32(a), FKey32(b)) @20
Cmp(VF64(a), VF64(b)) => CmpI(FKey64(a), FKey64(b)) @20

UNeg(VF32(a)) => VF32(FNeg32(a)) @20
UNeg(VF64(a)) => VF64(FNeg64(a)) @20
BAdd(VF32(a), VF32(b)) => VF32(FAdd(24, 127, a, b)) @20
BAdd(VF64(a), VF64(b)) => VF64(FAdd(53, 1023, a, b)) @20
BSub(VF32(a), VF32(b)) => VF32(FSub(24, 127, a, b)) @20
BSub(VF64(a), VF64(b)) => VF64(FSub(53, 1023, a, b)) @20
BMul(VF32(a), VF32(b)) => VF32(FMul(24, 127, a, b)) @20
BMul(VF64(a), VF64(b)) => VF64(FMul(53, 1023, a, b)) @20
BDiv(VF32(a), VF32(b)) => VF32(FDiv(24, 127, a, b)) @20
BDiv(VF64(a), VF64(b)) => VF64(FDiv(53, 1023, a, b)) @20
BRem(VF32(a), VF32(b)) => VF32(FRem(24, 127, a, b)) @20
BRem(VF64(a), VF64(b)) => VF64(FRem(53, 1023, a, b)) @20
BLt(VF32(a), VF32(b)) => VBool(IntLt(FKey32(a), FKey32(b))) @20
BLt(VF64(a), VF64(b)) => VBool(IntLt(FKey64(a), FKey64(b))) @20
BLe(VF32(a), VF32(b)) => VBool(IntLe(FKey32(a), FKey32(b))) @20
BLe(VF64(a), VF64(b)) => VBool(IntLe(FKey64(a), FKey64(b))) @20
BGt(VF32(a), VF32(b)) => VBool(IntGt(FKey32(a), FKey32(b))) @20
BGt(VF64(a), VF64(b)) => VBool(IntGt(FKey64(a), FKey64(b))) @20
BGe(VF32(a), VF32(b)) => VBool(IntGe(FKey32(a), FKey32(b))) @20
BGe(VF64(a), VF64(b)) => VBool(IntGe(FKey64(a), FKey64(b))) @20

QC("F32", "from_bits", LCons(VInt(w, n), LNil()), h) => VF32(FCanon32(n)) @20
QC("F64", "from_bits", LCons(VInt(w, n), LNil()), h) => VF64(FCanon64(n)) @20
QC("F32", "to_bits", LCons(VF32(b), LNil()), h) => VInt(2, b) @20
QC("F64", "to_bits", LCons(VF64(b), LNil()), h) => VInt(3, b) @20
QC("F32", "is_nan", LCons(VF32(b), LNil()), h) => VBool(FIsNan32(b)) @20
QC("F64", "is_nan", LCons(VF64(b), LNil()), h) => VBool(FIsNan64(b)) @20
QC("F32", "is_infinite", LCons(VF32(b), LNil()), h) => VBool(FIsInf32(b)) @20
QC("F64", "is_infinite", LCons(VF64(b), LNil()), h) => VBool(FIsInf64(b)) @20
QC("F32", "neg", LCons(VF32(b), LNil()), h) => VF32(FNeg32(b)) @20
QC("F64", "neg", LCons(VF64(b), LNil()), h) => VF64(FNeg64(b)) @20
QC("F32", "abs", LCons(VF32(b), LNil()), h) => VF32(FAbs32(b)) @20
QC("F64", "abs", LCons(VF64(b), LNil()), h) => VF64(FAbs64(b)) @20
QC("F32", "sqrt", LCons(VF32(b), LNil()), h) => VF32(FSqrt(24, 127, b)) @20
QC("F64", "sqrt", LCons(VF64(b), LNil()), h) => VF64(FSqrt(53, 1023, b)) @20
QC("F32", "add", LCons(VF32(a), LCons(VF32(b), LNil())), h) => VF32(FAdd(24, 127, a, b)) @20
QC("F64", "add", LCons(VF64(a), LCons(VF64(b), LNil())), h) => VF64(FAdd(53, 1023, a, b)) @20
QC("F32", "sub", LCons(VF32(a), LCons(VF32(b), LNil())), h) => VF32(FSub(24, 127, a, b)) @20
QC("F64", "sub", LCons(VF64(a), LCons(VF64(b), LNil())), h) => VF64(FSub(53, 1023, a, b)) @20
QC("F32", "mul", LCons(VF32(a), LCons(VF32(b), LNil())), h) => VF32(FMul(24, 127, a, b)) @20
QC("F64", "mul", LCons(VF64(a), LCons(VF64(b), LNil())), h) => VF64(FMul(53, 1023, a, b)) @20
QC("F32", "div", LCons(VF32(a), LCons(VF32(b), LNil())), h) => VF32(FDiv(24, 127, a, b)) @20
QC("F64", "div", LCons(VF64(a), LCons(VF64(b), LNil())), h) => VF64(FDiv(53, 1023, a, b)) @20
QC("F32", "rem", LCons(VF32(a), LCons(VF32(b), LNil())), h) => VF32(FRem(24, 127, a, b)) @20
QC("F64", "rem", LCons(VF64(a), LCons(VF64(b), LNil())), h) => VF64(FRem(53, 1023, a, b)) @20
QC("F32", "ieee_eq", LCons(VF32(a), LCons(VF32(b), LNil())), h) => VBool(FIeeeEq32(a, b)) @20
QC("F64", "ieee_eq", LCons(VF64(a), LCons(VF64(b), LNil())), h) => VBool(FIeeeEq64(a, b)) @20
QC("F32", "ieee_lt", LCons(VF32(a), LCons(VF32(b), LNil())), h) => VBool(FIeeeLt32(a, b)) @20
QC("F64", "ieee_lt", LCons(VF64(a), LCons(VF64(b), LNil())), h) => VBool(FIeeeLt64(a, b)) @20
QC("F32", "ieee_le", LCons(VF32(a), LCons(VF32(b), LNil())), h) => VBool(BoolOr(FIeeeLt32(a, b), FIeeeEq32(a, b))) @20
QC("F64", "ieee_le", LCons(VF64(a), LCons(VF64(b), LNil())), h) => VBool(BoolOr(FIeeeLt64(a, b), FIeeeEq64(a, b))) @20
QC("F32", "ieee_gt", LCons(VF32(a), LCons(VF32(b), LNil())), h) => VBool(FIeeeLt32(b, a)) @20
QC("F64", "ieee_gt", LCons(VF64(a), LCons(VF64(b), LNil())), h) => VBool(FIeeeLt64(b, a)) @20
QC("F32", "ieee_ge", LCons(VF32(a), LCons(VF32(b), LNil())), h) => VBool(BoolOr(FIeeeLt32(b, a), FIeeeEq32(a, b))) @20
QC("F64", "ieee_ge", LCons(VF64(a), LCons(VF64(b), LNil())), h) => VBool(BoolOr(FIeeeLt64(b, a), FIeeeEq64(a, b))) @20
QC("F32", "to_f64", LCons(VF32(a), LNil()), h) => VF64(FToF64(a)) @20
QC("F64", "to_f32", LCons(VF64(a), LNil()), h) => VF32(FToF32(a)) @20
"#
}
