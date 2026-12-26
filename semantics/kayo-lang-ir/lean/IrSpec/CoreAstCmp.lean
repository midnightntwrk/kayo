module
public import IrSpec.CoreAstDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.IrSpec
def __kayo_tag_Signed : Signed → Nat
  | .Positive _ => 0
  | .Negative _ => 1
def __kayo_cmp_Signed (x y : Signed) : Ordering :=
  match x with
  | .Positive a0 => match y with | .Positive b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_Signed y)
  | .Negative a0 => match y with | .Negative b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_Signed y)
instance : KayoCmp Signed := ⟨__kayo_cmp_Signed⟩
instance : BEq Signed := ⟨fun x y => __kayo_cmp_Signed x y == .eq⟩
instance : KayoKeyOrd Signed := ⟨fun x y => __kayo_cmp_Signed x y == .lt⟩
def __kayo_cmp_NatTerm (x y : NatTerm) : Ordering :=
  match x with
  | .Term a0 a1 => match y with | .Term b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp NatTerm := ⟨__kayo_cmp_NatTerm⟩
instance : BEq NatTerm := ⟨fun x y => __kayo_cmp_NatTerm x y == .eq⟩
instance : KayoKeyOrd NatTerm := ⟨fun x y => __kayo_cmp_NatTerm x y == .lt⟩
def __kayo_tag_CoreTy : CoreTy → Nat
  | .Atom _ => 0
  | .App _ _ => 1
  | .Nat _ _ => 2
mutual
def __kayo_cmp_CoreTy (x y : CoreTy) : Ordering :=
  match x with
  | .Atom a0 => match y with | .Atom b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_CoreTy y)
  | .App a0 a1 => match y with | .App b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_CoreTy_nested0 a1 b1) | o => o) | _ => compare 1 (__kayo_tag_CoreTy y)
  | .Nat a0 a1 => match y with | .Nat b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 2 (__kayo_tag_CoreTy y)
termination_by structural x
def __kayo_cmp_CoreTy_nested0 (x y : (List CoreTy)) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_CoreTy a b) with | .eq => __kayo_cmp_CoreTy_nested0 xs ys | o => o
termination_by structural x
end
instance : KayoCmp CoreTy := ⟨__kayo_cmp_CoreTy⟩
instance : BEq CoreTy := ⟨fun x y => __kayo_cmp_CoreTy x y == .eq⟩
instance : KayoKeyOrd CoreTy := ⟨fun x y => __kayo_cmp_CoreTy x y == .lt⟩
def __kayo_tag_BuiltinOp : BuiltinOp → Nat
  | .MapEmpty => 0
  | .MapInsert => 1
  | .MapGet => 2
  | .MapGetOr => 3
  | .MapContains => 4
  | .MapRemove => 5
  | .MapEntries => 6
  | .SetEmpty => 7
  | .SetInsert => 8
  | .SetContains => 9
  | .ListLen => 10
  | .ListPush => 11
  | .ListGet => 12
  | .ListGetOr => 13
  | .ListSet => 14
  | .ListTake => 15
  | .ListDrop => 16
  | .ListReverse => 17
  | .ListConcat => 18
  | .StrLen => 19
  | .StrConcat => 20
  | .StrStartsWith => 21
  | .StrEndsWith => 22
  | .StrStripPrefix => 23
  | .StrStripSuffix => 24
  | .StrSlice => 25
  | .StrByteAt => 26
  | .StrUnescapeLit => 27
  | .BytesEmpty => 28
  | .BytesFromU8 => 29
  | .BytesFromList => 30
  | .BytesZeros => 31
  | .BytesLen => 32
  | .BytesGet => 33
  | .BytesGetOr => 34
  | .BytesSlice => 35
  | .BytesConcat => 36
  | .BytesToU256Be => 37
  | .BytesFromU256Be => 38
  | .U256ToHex => 39
  | .U256FromHex => 40
  | .IntWrappingAdd _ => 41
  | .IntWrappingSub _ => 42
  | .IntWrappingMul _ => 43
  | .IntCheckedAdd _ => 44
  | .IntCheckedSub _ => 45
  | .IntCheckedMul _ => 46
  | .IntCheckedDiv _ => 47
  | .IntCheckedRem _ => 48
  | .IntTruncDiv _ => 49
  | .IntTruncRem _ => 50
  | .IntSaturatingAdd _ => 51
  | .IntSaturatingSub _ => 52
  | .IntSaturatingMul _ => 53
  | .IntToStr _ => 54
  | .IntCast _ _ => 55
  | .FloatFromBits _ => 56
  | .FloatToBits _ => 57
  | .FloatIsNaN _ => 58
  | .FloatIsInfinite _ => 59
  | .FloatNeg _ => 60
  | .FloatAbs _ => 61
  | .FloatAdd _ => 62
  | .FloatSub _ => 63
  | .FloatMul _ => 64
  | .FloatDiv _ => 65
  | .FloatRem _ => 66
  | .FloatSqrt _ => 67
  | .FloatIeeeEq _ => 68
  | .FloatIeeeLt _ => 69
  | .FloatIeeeLe _ => 70
  | .FloatIeeeGt _ => 71
  | .FloatIeeeGe _ => 72
  | .FloatCast _ _ => 73
  | .IntClz _ => 74
  | .IntCtz _ => 75
  | .IntPopcnt _ => 76
  | .IntRotl _ => 77
  | .IntRotr _ => 78
  | .IntLtS _ => 79
  | .IntLeS _ => 80
  | .IntGtS _ => 81
  | .IntGeS _ => 82
  | .IntDivS _ => 83
  | .IntRemS _ => 84
  | .IntCheckedDivS _ => 85
  | .IntCheckedRemS _ => 86
  | .IntShrSMasked _ => 87
  | .IntShrSSat _ => 88
  | .IntSext _ => 89
def __kayo_cmp_BuiltinOp (x y : BuiltinOp) : Ordering :=
  match x with
  | .MapEmpty => match y with | .MapEmpty => Ordering.eq | _ => compare 0 (__kayo_tag_BuiltinOp y)
  | .MapInsert => match y with | .MapInsert => Ordering.eq | _ => compare 1 (__kayo_tag_BuiltinOp y)
  | .MapGet => match y with | .MapGet => Ordering.eq | _ => compare 2 (__kayo_tag_BuiltinOp y)
  | .MapGetOr => match y with | .MapGetOr => Ordering.eq | _ => compare 3 (__kayo_tag_BuiltinOp y)
  | .MapContains => match y with | .MapContains => Ordering.eq | _ => compare 4 (__kayo_tag_BuiltinOp y)
  | .MapRemove => match y with | .MapRemove => Ordering.eq | _ => compare 5 (__kayo_tag_BuiltinOp y)
  | .MapEntries => match y with | .MapEntries => Ordering.eq | _ => compare 6 (__kayo_tag_BuiltinOp y)
  | .SetEmpty => match y with | .SetEmpty => Ordering.eq | _ => compare 7 (__kayo_tag_BuiltinOp y)
  | .SetInsert => match y with | .SetInsert => Ordering.eq | _ => compare 8 (__kayo_tag_BuiltinOp y)
  | .SetContains => match y with | .SetContains => Ordering.eq | _ => compare 9 (__kayo_tag_BuiltinOp y)
  | .ListLen => match y with | .ListLen => Ordering.eq | _ => compare 10 (__kayo_tag_BuiltinOp y)
  | .ListPush => match y with | .ListPush => Ordering.eq | _ => compare 11 (__kayo_tag_BuiltinOp y)
  | .ListGet => match y with | .ListGet => Ordering.eq | _ => compare 12 (__kayo_tag_BuiltinOp y)
  | .ListGetOr => match y with | .ListGetOr => Ordering.eq | _ => compare 13 (__kayo_tag_BuiltinOp y)
  | .ListSet => match y with | .ListSet => Ordering.eq | _ => compare 14 (__kayo_tag_BuiltinOp y)
  | .ListTake => match y with | .ListTake => Ordering.eq | _ => compare 15 (__kayo_tag_BuiltinOp y)
  | .ListDrop => match y with | .ListDrop => Ordering.eq | _ => compare 16 (__kayo_tag_BuiltinOp y)
  | .ListReverse => match y with | .ListReverse => Ordering.eq | _ => compare 17 (__kayo_tag_BuiltinOp y)
  | .ListConcat => match y with | .ListConcat => Ordering.eq | _ => compare 18 (__kayo_tag_BuiltinOp y)
  | .StrLen => match y with | .StrLen => Ordering.eq | _ => compare 19 (__kayo_tag_BuiltinOp y)
  | .StrConcat => match y with | .StrConcat => Ordering.eq | _ => compare 20 (__kayo_tag_BuiltinOp y)
  | .StrStartsWith => match y with | .StrStartsWith => Ordering.eq | _ => compare 21 (__kayo_tag_BuiltinOp y)
  | .StrEndsWith => match y with | .StrEndsWith => Ordering.eq | _ => compare 22 (__kayo_tag_BuiltinOp y)
  | .StrStripPrefix => match y with | .StrStripPrefix => Ordering.eq | _ => compare 23 (__kayo_tag_BuiltinOp y)
  | .StrStripSuffix => match y with | .StrStripSuffix => Ordering.eq | _ => compare 24 (__kayo_tag_BuiltinOp y)
  | .StrSlice => match y with | .StrSlice => Ordering.eq | _ => compare 25 (__kayo_tag_BuiltinOp y)
  | .StrByteAt => match y with | .StrByteAt => Ordering.eq | _ => compare 26 (__kayo_tag_BuiltinOp y)
  | .StrUnescapeLit => match y with | .StrUnescapeLit => Ordering.eq | _ => compare 27 (__kayo_tag_BuiltinOp y)
  | .BytesEmpty => match y with | .BytesEmpty => Ordering.eq | _ => compare 28 (__kayo_tag_BuiltinOp y)
  | .BytesFromU8 => match y with | .BytesFromU8 => Ordering.eq | _ => compare 29 (__kayo_tag_BuiltinOp y)
  | .BytesFromList => match y with | .BytesFromList => Ordering.eq | _ => compare 30 (__kayo_tag_BuiltinOp y)
  | .BytesZeros => match y with | .BytesZeros => Ordering.eq | _ => compare 31 (__kayo_tag_BuiltinOp y)
  | .BytesLen => match y with | .BytesLen => Ordering.eq | _ => compare 32 (__kayo_tag_BuiltinOp y)
  | .BytesGet => match y with | .BytesGet => Ordering.eq | _ => compare 33 (__kayo_tag_BuiltinOp y)
  | .BytesGetOr => match y with | .BytesGetOr => Ordering.eq | _ => compare 34 (__kayo_tag_BuiltinOp y)
  | .BytesSlice => match y with | .BytesSlice => Ordering.eq | _ => compare 35 (__kayo_tag_BuiltinOp y)
  | .BytesConcat => match y with | .BytesConcat => Ordering.eq | _ => compare 36 (__kayo_tag_BuiltinOp y)
  | .BytesToU256Be => match y with | .BytesToU256Be => Ordering.eq | _ => compare 37 (__kayo_tag_BuiltinOp y)
  | .BytesFromU256Be => match y with | .BytesFromU256Be => Ordering.eq | _ => compare 38 (__kayo_tag_BuiltinOp y)
  | .U256ToHex => match y with | .U256ToHex => Ordering.eq | _ => compare 39 (__kayo_tag_BuiltinOp y)
  | .U256FromHex => match y with | .U256FromHex => Ordering.eq | _ => compare 40 (__kayo_tag_BuiltinOp y)
  | .IntWrappingAdd a0 => match y with | .IntWrappingAdd b0 => (KayoCmp.kCmp a0 b0) | _ => compare 41 (__kayo_tag_BuiltinOp y)
  | .IntWrappingSub a0 => match y with | .IntWrappingSub b0 => (KayoCmp.kCmp a0 b0) | _ => compare 42 (__kayo_tag_BuiltinOp y)
  | .IntWrappingMul a0 => match y with | .IntWrappingMul b0 => (KayoCmp.kCmp a0 b0) | _ => compare 43 (__kayo_tag_BuiltinOp y)
  | .IntCheckedAdd a0 => match y with | .IntCheckedAdd b0 => (KayoCmp.kCmp a0 b0) | _ => compare 44 (__kayo_tag_BuiltinOp y)
  | .IntCheckedSub a0 => match y with | .IntCheckedSub b0 => (KayoCmp.kCmp a0 b0) | _ => compare 45 (__kayo_tag_BuiltinOp y)
  | .IntCheckedMul a0 => match y with | .IntCheckedMul b0 => (KayoCmp.kCmp a0 b0) | _ => compare 46 (__kayo_tag_BuiltinOp y)
  | .IntCheckedDiv a0 => match y with | .IntCheckedDiv b0 => (KayoCmp.kCmp a0 b0) | _ => compare 47 (__kayo_tag_BuiltinOp y)
  | .IntCheckedRem a0 => match y with | .IntCheckedRem b0 => (KayoCmp.kCmp a0 b0) | _ => compare 48 (__kayo_tag_BuiltinOp y)
  | .IntTruncDiv a0 => match y with | .IntTruncDiv b0 => (KayoCmp.kCmp a0 b0) | _ => compare 49 (__kayo_tag_BuiltinOp y)
  | .IntTruncRem a0 => match y with | .IntTruncRem b0 => (KayoCmp.kCmp a0 b0) | _ => compare 50 (__kayo_tag_BuiltinOp y)
  | .IntSaturatingAdd a0 => match y with | .IntSaturatingAdd b0 => (KayoCmp.kCmp a0 b0) | _ => compare 51 (__kayo_tag_BuiltinOp y)
  | .IntSaturatingSub a0 => match y with | .IntSaturatingSub b0 => (KayoCmp.kCmp a0 b0) | _ => compare 52 (__kayo_tag_BuiltinOp y)
  | .IntSaturatingMul a0 => match y with | .IntSaturatingMul b0 => (KayoCmp.kCmp a0 b0) | _ => compare 53 (__kayo_tag_BuiltinOp y)
  | .IntToStr a0 => match y with | .IntToStr b0 => (KayoCmp.kCmp a0 b0) | _ => compare 54 (__kayo_tag_BuiltinOp y)
  | .IntCast a0 a1 => match y with | .IntCast b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 55 (__kayo_tag_BuiltinOp y)
  | .FloatFromBits a0 => match y with | .FloatFromBits b0 => (KayoCmp.kCmp a0 b0) | _ => compare 56 (__kayo_tag_BuiltinOp y)
  | .FloatToBits a0 => match y with | .FloatToBits b0 => (KayoCmp.kCmp a0 b0) | _ => compare 57 (__kayo_tag_BuiltinOp y)
  | .FloatIsNaN a0 => match y with | .FloatIsNaN b0 => (KayoCmp.kCmp a0 b0) | _ => compare 58 (__kayo_tag_BuiltinOp y)
  | .FloatIsInfinite a0 => match y with | .FloatIsInfinite b0 => (KayoCmp.kCmp a0 b0) | _ => compare 59 (__kayo_tag_BuiltinOp y)
  | .FloatNeg a0 => match y with | .FloatNeg b0 => (KayoCmp.kCmp a0 b0) | _ => compare 60 (__kayo_tag_BuiltinOp y)
  | .FloatAbs a0 => match y with | .FloatAbs b0 => (KayoCmp.kCmp a0 b0) | _ => compare 61 (__kayo_tag_BuiltinOp y)
  | .FloatAdd a0 => match y with | .FloatAdd b0 => (KayoCmp.kCmp a0 b0) | _ => compare 62 (__kayo_tag_BuiltinOp y)
  | .FloatSub a0 => match y with | .FloatSub b0 => (KayoCmp.kCmp a0 b0) | _ => compare 63 (__kayo_tag_BuiltinOp y)
  | .FloatMul a0 => match y with | .FloatMul b0 => (KayoCmp.kCmp a0 b0) | _ => compare 64 (__kayo_tag_BuiltinOp y)
  | .FloatDiv a0 => match y with | .FloatDiv b0 => (KayoCmp.kCmp a0 b0) | _ => compare 65 (__kayo_tag_BuiltinOp y)
  | .FloatRem a0 => match y with | .FloatRem b0 => (KayoCmp.kCmp a0 b0) | _ => compare 66 (__kayo_tag_BuiltinOp y)
  | .FloatSqrt a0 => match y with | .FloatSqrt b0 => (KayoCmp.kCmp a0 b0) | _ => compare 67 (__kayo_tag_BuiltinOp y)
  | .FloatIeeeEq a0 => match y with | .FloatIeeeEq b0 => (KayoCmp.kCmp a0 b0) | _ => compare 68 (__kayo_tag_BuiltinOp y)
  | .FloatIeeeLt a0 => match y with | .FloatIeeeLt b0 => (KayoCmp.kCmp a0 b0) | _ => compare 69 (__kayo_tag_BuiltinOp y)
  | .FloatIeeeLe a0 => match y with | .FloatIeeeLe b0 => (KayoCmp.kCmp a0 b0) | _ => compare 70 (__kayo_tag_BuiltinOp y)
  | .FloatIeeeGt a0 => match y with | .FloatIeeeGt b0 => (KayoCmp.kCmp a0 b0) | _ => compare 71 (__kayo_tag_BuiltinOp y)
  | .FloatIeeeGe a0 => match y with | .FloatIeeeGe b0 => (KayoCmp.kCmp a0 b0) | _ => compare 72 (__kayo_tag_BuiltinOp y)
  | .FloatCast a0 a1 => match y with | .FloatCast b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 73 (__kayo_tag_BuiltinOp y)
  | .IntClz a0 => match y with | .IntClz b0 => (KayoCmp.kCmp a0 b0) | _ => compare 74 (__kayo_tag_BuiltinOp y)
  | .IntCtz a0 => match y with | .IntCtz b0 => (KayoCmp.kCmp a0 b0) | _ => compare 75 (__kayo_tag_BuiltinOp y)
  | .IntPopcnt a0 => match y with | .IntPopcnt b0 => (KayoCmp.kCmp a0 b0) | _ => compare 76 (__kayo_tag_BuiltinOp y)
  | .IntRotl a0 => match y with | .IntRotl b0 => (KayoCmp.kCmp a0 b0) | _ => compare 77 (__kayo_tag_BuiltinOp y)
  | .IntRotr a0 => match y with | .IntRotr b0 => (KayoCmp.kCmp a0 b0) | _ => compare 78 (__kayo_tag_BuiltinOp y)
  | .IntLtS a0 => match y with | .IntLtS b0 => (KayoCmp.kCmp a0 b0) | _ => compare 79 (__kayo_tag_BuiltinOp y)
  | .IntLeS a0 => match y with | .IntLeS b0 => (KayoCmp.kCmp a0 b0) | _ => compare 80 (__kayo_tag_BuiltinOp y)
  | .IntGtS a0 => match y with | .IntGtS b0 => (KayoCmp.kCmp a0 b0) | _ => compare 81 (__kayo_tag_BuiltinOp y)
  | .IntGeS a0 => match y with | .IntGeS b0 => (KayoCmp.kCmp a0 b0) | _ => compare 82 (__kayo_tag_BuiltinOp y)
  | .IntDivS a0 => match y with | .IntDivS b0 => (KayoCmp.kCmp a0 b0) | _ => compare 83 (__kayo_tag_BuiltinOp y)
  | .IntRemS a0 => match y with | .IntRemS b0 => (KayoCmp.kCmp a0 b0) | _ => compare 84 (__kayo_tag_BuiltinOp y)
  | .IntCheckedDivS a0 => match y with | .IntCheckedDivS b0 => (KayoCmp.kCmp a0 b0) | _ => compare 85 (__kayo_tag_BuiltinOp y)
  | .IntCheckedRemS a0 => match y with | .IntCheckedRemS b0 => (KayoCmp.kCmp a0 b0) | _ => compare 86 (__kayo_tag_BuiltinOp y)
  | .IntShrSMasked a0 => match y with | .IntShrSMasked b0 => (KayoCmp.kCmp a0 b0) | _ => compare 87 (__kayo_tag_BuiltinOp y)
  | .IntShrSSat a0 => match y with | .IntShrSSat b0 => (KayoCmp.kCmp a0 b0) | _ => compare 88 (__kayo_tag_BuiltinOp y)
  | .IntSext a0 => match y with | .IntSext b0 => (KayoCmp.kCmp a0 b0) | _ => compare 89 (__kayo_tag_BuiltinOp y)
instance : KayoCmp BuiltinOp := ⟨__kayo_cmp_BuiltinOp⟩
instance : BEq BuiltinOp := ⟨fun x y => __kayo_cmp_BuiltinOp x y == .eq⟩
instance : KayoKeyOrd BuiltinOp := ⟨fun x y => __kayo_cmp_BuiltinOp x y == .lt⟩
def __kayo_cmp_VarId (x y : VarId) : Ordering :=
  match x with
  | .Id a0 => match y with | .Id b0 => (KayoCmp.kCmp a0 b0)
instance : KayoCmp VarId := ⟨__kayo_cmp_VarId⟩
def __kayo_cmp_VarId.beq (x y : VarId) : Bool :=
  match x, y with
  | .Id a0, .Id b0 => a0 == b0
theorem __kayo_cmp_VarId.beq_eq (x y : VarId) : __kayo_cmp_VarId.beq x y = (__kayo_cmp_VarId x y == .eq) := by
  cases x with | Id a0 =>
  cases y with | Id b0 =>
  simp only [__kayo_cmp_VarId.beq, __kayo_cmp_VarId, KayoCmp.kCmp, ← Std.compare_beq_eq_beq]
instance : BEq VarId := ⟨__kayo_cmp_VarId.beq⟩
instance : KayoKeyOrd VarId := ⟨fun x y => __kayo_cmp_VarId x y == .lt⟩
def __kayo_tag_BitPart : BitPart → Nat
  | .Lit _ _ => 0
  | .Take _ _ => 1
def __kayo_cmp_BitPart (x y : BitPart) : Ordering :=
  match x with
  | .Lit a0 a1 => match y with | .Lit b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 0 (__kayo_tag_BitPart y)
  | .Take a0 a1 => match y with | .Take b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_BitPart y)
instance : KayoCmp BitPart := ⟨__kayo_cmp_BitPart⟩
instance : BEq BitPart := ⟨fun x y => __kayo_cmp_BitPart x y == .eq⟩
instance : KayoKeyOrd BitPart := ⟨fun x y => __kayo_cmp_BitPart x y == .lt⟩
def __kayo_tag_CorePat : CorePat → Nat
  | .Wild => 0
  | .Num _ => 1
  | .Float _ _ => 2
  | .True => 3
  | .False => 4
  | .Text _ => 5
  | .Bind _ => 6
  | .EqVar _ => 7
  | .At _ _ => 8
  | .Or _ _ => 9
  | .Pair _ _ => 10
  | .Some _ => 11
  | .None => 12
  | .Ok _ => 13
  | .Err _ => 14
  | .Ctor _ _ _ => 15
  | .Variant _ _ _ => 16
  | .Record _ _ => 17
  | .Bits _ => 18
  | .Nil => 19
  | .Single _ => 20
  | .Cons _ _ => 21
def __kayo_tag_FieldPat : FieldPat → Nat
  | .Field _ _ => 0
  | .Rest => 1
mutual
def __kayo_cmp_CorePat (x y : CorePat) : Ordering :=
  match x with
  | .Wild => match y with | .Wild => Ordering.eq | _ => compare 0 (__kayo_tag_CorePat y)
  | .Num a0 => match y with | .Num b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_CorePat y)
  | .Float a0 a1 => match y with | .Float b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 2 (__kayo_tag_CorePat y)
  | .True => match y with | .True => Ordering.eq | _ => compare 3 (__kayo_tag_CorePat y)
  | .False => match y with | .False => Ordering.eq | _ => compare 4 (__kayo_tag_CorePat y)
  | .Text a0 => match y with | .Text b0 => (KayoCmp.kCmp a0 b0) | _ => compare 5 (__kayo_tag_CorePat y)
  | .Bind a0 => match y with | .Bind b0 => (KayoCmp.kCmp a0 b0) | _ => compare 6 (__kayo_tag_CorePat y)
  | .EqVar a0 => match y with | .EqVar b0 => (KayoCmp.kCmp a0 b0) | _ => compare 7 (__kayo_tag_CorePat y)
  | .At a0 a1 => match y with | .At b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_CorePat a1 b1) | o => o) | _ => compare 8 (__kayo_tag_CorePat y)
  | .Or a0 a1 => match y with | .Or b0 b1 => (match (__kayo_cmp_CorePat a0 b0) with | .eq => (__kayo_cmp_CorePat a1 b1) | o => o) | _ => compare 9 (__kayo_tag_CorePat y)
  | .Pair a0 a1 => match y with | .Pair b0 b1 => (match (__kayo_cmp_CorePat a0 b0) with | .eq => (__kayo_cmp_CorePat a1 b1) | o => o) | _ => compare 10 (__kayo_tag_CorePat y)
  | .Some a0 => match y with | .Some b0 => (__kayo_cmp_CorePat a0 b0) | _ => compare 11 (__kayo_tag_CorePat y)
  | .None => match y with | .None => Ordering.eq | _ => compare 12 (__kayo_tag_CorePat y)
  | .Ok a0 => match y with | .Ok b0 => (__kayo_cmp_CorePat a0 b0) | _ => compare 13 (__kayo_tag_CorePat y)
  | .Err a0 => match y with | .Err b0 => (__kayo_cmp_CorePat a0 b0) | _ => compare 14 (__kayo_tag_CorePat y)
  | .Ctor a0 a1 a2 => match y with | .Ctor b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_CorePat_nested0 a2 b2) | o => o) | o => o) | _ => compare 15 (__kayo_tag_CorePat y)
  | .Variant a0 a1 a2 => match y with | .Variant b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_CorePat_nested1 a2 b2) | o => o) | o => o) | _ => compare 16 (__kayo_tag_CorePat y)
  | .Record a0 a1 => match y with | .Record b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_CorePat_nested1 a1 b1) | o => o) | _ => compare 17 (__kayo_tag_CorePat y)
  | .Bits a0 => match y with | .Bits b0 => (KayoCmp.kCmp a0 b0) | _ => compare 18 (__kayo_tag_CorePat y)
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 19 (__kayo_tag_CorePat y)
  | .Single a0 => match y with | .Single b0 => (__kayo_cmp_CorePat a0 b0) | _ => compare 20 (__kayo_tag_CorePat y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (__kayo_cmp_CorePat a0 b0) with | .eq => (__kayo_cmp_CorePat a1 b1) | o => o) | _ => compare 21 (__kayo_tag_CorePat y)
termination_by structural x
def __kayo_cmp_FieldPat (x y : FieldPat) : Ordering :=
  match x with
  | .Field a0 a1 => match y with | .Field b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_CorePat a1 b1) | o => o) | _ => compare 0 (__kayo_tag_FieldPat y)
  | .Rest => match y with | .Rest => Ordering.eq | _ => compare 1 (__kayo_tag_FieldPat y)
termination_by structural x
def __kayo_cmp_CorePat_nested0 (x y : (List CorePat)) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_CorePat a b) with | .eq => __kayo_cmp_CorePat_nested0 xs ys | o => o
termination_by structural x
def __kayo_cmp_CorePat_nested1 (x y : (List FieldPat)) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_FieldPat a b) with | .eq => __kayo_cmp_CorePat_nested1 xs ys | o => o
termination_by structural x
end
instance : KayoCmp CorePat := ⟨__kayo_cmp_CorePat⟩
instance : BEq CorePat := ⟨fun x y => __kayo_cmp_CorePat x y == .eq⟩
instance : KayoKeyOrd CorePat := ⟨fun x y => __kayo_cmp_CorePat x y == .lt⟩
instance : KayoCmp FieldPat := ⟨__kayo_cmp_FieldPat⟩
instance : BEq FieldPat := ⟨fun x y => __kayo_cmp_FieldPat x y == .eq⟩
instance : KayoKeyOrd FieldPat := ⟨fun x y => __kayo_cmp_FieldPat x y == .lt⟩
def __kayo_tag_MaybeExpr : MaybeExpr → Nat
  | .Absent => 0
  | .Present _ => 1
def __kayo_tag_Node : Node → Nat
  | .Unconstrained => 0
  | .Unit => 1
  | .Num _ => 2
  | .Float _ _ => 3
  | .True => 4
  | .False => 5
  | .Text _ => 6
  | .Var _ => 7
  | .Const _ => 8
  | .ConstParam _ => 9
  | .Coerce _ _ => 10
  | .Pair _ _ => 11
  | .Some _ => 12
  | .None => 13
  | .Ok _ => 14
  | .Err _ => 15
  | .List _ => 16
  | .Cons _ _ => 17
  | .Fold _ _ _ _ _ => 18
  | .Quant _ _ _ _ => 19
  | .Builtin _ _ => 20
  | .Call _ _ => 21
  | .CallInst _ _ _ _ => 22
  | .Ctor _ _ _ => 23
  | .Variant _ _ _ => 24
  | .Record _ _ _ => 25
  | .Field _ _ => 26
  | .Try _ _ => 27
  | .Assert _ _ => 28
  | .Let _ _ _ _ => 29
  | .If _ _ _ => 30
  | .Match _ _ => 31
  | .Unary _ _ => 32
  | .Binary _ _ _ _ => 33
  | .Is _ _ => 34
  | .HookCall _ _ _ => 35
mutual
def __kayo_cmp_Arm (x y : Arm) : Ordering :=
  match x with
  | .Case a0 a1 => match y with | .Case b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_CoreExpr a1 b1) | o => o)
termination_by structural x
def __kayo_cmp_CoreExpr (x y : CoreExpr) : Ordering :=
  match x with
  | .Typed a0 a1 => match y with | .Typed b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_Node a1 b1) | o => o)
termination_by structural x
def __kayo_cmp_FieldExpr (x y : FieldExpr) : Ordering :=
  match x with
  | .Field a0 a1 => match y with | .Field b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_CoreExpr a1 b1) | o => o)
termination_by structural x
def __kayo_cmp_MaybeExpr (x y : MaybeExpr) : Ordering :=
  match x with
  | .Absent => match y with | .Absent => Ordering.eq | _ => compare 0 (__kayo_tag_MaybeExpr y)
  | .Present a0 => match y with | .Present b0 => (__kayo_cmp_CoreExpr a0 b0) | _ => compare 1 (__kayo_tag_MaybeExpr y)
termination_by structural x
def __kayo_cmp_Node (x y : Node) : Ordering :=
  match x with
  | .Unconstrained => match y with | .Unconstrained => Ordering.eq | _ => compare 0 (__kayo_tag_Node y)
  | .Unit => match y with | .Unit => Ordering.eq | _ => compare 1 (__kayo_tag_Node y)
  | .Num a0 => match y with | .Num b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_Node y)
  | .Float a0 a1 => match y with | .Float b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 3 (__kayo_tag_Node y)
  | .True => match y with | .True => Ordering.eq | _ => compare 4 (__kayo_tag_Node y)
  | .False => match y with | .False => Ordering.eq | _ => compare 5 (__kayo_tag_Node y)
  | .Text a0 => match y with | .Text b0 => (KayoCmp.kCmp a0 b0) | _ => compare 6 (__kayo_tag_Node y)
  | .Var a0 => match y with | .Var b0 => (KayoCmp.kCmp a0 b0) | _ => compare 7 (__kayo_tag_Node y)
  | .Const a0 => match y with | .Const b0 => (KayoCmp.kCmp a0 b0) | _ => compare 8 (__kayo_tag_Node y)
  | .ConstParam a0 => match y with | .ConstParam b0 => (KayoCmp.kCmp a0 b0) | _ => compare 9 (__kayo_tag_Node y)
  | .Coerce a0 a1 => match y with | .Coerce b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_CoreExpr a1 b1) | o => o) | _ => compare 10 (__kayo_tag_Node y)
  | .Pair a0 a1 => match y with | .Pair b0 b1 => (match (__kayo_cmp_CoreExpr a0 b0) with | .eq => (__kayo_cmp_CoreExpr a1 b1) | o => o) | _ => compare 11 (__kayo_tag_Node y)
  | .Some a0 => match y with | .Some b0 => (__kayo_cmp_CoreExpr a0 b0) | _ => compare 12 (__kayo_tag_Node y)
  | .None => match y with | .None => Ordering.eq | _ => compare 13 (__kayo_tag_Node y)
  | .Ok a0 => match y with | .Ok b0 => (__kayo_cmp_CoreExpr a0 b0) | _ => compare 14 (__kayo_tag_Node y)
  | .Err a0 => match y with | .Err b0 => (__kayo_cmp_CoreExpr a0 b0) | _ => compare 15 (__kayo_tag_Node y)
  | .List a0 => match y with | .List b0 => (__kayo_cmp_Arm_nested0 a0 b0) | _ => compare 16 (__kayo_tag_Node y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (__kayo_cmp_CoreExpr a0 b0) with | .eq => (__kayo_cmp_CoreExpr a1 b1) | o => o) | _ => compare 17 (__kayo_tag_Node y)
  | .Fold a0 a1 a2 a3 a4 => match y with | .Fold b0 b1 b2 b3 b4 => (match (__kayo_cmp_CoreExpr a0 b0) with | .eq => (match (__kayo_cmp_CoreExpr a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (__kayo_cmp_CoreExpr a4 b4) | o => o) | o => o) | o => o) | o => o) | _ => compare 18 (__kayo_tag_Node y)
  | .Quant a0 a1 a2 a3 => match y with | .Quant b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (__kayo_cmp_CoreExpr a3 b3) | o => o) | o => o) | o => o) | _ => compare 19 (__kayo_tag_Node y)
  | .Builtin a0 a1 => match y with | .Builtin b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_Arm_nested0 a1 b1) | o => o) | _ => compare 20 (__kayo_tag_Node y)
  | .Call a0 a1 => match y with | .Call b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_Arm_nested0 a1 b1) | o => o) | _ => compare 21 (__kayo_tag_Node y)
  | .CallInst a0 a1 a2 a3 => match y with | .CallInst b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (__kayo_cmp_Arm_nested0 a3 b3) | o => o) | o => o) | o => o) | _ => compare 22 (__kayo_tag_Node y)
  | .Ctor a0 a1 a2 => match y with | .Ctor b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_Arm_nested0 a2 b2) | o => o) | o => o) | _ => compare 23 (__kayo_tag_Node y)
  | .Variant a0 a1 a2 => match y with | .Variant b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_Arm_nested1 a2 b2) | o => o) | o => o) | _ => compare 24 (__kayo_tag_Node y)
  | .Record a0 a1 a2 => match y with | .Record b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (__kayo_cmp_MaybeExpr a1 b1) with | .eq => (__kayo_cmp_Arm_nested1 a2 b2) | o => o) | o => o) | _ => compare 25 (__kayo_tag_Node y)
  | .Field a0 a1 => match y with | .Field b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_CoreExpr a1 b1) | o => o) | _ => compare 26 (__kayo_tag_Node y)
  | .Try a0 a1 => match y with | .Try b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_CoreExpr a1 b1) | o => o) | _ => compare 27 (__kayo_tag_Node y)
  | .Assert a0 a1 => match y with | .Assert b0 b1 => (match (__kayo_cmp_CoreExpr a0 b0) with | .eq => (__kayo_cmp_MaybeExpr a1 b1) | o => o) | _ => compare 28 (__kayo_tag_Node y)
  | .Let a0 a1 a2 a3 => match y with | .Let b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (__kayo_cmp_CoreExpr a2 b2) with | .eq => (__kayo_cmp_CoreExpr a3 b3) | o => o) | o => o) | o => o) | _ => compare 29 (__kayo_tag_Node y)
  | .If a0 a1 a2 => match y with | .If b0 b1 b2 => (match (__kayo_cmp_CoreExpr a0 b0) with | .eq => (match (__kayo_cmp_CoreExpr a1 b1) with | .eq => (__kayo_cmp_CoreExpr a2 b2) | o => o) | o => o) | _ => compare 30 (__kayo_tag_Node y)
  | .Match a0 a1 => match y with | .Match b0 b1 => (match (__kayo_cmp_CoreExpr a0 b0) with | .eq => (__kayo_cmp_Arm_nested2 a1 b1) | o => o) | _ => compare 31 (__kayo_tag_Node y)
  | .Unary a0 a1 => match y with | .Unary b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_CoreExpr a1 b1) | o => o) | _ => compare 32 (__kayo_tag_Node y)
  | .Binary a0 a1 a2 a3 => match y with | .Binary b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (__kayo_cmp_CoreExpr a2 b2) with | .eq => (__kayo_cmp_CoreExpr a3 b3) | o => o) | o => o) | o => o) | _ => compare 33 (__kayo_tag_Node y)
  | .Is a0 a1 => match y with | .Is b0 b1 => (match (__kayo_cmp_CoreExpr a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 34 (__kayo_tag_Node y)
  | .HookCall a0 a1 a2 => match y with | .HookCall b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_Arm_nested0 a2 b2) | o => o) | o => o) | _ => compare 35 (__kayo_tag_Node y)
termination_by structural x
def __kayo_cmp_Arm_nested0 (x y : (List CoreExpr)) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_CoreExpr a b) with | .eq => __kayo_cmp_Arm_nested0 xs ys | o => o
termination_by structural x
def __kayo_cmp_Arm_nested1 (x y : (List FieldExpr)) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_FieldExpr a b) with | .eq => __kayo_cmp_Arm_nested1 xs ys | o => o
termination_by structural x
def __kayo_cmp_Arm_nested2 (x y : (List Arm)) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_Arm a b) with | .eq => __kayo_cmp_Arm_nested2 xs ys | o => o
termination_by structural x
end
instance : KayoCmp Arm := ⟨__kayo_cmp_Arm⟩
instance : BEq Arm := ⟨fun x y => __kayo_cmp_Arm x y == .eq⟩
instance : KayoKeyOrd Arm := ⟨fun x y => __kayo_cmp_Arm x y == .lt⟩
instance : KayoCmp CoreExpr := ⟨__kayo_cmp_CoreExpr⟩
instance : BEq CoreExpr := ⟨fun x y => __kayo_cmp_CoreExpr x y == .eq⟩
instance : KayoKeyOrd CoreExpr := ⟨fun x y => __kayo_cmp_CoreExpr x y == .lt⟩
instance : KayoCmp FieldExpr := ⟨__kayo_cmp_FieldExpr⟩
instance : BEq FieldExpr := ⟨fun x y => __kayo_cmp_FieldExpr x y == .eq⟩
instance : KayoKeyOrd FieldExpr := ⟨fun x y => __kayo_cmp_FieldExpr x y == .lt⟩
instance : KayoCmp MaybeExpr := ⟨__kayo_cmp_MaybeExpr⟩
instance : BEq MaybeExpr := ⟨fun x y => __kayo_cmp_MaybeExpr x y == .eq⟩
instance : KayoKeyOrd MaybeExpr := ⟨fun x y => __kayo_cmp_MaybeExpr x y == .lt⟩
instance : KayoCmp Node := ⟨__kayo_cmp_Node⟩
instance : BEq Node := ⟨fun x y => __kayo_cmp_Node x y == .eq⟩
instance : KayoKeyOrd Node := ⟨fun x y => __kayo_cmp_Node x y == .lt⟩
def __kayo_cmp_Param (x y : Param) : Ordering :=
  match x with
  | .Arg a0 a1 => match y with | .Arg b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp Param := ⟨__kayo_cmp_Param⟩
instance : BEq Param := ⟨fun x y => __kayo_cmp_Param x y == .eq⟩
instance : KayoKeyOrd Param := ⟨fun x y => __kayo_cmp_Param x y == .lt⟩
def __kayo_cmp_CoreAbiFnSig (x y : CoreAbiFnSig) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp CoreAbiFnSig := ⟨__kayo_cmp_CoreAbiFnSig⟩
instance : BEq CoreAbiFnSig := ⟨fun x y => __kayo_cmp_CoreAbiFnSig x y == .eq⟩
instance : KayoKeyOrd CoreAbiFnSig := ⟨fun x y => __kayo_cmp_CoreAbiFnSig x y == .lt⟩
def __kayo_cmp_CoreAbiRuleSig (x y : CoreAbiRuleSig) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp CoreAbiRuleSig := ⟨__kayo_cmp_CoreAbiRuleSig⟩
instance : BEq CoreAbiRuleSig := ⟨fun x y => __kayo_cmp_CoreAbiRuleSig x y == .eq⟩
instance : KayoKeyOrd CoreAbiRuleSig := ⟨fun x y => __kayo_cmp_CoreAbiRuleSig x y == .lt⟩
def __kayo_tag_CoreGenericParam : CoreGenericParam → Nat
  | .Type _ _ => 0
  | .ConstNat _ _ => 1
  | .RefBound _ _ _ => 2
def __kayo_cmp_CoreGenericParam (x y : CoreGenericParam) : Ordering :=
  match x with
  | .Type a0 a1 => match y with | .Type b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 0 (__kayo_tag_CoreGenericParam y)
  | .ConstNat a0 a1 => match y with | .ConstNat b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_CoreGenericParam y)
  | .RefBound a0 a1 a2 => match y with | .RefBound b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 2 (__kayo_tag_CoreGenericParam y)
instance : KayoCmp CoreGenericParam := ⟨__kayo_cmp_CoreGenericParam⟩
instance : BEq CoreGenericParam := ⟨fun x y => __kayo_cmp_CoreGenericParam x y == .eq⟩
instance : KayoKeyOrd CoreGenericParam := ⟨fun x y => __kayo_cmp_CoreGenericParam x y == .lt⟩
def __kayo_cmp_CoreUsingLawGroup (x y : CoreUsingLawGroup) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp CoreUsingLawGroup := ⟨__kayo_cmp_CoreUsingLawGroup⟩
instance : BEq CoreUsingLawGroup := ⟨fun x y => __kayo_cmp_CoreUsingLawGroup x y == .eq⟩
instance : KayoKeyOrd CoreUsingLawGroup := ⟨fun x y => __kayo_cmp_CoreUsingLawGroup x y == .lt⟩
def __kayo_cmp_CoreLawHeader (x y : CoreLawHeader) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp CoreLawHeader := ⟨__kayo_cmp_CoreLawHeader⟩
instance : BEq CoreLawHeader := ⟨fun x y => __kayo_cmp_CoreLawHeader x y == .eq⟩
instance : KayoKeyOrd CoreLawHeader := ⟨fun x y => __kayo_cmp_CoreLawHeader x y == .lt⟩
def __kayo_cmp_CoreAbi (x y : CoreAbi) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 => match y with | .mk b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp CoreAbi := ⟨__kayo_cmp_CoreAbi⟩
instance : BEq CoreAbi := ⟨fun x y => __kayo_cmp_CoreAbi x y == .eq⟩
instance : KayoKeyOrd CoreAbi := ⟨fun x y => __kayo_cmp_CoreAbi x y == .lt⟩
def __kayo_cmp_CoreConst (x y : CoreConst) : Ordering :=
  match x with
  | .Const a0 a1 a2 => match y with | .Const b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp CoreConst := ⟨__kayo_cmp_CoreConst⟩
instance : BEq CoreConst := ⟨fun x y => __kayo_cmp_CoreConst x y == .eq⟩
instance : KayoKeyOrd CoreConst := ⟨fun x y => __kayo_cmp_CoreConst x y == .lt⟩
def __kayo_cmp_CoreCrashRuleRef (x y : CoreCrashRuleRef) : Ordering :=
  match x with
  | .mk a0 a1 => match y with | .mk b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp CoreCrashRuleRef := ⟨__kayo_cmp_CoreCrashRuleRef⟩
def __kayo_cmp_CoreCrashRuleRef.beq (x y : CoreCrashRuleRef) : Bool :=
  match x, y with
  | .mk a0 a1, .mk b0 b1 => a0 == b0 && a1 == b1
theorem __kayo_cmp_CoreCrashRuleRef.beq_eq (x y : CoreCrashRuleRef) : __kayo_cmp_CoreCrashRuleRef.beq x y = (__kayo_cmp_CoreCrashRuleRef x y == .eq) := by
  cases x with | mk a0 a1 =>
  cases y with | mk b0 b1 =>
  simp only [__kayo_cmp_CoreCrashRuleRef.beq, __kayo_cmp_CoreCrashRuleRef, KayoCmp.kCmp, ← Std.compare_beq_eq_beq]
  cases compare a0 b0 <;> rfl
instance : BEq CoreCrashRuleRef := ⟨__kayo_cmp_CoreCrashRuleRef.beq⟩
instance : KayoKeyOrd CoreCrashRuleRef := ⟨fun x y => __kayo_cmp_CoreCrashRuleRef x y == .lt⟩
def __kayo_cmp_CoreCrashClause (x y : CoreCrashClause) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp CoreCrashClause := ⟨__kayo_cmp_CoreCrashClause⟩
instance : BEq CoreCrashClause := ⟨fun x y => __kayo_cmp_CoreCrashClause x y == .eq⟩
instance : KayoKeyOrd CoreCrashClause := ⟨fun x y => __kayo_cmp_CoreCrashClause x y == .lt⟩
def __kayo_cmp_CoreDeclMod (x y : CoreDeclMod) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp CoreDeclMod := ⟨__kayo_cmp_CoreDeclMod⟩
def __kayo_cmp_CoreDeclMod.beq (x y : CoreDeclMod) : Bool :=
  match x, y with
  | .mk a0 a1 a2, .mk b0 b1 b2 => a0 == b0 && a1 == b1 && a2 == b2
theorem __kayo_cmp_CoreDeclMod.beq_eq (x y : CoreDeclMod) : __kayo_cmp_CoreDeclMod.beq x y = (__kayo_cmp_CoreDeclMod x y == .eq) := by
  cases x with | mk a0 a1 a2 =>
  cases y with | mk b0 b1 b2 =>
  simp only [__kayo_cmp_CoreDeclMod.beq, __kayo_cmp_CoreDeclMod, KayoCmp.kCmp, ← Std.compare_beq_eq_beq]
  cases compare a0 b0 <;> try rfl
  cases compare a1 b1 <;> rfl
instance : BEq CoreDeclMod := ⟨__kayo_cmp_CoreDeclMod.beq⟩
instance : KayoKeyOrd CoreDeclMod := ⟨fun x y => __kayo_cmp_CoreDeclMod x y == .lt⟩
def __kayo_tag_CoreVal : CoreVal → Nat
  | .Unit => 0
  | .Num _ _ => 1
  | .Float _ _ => 2
  | .Bool _ => 3
  | .Text _ => 4
  | .Raw _ => 5
  | .Opt _ => 6
  | .Outcome _ => 7
  | .Pair _ _ => 8
  | .Seq _ => 9
  | .Dict _ => 10
  | .Keys _ => 11
  | .Record _ _ => 12
  | .Ctor _ _ _ => 13
  | .Variant _ _ _ => 14
mutual
def __kayo_cmp_CoreVal (x y : CoreVal) : Ordering :=
  match x with
  | .Unit => match y with | .Unit => Ordering.eq | _ => compare 0 (__kayo_tag_CoreVal y)
  | .Num a0 a1 => match y with | .Num b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_CoreVal y)
  | .Float a0 a1 => match y with | .Float b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 2 (__kayo_tag_CoreVal y)
  | .Bool a0 => match y with | .Bool b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_CoreVal y)
  | .Text a0 => match y with | .Text b0 => (KayoCmp.kCmp a0 b0) | _ => compare 4 (__kayo_tag_CoreVal y)
  | .Raw a0 => match y with | .Raw b0 => (KayoCmp.kCmp a0 b0) | _ => compare 5 (__kayo_tag_CoreVal y)
  | .Opt a0 => match y with | .Opt b0 => (__kayo_cmp_CoreVal_nested0 a0 b0) | _ => compare 6 (__kayo_tag_CoreVal y)
  | .Outcome a0 => match y with | .Outcome b0 => (__kayo_cmp_CoreVal_nested1 a0 b0) | _ => compare 7 (__kayo_tag_CoreVal y)
  | .Pair a0 a1 => match y with | .Pair b0 b1 => (match (__kayo_cmp_CoreVal a0 b0) with | .eq => (__kayo_cmp_CoreVal a1 b1) | o => o) | _ => compare 8 (__kayo_tag_CoreVal y)
  | .Seq a0 => match y with | .Seq b0 => (__kayo_cmp_CoreVal_nested2 a0 b0) | _ => compare 9 (__kayo_tag_CoreVal y)
  | .Dict a0 => match y with | .Dict b0 => (__kayo_cmp_CoreVal_nested3 a0 b0) | _ => compare 10 (__kayo_tag_CoreVal y)
  | .Keys a0 => match y with | .Keys b0 => (__kayo_cmp_CoreVal_nested3 a0 b0) | _ => compare 11 (__kayo_tag_CoreVal y)
  | .Record a0 a1 => match y with | .Record b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_CoreVal_nested4 a1 b1) | o => o) | _ => compare 12 (__kayo_tag_CoreVal y)
  | .Ctor a0 a1 a2 => match y with | .Ctor b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_CoreVal_nested2 a2 b2) | o => o) | o => o) | _ => compare 13 (__kayo_tag_CoreVal y)
  | .Variant a0 a1 a2 => match y with | .Variant b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_CoreVal_nested4 a2 b2) | o => o) | o => o) | _ => compare 14 (__kayo_tag_CoreVal y)
termination_by structural x
def __kayo_cmp_CoreVal_nested0 (x y : (Option CoreVal)) : Ordering :=
  match x, y with
  | some a, some b => (__kayo_cmp_CoreVal a b)
  | some _, none => .lt
  | none, some _ => .gt
  | none, none => .eq
termination_by structural x
def __kayo_cmp_CoreVal_nested1 (x y : (Except CoreVal CoreVal)) : Ordering :=
  match x, y with
  | .ok a, .ok b => (__kayo_cmp_CoreVal a b)
  | .error c, .error d => (__kayo_cmp_CoreVal c d)
  | .ok _, .error _ => .lt
  | .error _, .ok _ => .gt
termination_by structural x
def __kayo_cmp_CoreVal_nested2 (x y : (List CoreVal)) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_CoreVal a b) with | .eq => __kayo_cmp_CoreVal_nested2 xs ys | o => o
termination_by structural x
def __kayo_cmp_CoreVal_nested3 (x y : (KayoMap CoreVal CoreVal)) : Ordering :=
  match x, y with
  | ⟨a⟩, ⟨b⟩ => (__kayo_cmp_CoreVal_nested5 a b)
termination_by structural x
def __kayo_cmp_CoreVal_nested4 (x y : (KayoMap String CoreVal)) : Ordering :=
  match x, y with
  | ⟨a⟩, ⟨b⟩ => (__kayo_cmp_CoreVal_nested6 a b)
termination_by structural x
def __kayo_cmp_CoreVal_nested5 (x y : (List (CoreVal × CoreVal))) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_CoreVal_nested7 a b) with | .eq => __kayo_cmp_CoreVal_nested5 xs ys | o => o
termination_by structural x
def __kayo_cmp_CoreVal_nested6 (x y : (List (String × CoreVal))) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_CoreVal_nested8 a b) with | .eq => __kayo_cmp_CoreVal_nested6 xs ys | o => o
termination_by structural x
def __kayo_cmp_CoreVal_nested7 (x y : (CoreVal × CoreVal)) : Ordering :=
  match x, y with
  | (a,c), (b,d) => match (__kayo_cmp_CoreVal a b) with | .eq => (__kayo_cmp_CoreVal c d) | o => o
termination_by structural x
def __kayo_cmp_CoreVal_nested8 (x y : (String × CoreVal)) : Ordering :=
  match x, y with
  | (a,c), (b,d) => match (KayoCmp.kCmp a b) with | .eq => (__kayo_cmp_CoreVal c d) | o => o
termination_by structural x
end
instance : KayoCmp CoreVal := ⟨__kayo_cmp_CoreVal⟩
instance : BEq CoreVal := ⟨fun x y => __kayo_cmp_CoreVal x y == .eq⟩
instance : KayoKeyOrd CoreVal := ⟨fun x y => __kayo_cmp_CoreVal x y == .lt⟩
def __kayo_tag_ParamName : ParamName → Nat
  | .Name _ => 0
  | .ConstNat _ => 1
  | .ConstNatMin _ _ => 2
def __kayo_cmp_ParamName (x y : ParamName) : Ordering :=
  match x with
  | .Name a0 => match y with | .Name b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_ParamName y)
  | .ConstNat a0 => match y with | .ConstNat b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_ParamName y)
  | .ConstNatMin a0 a1 => match y with | .ConstNatMin b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 2 (__kayo_tag_ParamName y)
instance : KayoCmp ParamName := ⟨__kayo_cmp_ParamName⟩
instance : BEq ParamName := ⟨fun x y => __kayo_cmp_ParamName x y == .eq⟩
instance : KayoKeyOrd ParamName := ⟨fun x y => __kayo_cmp_ParamName x y == .lt⟩
def __kayo_cmp_CoreFn (x y : CoreFn) : Ordering :=
  match x with
  | .Fn a0 a1 a2 a3 a4 a5 a6 a7 => match y with | .Fn b0 b1 b2 b3 b4 b5 b6 b7 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (KayoCmp.kCmp a7 b7) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp CoreFn := ⟨__kayo_cmp_CoreFn⟩
instance : BEq CoreFn := ⟨fun x y => __kayo_cmp_CoreFn x y == .eq⟩
instance : KayoKeyOrd CoreFn := ⟨fun x y => __kayo_cmp_CoreFn x y == .lt⟩
def __kayo_cmp_CoreGrammarRule (x y : CoreGrammarRule) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp CoreGrammarRule := ⟨__kayo_cmp_CoreGrammarRule⟩
instance : BEq CoreGrammarRule := ⟨fun x y => __kayo_cmp_CoreGrammarRule x y == .eq⟩
instance : KayoKeyOrd CoreGrammarRule := ⟨fun x y => __kayo_cmp_CoreGrammarRule x y == .lt⟩
def __kayo_cmp_CoreTokenSpec (x y : CoreTokenSpec) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp CoreTokenSpec := ⟨__kayo_cmp_CoreTokenSpec⟩
def __kayo_cmp_CoreTokenSpec.beq (x y : CoreTokenSpec) : Bool :=
  match x, y with
  | .mk a0 a1 a2, .mk b0 b1 b2 => a0 == b0 && a1 == b1 && a2 == b2
theorem __kayo_cmp_CoreTokenSpec.beq_eq (x y : CoreTokenSpec) : __kayo_cmp_CoreTokenSpec.beq x y = (__kayo_cmp_CoreTokenSpec x y == .eq) := by
  cases x with | mk a0 a1 a2 =>
  cases y with | mk b0 b1 b2 =>
  simp only [__kayo_cmp_CoreTokenSpec.beq, __kayo_cmp_CoreTokenSpec, KayoCmp.kCmp, ← Std.compare_beq_eq_beq]
  cases compare a0 b0 <;> try rfl
  cases compare a1 b1 <;> rfl
instance : BEq CoreTokenSpec := ⟨__kayo_cmp_CoreTokenSpec.beq⟩
instance : KayoKeyOrd CoreTokenSpec := ⟨fun x y => __kayo_cmp_CoreTokenSpec x y == .lt⟩
def __kayo_cmp_CoreGrammar (x y : CoreGrammar) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp CoreGrammar := ⟨__kayo_cmp_CoreGrammar⟩
instance : BEq CoreGrammar := ⟨fun x y => __kayo_cmp_CoreGrammar x y == .eq⟩
instance : KayoKeyOrd CoreGrammar := ⟨fun x y => __kayo_cmp_CoreGrammar x y == .lt⟩
def __kayo_cmp_CoreHookFn (x y : CoreHookFn) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp CoreHookFn := ⟨__kayo_cmp_CoreHookFn⟩
instance : BEq CoreHookFn := ⟨fun x y => __kayo_cmp_CoreHookFn x y == .eq⟩
instance : KayoKeyOrd CoreHookFn := ⟨fun x y => __kayo_cmp_CoreHookFn x y == .lt⟩
def __kayo_cmp_CoreHook (x y : CoreHook) : Ordering :=
  match x with
  | .mk a0 a1 => match y with | .mk b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp CoreHook := ⟨__kayo_cmp_CoreHook⟩
instance : BEq CoreHook := ⟨fun x y => __kayo_cmp_CoreHook x y == .eq⟩
instance : KayoKeyOrd CoreHook := ⟨fun x y => __kayo_cmp_CoreHook x y == .lt⟩
def __kayo_cmp_CoreHookBind (x y : CoreHookBind) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp CoreHookBind := ⟨__kayo_cmp_CoreHookBind⟩
instance : BEq CoreHookBind := ⟨fun x y => __kayo_cmp_CoreHookBind x y == .eq⟩
instance : KayoKeyOrd CoreHookBind := ⟨fun x y => __kayo_cmp_CoreHookBind x y == .lt⟩
def __kayo_tag_CoreLaw : CoreLaw → Nat
  | .Expr _ _ => 0
  | .Steps _ _ _ _ _ => 1
  | .Runs _ _ _ _ => 2
def __kayo_cmp_CoreLaw (x y : CoreLaw) : Ordering :=
  match x with
  | .Expr a0 a1 => match y with | .Expr b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 0 (__kayo_tag_CoreLaw y)
  | .Steps a0 a1 a2 a3 a4 => match y with | .Steps b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o) | _ => compare 1 (__kayo_tag_CoreLaw y)
  | .Runs a0 a1 a2 a3 => match y with | .Runs b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 2 (__kayo_tag_CoreLaw y)
instance : KayoCmp CoreLaw := ⟨__kayo_cmp_CoreLaw⟩
instance : BEq CoreLaw := ⟨fun x y => __kayo_cmp_CoreLaw x y == .eq⟩
instance : KayoKeyOrd CoreLaw := ⟨fun x y => __kayo_cmp_CoreLaw x y == .lt⟩
def __kayo_cmp_CoreLawGroup (x y : CoreLawGroup) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp CoreLawGroup := ⟨__kayo_cmp_CoreLawGroup⟩
instance : BEq CoreLawGroup := ⟨fun x y => __kayo_cmp_CoreLawGroup x y == .eq⟩
instance : KayoKeyOrd CoreLawGroup := ⟨fun x y => __kayo_cmp_CoreLawGroup x y == .lt⟩
def __kayo_cmp_CoreStateTrans (x y : CoreStateTrans) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp CoreStateTrans := ⟨__kayo_cmp_CoreStateTrans⟩
instance : BEq CoreStateTrans := ⟨fun x y => __kayo_cmp_CoreStateTrans x y == .eq⟩
instance : KayoKeyOrd CoreStateTrans := ⟨fun x y => __kayo_cmp_CoreStateTrans x y == .lt⟩
def __kayo_cmp_CoreTapeDiff (x y : CoreTapeDiff) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp CoreTapeDiff := ⟨__kayo_cmp_CoreTapeDiff⟩
instance : BEq CoreTapeDiff := ⟨fun x y => __kayo_cmp_CoreTapeDiff x y == .eq⟩
instance : KayoKeyOrd CoreTapeDiff := ⟨fun x y => __kayo_cmp_CoreTapeDiff x y == .lt⟩
def __kayo_tag_CoreWhere : CoreWhere → Nat
  | .Requires _ => 0
  | .Let _ _ _ => 1
  | .Emit _ => 2
def __kayo_cmp_CoreWhere (x y : CoreWhere) : Ordering :=
  match x with
  | .Requires a0 => match y with | .Requires b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_CoreWhere y)
  | .Let a0 a1 a2 => match y with | .Let b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 1 (__kayo_tag_CoreWhere y)
  | .Emit a0 => match y with | .Emit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_CoreWhere y)
instance : KayoCmp CoreWhere := ⟨__kayo_cmp_CoreWhere⟩
instance : BEq CoreWhere := ⟨fun x y => __kayo_cmp_CoreWhere x y == .eq⟩
instance : KayoKeyOrd CoreWhere := ⟨fun x y => __kayo_cmp_CoreWhere x y == .lt⟩
def __kayo_cmp_CoreRule (x y : CoreRule) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (KayoCmp.kCmp a6 b6) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp CoreRule := ⟨__kayo_cmp_CoreRule⟩
instance : BEq CoreRule := ⟨fun x y => __kayo_cmp_CoreRule x y == .eq⟩
instance : KayoKeyOrd CoreRule := ⟨fun x y => __kayo_cmp_CoreRule x y == .lt⟩
def __kayo_cmp_CoreTape (x y : CoreTape) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp CoreTape := ⟨__kayo_cmp_CoreTape⟩
instance : BEq CoreTape := ⟨fun x y => __kayo_cmp_CoreTape x y == .eq⟩
instance : KayoKeyOrd CoreTape := ⟨fun x y => __kayo_cmp_CoreTape x y == .lt⟩
def __kayo_cmp_FieldTy (x y : FieldTy) : Ordering :=
  match x with
  | .Field a0 a1 => match y with | .Field b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp FieldTy := ⟨__kayo_cmp_FieldTy⟩
instance : BEq FieldTy := ⟨fun x y => __kayo_cmp_FieldTy x y == .eq⟩
instance : KayoKeyOrd FieldTy := ⟨fun x y => __kayo_cmp_FieldTy x y == .lt⟩
def __kayo_tag_Variant : Variant → Nat
  | .Unit _ => 0
  | .Tuple _ _ => 1
  | .Record _ _ => 2
def __kayo_cmp_Variant (x y : Variant) : Ordering :=
  match x with
  | .Unit a0 => match y with | .Unit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_Variant y)
  | .Tuple a0 a1 => match y with | .Tuple b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_Variant y)
  | .Record a0 a1 => match y with | .Record b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 2 (__kayo_tag_Variant y)
instance : KayoCmp Variant := ⟨__kayo_cmp_Variant⟩
instance : BEq Variant := ⟨fun x y => __kayo_cmp_Variant x y == .eq⟩
instance : KayoKeyOrd Variant := ⟨fun x y => __kayo_cmp_Variant x y == .lt⟩
def __kayo_cmp_CoreMachine (x y : CoreMachine) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (KayoCmp.kCmp a6 b6) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp CoreMachine := ⟨__kayo_cmp_CoreMachine⟩
instance : BEq CoreMachine := ⟨fun x y => __kayo_cmp_CoreMachine x y == .eq⟩
instance : KayoKeyOrd CoreMachine := ⟨fun x y => __kayo_cmp_CoreMachine x y == .lt⟩
def __kayo_cmp_CoreMachineHeader (x y : CoreMachineHeader) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp CoreMachineHeader := ⟨__kayo_cmp_CoreMachineHeader⟩
instance : BEq CoreMachineHeader := ⟨fun x y => __kayo_cmp_CoreMachineHeader x y == .eq⟩
instance : KayoKeyOrd CoreMachineHeader := ⟨fun x y => __kayo_cmp_CoreMachineHeader x y == .lt⟩
def __kayo_cmp_CoreMappingArm (x y : CoreMappingArm) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp CoreMappingArm := ⟨__kayo_cmp_CoreMappingArm⟩
instance : BEq CoreMappingArm := ⟨fun x y => __kayo_cmp_CoreMappingArm x y == .eq⟩
instance : KayoKeyOrd CoreMappingArm := ⟨fun x y => __kayo_cmp_CoreMappingArm x y == .lt⟩
def __kayo_cmp_CoreMapping (x y : CoreMapping) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp CoreMapping := ⟨__kayo_cmp_CoreMapping⟩
instance : BEq CoreMapping := ⟨fun x y => __kayo_cmp_CoreMapping x y == .eq⟩
instance : KayoKeyOrd CoreMapping := ⟨fun x y => __kayo_cmp_CoreMapping x y == .lt⟩
def __kayo_cmp_CoreModule (x y : CoreModule) : Ordering :=
  match x with
  | .mk a0 a1 => match y with | .mk b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp CoreModule := ⟨__kayo_cmp_CoreModule⟩
def __kayo_cmp_CoreModule.beq (x y : CoreModule) : Bool :=
  match x, y with
  | .mk a0 a1, .mk b0 b1 => a0 == b0 && a1 == b1
theorem __kayo_cmp_CoreModule.beq_eq (x y : CoreModule) : __kayo_cmp_CoreModule.beq x y = (__kayo_cmp_CoreModule x y == .eq) := by
  cases x with | mk a0 a1 =>
  cases y with | mk b0 b1 =>
  simp only [__kayo_cmp_CoreModule.beq, __kayo_cmp_CoreModule, KayoCmp.kCmp, ← Std.compare_beq_eq_beq]
  cases compare a0 b0 <;> rfl
instance : BEq CoreModule := ⟨__kayo_cmp_CoreModule.beq⟩
instance : KayoKeyOrd CoreModule := ⟨fun x y => __kayo_cmp_CoreModule x y == .lt⟩
def __kayo_cmp_CoreOverlap (x y : CoreOverlap) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp CoreOverlap := ⟨__kayo_cmp_CoreOverlap⟩
def __kayo_cmp_CoreOverlap.beq (x y : CoreOverlap) : Bool :=
  match x, y with
  | .mk a0 a1 a2 a3, .mk b0 b1 b2 b3 => a0 == b0 && a1 == b1 && a2 == b2 && a3 == b3
theorem __kayo_cmp_CoreOverlap.beq_eq (x y : CoreOverlap) : __kayo_cmp_CoreOverlap.beq x y = (__kayo_cmp_CoreOverlap x y == .eq) := by
  cases x with | mk a0 a1 a2 a3 =>
  cases y with | mk b0 b1 b2 b3 =>
  simp only [__kayo_cmp_CoreOverlap.beq, __kayo_cmp_CoreOverlap, KayoCmp.kCmp, ← Std.compare_beq_eq_beq]
  cases compare a0 b0 <;> try rfl
  cases compare a1 b1 <;> try rfl
  cases compare a2 b2 <;> rfl
instance : BEq CoreOverlap := ⟨__kayo_cmp_CoreOverlap.beq⟩
instance : KayoKeyOrd CoreOverlap := ⟨fun x y => __kayo_cmp_CoreOverlap x y == .lt⟩
def __kayo_cmp_CoreTest (x y : CoreTest) : Ordering :=
  match x with
  | .Test a0 a1 => match y with | .Test b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp CoreTest := ⟨__kayo_cmp_CoreTest⟩
instance : BEq CoreTest := ⟨fun x y => __kayo_cmp_CoreTest x y == .eq⟩
instance : KayoKeyOrd CoreTest := ⟨fun x y => __kayo_cmp_CoreTest x y == .lt⟩
def __kayo_tag_DataDecl : DataDecl → Nat
  | .Struct _ _ _ => 0
  | .Enum _ _ _ => 1
def __kayo_cmp_DataDecl (x y : DataDecl) : Ordering :=
  match x with
  | .Struct a0 a1 a2 => match y with | .Struct b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 0 (__kayo_tag_DataDecl y)
  | .Enum a0 a1 a2 => match y with | .Enum b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 1 (__kayo_tag_DataDecl y)
instance : KayoCmp DataDecl := ⟨__kayo_cmp_DataDecl⟩
instance : BEq DataDecl := ⟨fun x y => __kayo_cmp_DataDecl x y == .eq⟩
instance : KayoKeyOrd DataDecl := ⟨fun x y => __kayo_cmp_DataDecl x y == .lt⟩
def __kayo_cmp_CoreProgram (x y : CoreProgram) : Ordering :=
  match x with
  | .Program a0 a1 a2 a3 => match y with | .Program b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp CoreProgram := ⟨__kayo_cmp_CoreProgram⟩
instance : BEq CoreProgram := ⟨fun x y => __kayo_cmp_CoreProgram x y == .eq⟩
instance : KayoKeyOrd CoreProgram := ⟨fun x y => __kayo_cmp_CoreProgram x y == .lt⟩
def __kayo_cmp_CoreQuery (x y : CoreQuery) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp CoreQuery := ⟨__kayo_cmp_CoreQuery⟩
instance : BEq CoreQuery := ⟨fun x y => __kayo_cmp_CoreQuery x y == .eq⟩
instance : KayoKeyOrd CoreQuery := ⟨fun x y => __kayo_cmp_CoreQuery x y == .lt⟩
def __kayo_cmp_CoreTapeGroup (x y : CoreTapeGroup) : Ordering :=
  match x with
  | .mk a0 a1 => match y with | .mk b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp CoreTapeGroup := ⟨__kayo_cmp_CoreTapeGroup⟩
instance : BEq CoreTapeGroup := ⟨fun x y => __kayo_cmp_CoreTapeGroup x y == .eq⟩
instance : KayoKeyOrd CoreTapeGroup := ⟨fun x y => __kayo_cmp_CoreTapeGroup x y == .lt⟩
def __kayo_cmp_CoreTestFull (x y : CoreTestFull) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp CoreTestFull := ⟨__kayo_cmp_CoreTestFull⟩
instance : BEq CoreTestFull := ⟨fun x y => __kayo_cmp_CoreTestFull x y == .eq⟩
instance : KayoKeyOrd CoreTestFull := ⟨fun x y => __kayo_cmp_CoreTestFull x y == .lt⟩
def __kayo_cmp_CoreProgramFull (x y : CoreProgramFull) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (match (KayoCmp.kCmp a7 b7) with | .eq => (match (KayoCmp.kCmp a8 b8) with | .eq => (match (KayoCmp.kCmp a9 b9) with | .eq => (match (KayoCmp.kCmp a10 b10) with | .eq => (match (KayoCmp.kCmp a11 b11) with | .eq => (match (KayoCmp.kCmp a12 b12) with | .eq => (match (KayoCmp.kCmp a13 b13) with | .eq => (match (KayoCmp.kCmp a14 b14) with | .eq => (KayoCmp.kCmp a15 b15) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp CoreProgramFull := ⟨__kayo_cmp_CoreProgramFull⟩
instance : BEq CoreProgramFull := ⟨fun x y => __kayo_cmp_CoreProgramFull x y == .eq⟩
instance : KayoKeyOrd CoreProgramFull := ⟨fun x y => __kayo_cmp_CoreProgramFull x y == .lt⟩
def __kayo_cmp_CoreRefinement (x y : CoreRefinement) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (match (KayoCmp.kCmp a7 b7) with | .eq => (KayoCmp.kCmp a8 b8) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp CoreRefinement := ⟨__kayo_cmp_CoreRefinement⟩
instance : BEq CoreRefinement := ⟨fun x y => __kayo_cmp_CoreRefinement x y == .eq⟩
instance : KayoKeyOrd CoreRefinement := ⟨fun x y => __kayo_cmp_CoreRefinement x y == .lt⟩
def __kayo_cmp_CoreRelation (x y : CoreRelation) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp CoreRelation := ⟨__kayo_cmp_CoreRelation⟩
instance : BEq CoreRelation := ⟨fun x y => __kayo_cmp_CoreRelation x y == .eq⟩
instance : KayoKeyOrd CoreRelation := ⟨fun x y => __kayo_cmp_CoreRelation x y == .lt⟩
def __kayo_cmp_CoreUseLawGroup (x y : CoreUseLawGroup) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp CoreUseLawGroup := ⟨__kayo_cmp_CoreUseLawGroup⟩
instance : BEq CoreUseLawGroup := ⟨fun x y => __kayo_cmp_CoreUseLawGroup x y == .eq⟩
instance : KayoKeyOrd CoreUseLawGroup := ⟨fun x y => __kayo_cmp_CoreUseLawGroup x y == .lt⟩
def __kayo_cmp_CoreProgramV2 (x y : CoreProgramV2) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (KayoCmp.kCmp a7 b7) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp CoreProgramV2 := ⟨__kayo_cmp_CoreProgramV2⟩
instance : BEq CoreProgramV2 := ⟨fun x y => __kayo_cmp_CoreProgramV2 x y == .eq⟩
instance : KayoKeyOrd CoreProgramV2 := ⟨fun x y => __kayo_cmp_CoreProgramV2 x y == .lt⟩
def __kayo_cmp_CoreStep (x y : CoreStep) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp CoreStep := ⟨__kayo_cmp_CoreStep⟩
instance : BEq CoreStep := ⟨fun x y => __kayo_cmp_CoreStep x y == .eq⟩
instance : KayoKeyOrd CoreStep := ⟨fun x y => __kayo_cmp_CoreStep x y == .lt⟩

end KayoSpec.IrSpec
