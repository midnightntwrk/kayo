module
public import Spec.Types

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace KayoSpec
inductive CoreTy where
  | Atom : String → CoreTy
  | App : String → (List CoreTy) → CoreTy
mutual
def __kayo_canon_CoreTy (x : CoreTy) : String :=
  match x with
  | .Atom a0 => "ctor(CoreTy::Atom(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .App a0 a1 => "ctor(CoreTy::App(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_CoreTy_nested0 a1) ++ "])" )] ++ "))"
termination_by structural x
def __kayo_canon_CoreTy_nested0 (x : (List CoreTy)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_CoreTy a) :: __kayo_canon_CoreTy_nested0 xs
termination_by structural x
end
instance : KayoCanon CoreTy := ⟨__kayo_canon_CoreTy⟩
instance : Repr CoreTy where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_CoreTy (x y : CoreTy) : Bool :=
  match x, y with
  | .Atom a0, .Atom b0 => (a0 == b0)
  | .App a0 a1, .App b0 b1 => (a0 == b0) && (__kayo_eq_CoreTy_nested0 a1 b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_CoreTy_nested0 (x y : (List CoreTy)) : Bool :=
  match x, y with
  | [], [] => true
  | a :: xs, b :: ys => (__kayo_eq_CoreTy a b) && __kayo_eq_CoreTy_nested0 xs ys
  | _, _ => false
termination_by structural x
end
instance : BEq CoreTy := ⟨__kayo_eq_CoreTy⟩
def __kayo_tag_CoreTy : CoreTy → Nat
  | .Atom _ => 0
  | .App _ _ => 1
mutual
def __kayo_lt_CoreTy (x y : CoreTy) : Bool :=
  match x, y with
  | .Atom a0, .Atom b0 => (KayoKeyOrd.kLt a0 b0)
  | .App a0 a1, .App b0 b1 => (if (a0 == b0) then (__kayo_lt_CoreTy_nested0 a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_CoreTy x' < __kayo_tag_CoreTy y'
termination_by structural x
def __kayo_lt_CoreTy_nested0 (x y : (List CoreTy)) : Bool :=
  match x, y with
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => if a == b then __kayo_lt_CoreTy_nested0 xs ys else (__kayo_lt_CoreTy a b)
termination_by structural x
end
instance : KayoKeyOrd CoreTy := ⟨__kayo_lt_CoreTy⟩
inductive BuiltinOp where
  | MapEmpty : BuiltinOp
  | MapInsert : BuiltinOp
  | MapGet : BuiltinOp
  | MapGetOr : BuiltinOp
  | MapContains : BuiltinOp
  | MapRemove : BuiltinOp
  | MapEntries : BuiltinOp
  | SetEmpty : BuiltinOp
  | SetInsert : BuiltinOp
  | SetContains : BuiltinOp
  | ListLen : BuiltinOp
  | ListPush : BuiltinOp
  | ListGet : BuiltinOp
  | ListGetOr : BuiltinOp
  | ListSet : BuiltinOp
  | ListTake : BuiltinOp
  | ListDrop : BuiltinOp
  | ListReverse : BuiltinOp
  | ListConcat : BuiltinOp
  | StrLen : BuiltinOp
  | StrConcat : BuiltinOp
  | StrStartsWith : BuiltinOp
  | StrEndsWith : BuiltinOp
  | StrStripPrefix : BuiltinOp
  | StrStripSuffix : BuiltinOp
  | StrSlice : BuiltinOp
  | StrByteAt : BuiltinOp
  | StrUnescapeLit : BuiltinOp
  | BytesEmpty : BuiltinOp
  | BytesFromU8 : BuiltinOp
  | BytesFromList : BuiltinOp
  | BytesZeros : BuiltinOp
  | BytesLen : BuiltinOp
  | BytesGet : BuiltinOp
  | BytesGetOr : BuiltinOp
  | BytesSlice : BuiltinOp
  | BytesConcat : BuiltinOp
  | BytesToU256Be : BuiltinOp
  | BytesFromU256Be : BuiltinOp
  | U256ToHex : BuiltinOp
  | U256FromHex : BuiltinOp
  | IntWrappingAdd : String → BuiltinOp
  | IntWrappingSub : String → BuiltinOp
  | IntWrappingMul : String → BuiltinOp
  | IntCheckedAdd : String → BuiltinOp
  | IntCheckedSub : String → BuiltinOp
  | IntCheckedMul : String → BuiltinOp
  | IntCheckedDiv : String → BuiltinOp
  | IntCheckedRem : String → BuiltinOp
  | IntTruncDiv : String → BuiltinOp
  | IntTruncRem : String → BuiltinOp
  | IntSaturatingAdd : String → BuiltinOp
  | IntSaturatingSub : String → BuiltinOp
  | IntSaturatingMul : String → BuiltinOp
  | IntToStr : String → BuiltinOp
  | IntCast : String → String → BuiltinOp
  | FloatFromBits : String → BuiltinOp
  | FloatToBits : String → BuiltinOp
  | FloatIsNaN : String → BuiltinOp
  | FloatIsInfinite : String → BuiltinOp
  | FloatNeg : String → BuiltinOp
  | FloatAbs : String → BuiltinOp
  | FloatAdd : String → BuiltinOp
  | FloatSub : String → BuiltinOp
  | FloatMul : String → BuiltinOp
  | FloatDiv : String → BuiltinOp
  | FloatRem : String → BuiltinOp
  | FloatSqrt : String → BuiltinOp
  | FloatIeeeEq : String → BuiltinOp
  | FloatIeeeLt : String → BuiltinOp
  | FloatIeeeLe : String → BuiltinOp
  | FloatIeeeGt : String → BuiltinOp
  | FloatIeeeGe : String → BuiltinOp
  | FloatCast : String → String → BuiltinOp
def __kayo_canon_BuiltinOp (x : BuiltinOp) : String :=
  match x with
  | .MapEmpty => "ctor(BuiltinOp::MapEmpty" ++ String.intercalate ", " [] ++ ")"
  | .MapInsert => "ctor(BuiltinOp::MapInsert" ++ String.intercalate ", " [] ++ ")"
  | .MapGet => "ctor(BuiltinOp::MapGet" ++ String.intercalate ", " [] ++ ")"
  | .MapGetOr => "ctor(BuiltinOp::MapGetOr" ++ String.intercalate ", " [] ++ ")"
  | .MapContains => "ctor(BuiltinOp::MapContains" ++ String.intercalate ", " [] ++ ")"
  | .MapRemove => "ctor(BuiltinOp::MapRemove" ++ String.intercalate ", " [] ++ ")"
  | .MapEntries => "ctor(BuiltinOp::MapEntries" ++ String.intercalate ", " [] ++ ")"
  | .SetEmpty => "ctor(BuiltinOp::SetEmpty" ++ String.intercalate ", " [] ++ ")"
  | .SetInsert => "ctor(BuiltinOp::SetInsert" ++ String.intercalate ", " [] ++ ")"
  | .SetContains => "ctor(BuiltinOp::SetContains" ++ String.intercalate ", " [] ++ ")"
  | .ListLen => "ctor(BuiltinOp::ListLen" ++ String.intercalate ", " [] ++ ")"
  | .ListPush => "ctor(BuiltinOp::ListPush" ++ String.intercalate ", " [] ++ ")"
  | .ListGet => "ctor(BuiltinOp::ListGet" ++ String.intercalate ", " [] ++ ")"
  | .ListGetOr => "ctor(BuiltinOp::ListGetOr" ++ String.intercalate ", " [] ++ ")"
  | .ListSet => "ctor(BuiltinOp::ListSet" ++ String.intercalate ", " [] ++ ")"
  | .ListTake => "ctor(BuiltinOp::ListTake" ++ String.intercalate ", " [] ++ ")"
  | .ListDrop => "ctor(BuiltinOp::ListDrop" ++ String.intercalate ", " [] ++ ")"
  | .ListReverse => "ctor(BuiltinOp::ListReverse" ++ String.intercalate ", " [] ++ ")"
  | .ListConcat => "ctor(BuiltinOp::ListConcat" ++ String.intercalate ", " [] ++ ")"
  | .StrLen => "ctor(BuiltinOp::StrLen" ++ String.intercalate ", " [] ++ ")"
  | .StrConcat => "ctor(BuiltinOp::StrConcat" ++ String.intercalate ", " [] ++ ")"
  | .StrStartsWith => "ctor(BuiltinOp::StrStartsWith" ++ String.intercalate ", " [] ++ ")"
  | .StrEndsWith => "ctor(BuiltinOp::StrEndsWith" ++ String.intercalate ", " [] ++ ")"
  | .StrStripPrefix => "ctor(BuiltinOp::StrStripPrefix" ++ String.intercalate ", " [] ++ ")"
  | .StrStripSuffix => "ctor(BuiltinOp::StrStripSuffix" ++ String.intercalate ", " [] ++ ")"
  | .StrSlice => "ctor(BuiltinOp::StrSlice" ++ String.intercalate ", " [] ++ ")"
  | .StrByteAt => "ctor(BuiltinOp::StrByteAt" ++ String.intercalate ", " [] ++ ")"
  | .StrUnescapeLit => "ctor(BuiltinOp::StrUnescapeLit" ++ String.intercalate ", " [] ++ ")"
  | .BytesEmpty => "ctor(BuiltinOp::BytesEmpty" ++ String.intercalate ", " [] ++ ")"
  | .BytesFromU8 => "ctor(BuiltinOp::BytesFromU8" ++ String.intercalate ", " [] ++ ")"
  | .BytesFromList => "ctor(BuiltinOp::BytesFromList" ++ String.intercalate ", " [] ++ ")"
  | .BytesZeros => "ctor(BuiltinOp::BytesZeros" ++ String.intercalate ", " [] ++ ")"
  | .BytesLen => "ctor(BuiltinOp::BytesLen" ++ String.intercalate ", " [] ++ ")"
  | .BytesGet => "ctor(BuiltinOp::BytesGet" ++ String.intercalate ", " [] ++ ")"
  | .BytesGetOr => "ctor(BuiltinOp::BytesGetOr" ++ String.intercalate ", " [] ++ ")"
  | .BytesSlice => "ctor(BuiltinOp::BytesSlice" ++ String.intercalate ", " [] ++ ")"
  | .BytesConcat => "ctor(BuiltinOp::BytesConcat" ++ String.intercalate ", " [] ++ ")"
  | .BytesToU256Be => "ctor(BuiltinOp::BytesToU256Be" ++ String.intercalate ", " [] ++ ")"
  | .BytesFromU256Be => "ctor(BuiltinOp::BytesFromU256Be" ++ String.intercalate ", " [] ++ ")"
  | .U256ToHex => "ctor(BuiltinOp::U256ToHex" ++ String.intercalate ", " [] ++ ")"
  | .U256FromHex => "ctor(BuiltinOp::U256FromHex" ++ String.intercalate ", " [] ++ ")"
  | .IntWrappingAdd a0 => "ctor(BuiltinOp::IntWrappingAdd(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntWrappingSub a0 => "ctor(BuiltinOp::IntWrappingSub(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntWrappingMul a0 => "ctor(BuiltinOp::IntWrappingMul(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntCheckedAdd a0 => "ctor(BuiltinOp::IntCheckedAdd(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntCheckedSub a0 => "ctor(BuiltinOp::IntCheckedSub(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntCheckedMul a0 => "ctor(BuiltinOp::IntCheckedMul(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntCheckedDiv a0 => "ctor(BuiltinOp::IntCheckedDiv(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntCheckedRem a0 => "ctor(BuiltinOp::IntCheckedRem(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntTruncDiv a0 => "ctor(BuiltinOp::IntTruncDiv(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntTruncRem a0 => "ctor(BuiltinOp::IntTruncRem(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntSaturatingAdd a0 => "ctor(BuiltinOp::IntSaturatingAdd(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntSaturatingSub a0 => "ctor(BuiltinOp::IntSaturatingSub(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntSaturatingMul a0 => "ctor(BuiltinOp::IntSaturatingMul(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntToStr a0 => "ctor(BuiltinOp::IntToStr(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntCast a0 a1 => "ctor(BuiltinOp::IntCast(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .FloatFromBits a0 => "ctor(BuiltinOp::FloatFromBits(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatToBits a0 => "ctor(BuiltinOp::FloatToBits(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatIsNaN a0 => "ctor(BuiltinOp::FloatIsNaN(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatIsInfinite a0 => "ctor(BuiltinOp::FloatIsInfinite(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatNeg a0 => "ctor(BuiltinOp::FloatNeg(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatAbs a0 => "ctor(BuiltinOp::FloatAbs(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatAdd a0 => "ctor(BuiltinOp::FloatAdd(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatSub a0 => "ctor(BuiltinOp::FloatSub(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatMul a0 => "ctor(BuiltinOp::FloatMul(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatDiv a0 => "ctor(BuiltinOp::FloatDiv(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatRem a0 => "ctor(BuiltinOp::FloatRem(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatSqrt a0 => "ctor(BuiltinOp::FloatSqrt(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatIeeeEq a0 => "ctor(BuiltinOp::FloatIeeeEq(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatIeeeLt a0 => "ctor(BuiltinOp::FloatIeeeLt(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatIeeeLe a0 => "ctor(BuiltinOp::FloatIeeeLe(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatIeeeGt a0 => "ctor(BuiltinOp::FloatIeeeGt(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatIeeeGe a0 => "ctor(BuiltinOp::FloatIeeeGe(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatCast a0 a1 => "ctor(BuiltinOp::FloatCast(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon BuiltinOp := ⟨__kayo_canon_BuiltinOp⟩
instance : Repr BuiltinOp where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_BuiltinOp (x y : BuiltinOp) : Bool :=
  match x, y with
  | .MapEmpty, .MapEmpty => true
  | .MapInsert, .MapInsert => true
  | .MapGet, .MapGet => true
  | .MapGetOr, .MapGetOr => true
  | .MapContains, .MapContains => true
  | .MapRemove, .MapRemove => true
  | .MapEntries, .MapEntries => true
  | .SetEmpty, .SetEmpty => true
  | .SetInsert, .SetInsert => true
  | .SetContains, .SetContains => true
  | .ListLen, .ListLen => true
  | .ListPush, .ListPush => true
  | .ListGet, .ListGet => true
  | .ListGetOr, .ListGetOr => true
  | .ListSet, .ListSet => true
  | .ListTake, .ListTake => true
  | .ListDrop, .ListDrop => true
  | .ListReverse, .ListReverse => true
  | .ListConcat, .ListConcat => true
  | .StrLen, .StrLen => true
  | .StrConcat, .StrConcat => true
  | .StrStartsWith, .StrStartsWith => true
  | .StrEndsWith, .StrEndsWith => true
  | .StrStripPrefix, .StrStripPrefix => true
  | .StrStripSuffix, .StrStripSuffix => true
  | .StrSlice, .StrSlice => true
  | .StrByteAt, .StrByteAt => true
  | .StrUnescapeLit, .StrUnescapeLit => true
  | .BytesEmpty, .BytesEmpty => true
  | .BytesFromU8, .BytesFromU8 => true
  | .BytesFromList, .BytesFromList => true
  | .BytesZeros, .BytesZeros => true
  | .BytesLen, .BytesLen => true
  | .BytesGet, .BytesGet => true
  | .BytesGetOr, .BytesGetOr => true
  | .BytesSlice, .BytesSlice => true
  | .BytesConcat, .BytesConcat => true
  | .BytesToU256Be, .BytesToU256Be => true
  | .BytesFromU256Be, .BytesFromU256Be => true
  | .U256ToHex, .U256ToHex => true
  | .U256FromHex, .U256FromHex => true
  | .IntWrappingAdd a0, .IntWrappingAdd b0 => (a0 == b0)
  | .IntWrappingSub a0, .IntWrappingSub b0 => (a0 == b0)
  | .IntWrappingMul a0, .IntWrappingMul b0 => (a0 == b0)
  | .IntCheckedAdd a0, .IntCheckedAdd b0 => (a0 == b0)
  | .IntCheckedSub a0, .IntCheckedSub b0 => (a0 == b0)
  | .IntCheckedMul a0, .IntCheckedMul b0 => (a0 == b0)
  | .IntCheckedDiv a0, .IntCheckedDiv b0 => (a0 == b0)
  | .IntCheckedRem a0, .IntCheckedRem b0 => (a0 == b0)
  | .IntTruncDiv a0, .IntTruncDiv b0 => (a0 == b0)
  | .IntTruncRem a0, .IntTruncRem b0 => (a0 == b0)
  | .IntSaturatingAdd a0, .IntSaturatingAdd b0 => (a0 == b0)
  | .IntSaturatingSub a0, .IntSaturatingSub b0 => (a0 == b0)
  | .IntSaturatingMul a0, .IntSaturatingMul b0 => (a0 == b0)
  | .IntToStr a0, .IntToStr b0 => (a0 == b0)
  | .IntCast a0 a1, .IntCast b0 b1 => (a0 == b0) && (a1 == b1)
  | .FloatFromBits a0, .FloatFromBits b0 => (a0 == b0)
  | .FloatToBits a0, .FloatToBits b0 => (a0 == b0)
  | .FloatIsNaN a0, .FloatIsNaN b0 => (a0 == b0)
  | .FloatIsInfinite a0, .FloatIsInfinite b0 => (a0 == b0)
  | .FloatNeg a0, .FloatNeg b0 => (a0 == b0)
  | .FloatAbs a0, .FloatAbs b0 => (a0 == b0)
  | .FloatAdd a0, .FloatAdd b0 => (a0 == b0)
  | .FloatSub a0, .FloatSub b0 => (a0 == b0)
  | .FloatMul a0, .FloatMul b0 => (a0 == b0)
  | .FloatDiv a0, .FloatDiv b0 => (a0 == b0)
  | .FloatRem a0, .FloatRem b0 => (a0 == b0)
  | .FloatSqrt a0, .FloatSqrt b0 => (a0 == b0)
  | .FloatIeeeEq a0, .FloatIeeeEq b0 => (a0 == b0)
  | .FloatIeeeLt a0, .FloatIeeeLt b0 => (a0 == b0)
  | .FloatIeeeLe a0, .FloatIeeeLe b0 => (a0 == b0)
  | .FloatIeeeGt a0, .FloatIeeeGt b0 => (a0 == b0)
  | .FloatIeeeGe a0, .FloatIeeeGe b0 => (a0 == b0)
  | .FloatCast a0 a1, .FloatCast b0 b1 => (a0 == b0) && (a1 == b1)
  | _, _ => false
instance : BEq BuiltinOp := ⟨__kayo_eq_BuiltinOp⟩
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
def __kayo_lt_BuiltinOp (x y : BuiltinOp) : Bool :=
  match x, y with
  | .MapEmpty, .MapEmpty => false
  | .MapInsert, .MapInsert => false
  | .MapGet, .MapGet => false
  | .MapGetOr, .MapGetOr => false
  | .MapContains, .MapContains => false
  | .MapRemove, .MapRemove => false
  | .MapEntries, .MapEntries => false
  | .SetEmpty, .SetEmpty => false
  | .SetInsert, .SetInsert => false
  | .SetContains, .SetContains => false
  | .ListLen, .ListLen => false
  | .ListPush, .ListPush => false
  | .ListGet, .ListGet => false
  | .ListGetOr, .ListGetOr => false
  | .ListSet, .ListSet => false
  | .ListTake, .ListTake => false
  | .ListDrop, .ListDrop => false
  | .ListReverse, .ListReverse => false
  | .ListConcat, .ListConcat => false
  | .StrLen, .StrLen => false
  | .StrConcat, .StrConcat => false
  | .StrStartsWith, .StrStartsWith => false
  | .StrEndsWith, .StrEndsWith => false
  | .StrStripPrefix, .StrStripPrefix => false
  | .StrStripSuffix, .StrStripSuffix => false
  | .StrSlice, .StrSlice => false
  | .StrByteAt, .StrByteAt => false
  | .StrUnescapeLit, .StrUnescapeLit => false
  | .BytesEmpty, .BytesEmpty => false
  | .BytesFromU8, .BytesFromU8 => false
  | .BytesFromList, .BytesFromList => false
  | .BytesZeros, .BytesZeros => false
  | .BytesLen, .BytesLen => false
  | .BytesGet, .BytesGet => false
  | .BytesGetOr, .BytesGetOr => false
  | .BytesSlice, .BytesSlice => false
  | .BytesConcat, .BytesConcat => false
  | .BytesToU256Be, .BytesToU256Be => false
  | .BytesFromU256Be, .BytesFromU256Be => false
  | .U256ToHex, .U256ToHex => false
  | .U256FromHex, .U256FromHex => false
  | .IntWrappingAdd a0, .IntWrappingAdd b0 => (KayoKeyOrd.kLt a0 b0)
  | .IntWrappingSub a0, .IntWrappingSub b0 => (KayoKeyOrd.kLt a0 b0)
  | .IntWrappingMul a0, .IntWrappingMul b0 => (KayoKeyOrd.kLt a0 b0)
  | .IntCheckedAdd a0, .IntCheckedAdd b0 => (KayoKeyOrd.kLt a0 b0)
  | .IntCheckedSub a0, .IntCheckedSub b0 => (KayoKeyOrd.kLt a0 b0)
  | .IntCheckedMul a0, .IntCheckedMul b0 => (KayoKeyOrd.kLt a0 b0)
  | .IntCheckedDiv a0, .IntCheckedDiv b0 => (KayoKeyOrd.kLt a0 b0)
  | .IntCheckedRem a0, .IntCheckedRem b0 => (KayoKeyOrd.kLt a0 b0)
  | .IntTruncDiv a0, .IntTruncDiv b0 => (KayoKeyOrd.kLt a0 b0)
  | .IntTruncRem a0, .IntTruncRem b0 => (KayoKeyOrd.kLt a0 b0)
  | .IntSaturatingAdd a0, .IntSaturatingAdd b0 => (KayoKeyOrd.kLt a0 b0)
  | .IntSaturatingSub a0, .IntSaturatingSub b0 => (KayoKeyOrd.kLt a0 b0)
  | .IntSaturatingMul a0, .IntSaturatingMul b0 => (KayoKeyOrd.kLt a0 b0)
  | .IntToStr a0, .IntToStr b0 => (KayoKeyOrd.kLt a0 b0)
  | .IntCast a0 a1, .IntCast b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .FloatFromBits a0, .FloatFromBits b0 => (KayoKeyOrd.kLt a0 b0)
  | .FloatToBits a0, .FloatToBits b0 => (KayoKeyOrd.kLt a0 b0)
  | .FloatIsNaN a0, .FloatIsNaN b0 => (KayoKeyOrd.kLt a0 b0)
  | .FloatIsInfinite a0, .FloatIsInfinite b0 => (KayoKeyOrd.kLt a0 b0)
  | .FloatNeg a0, .FloatNeg b0 => (KayoKeyOrd.kLt a0 b0)
  | .FloatAbs a0, .FloatAbs b0 => (KayoKeyOrd.kLt a0 b0)
  | .FloatAdd a0, .FloatAdd b0 => (KayoKeyOrd.kLt a0 b0)
  | .FloatSub a0, .FloatSub b0 => (KayoKeyOrd.kLt a0 b0)
  | .FloatMul a0, .FloatMul b0 => (KayoKeyOrd.kLt a0 b0)
  | .FloatDiv a0, .FloatDiv b0 => (KayoKeyOrd.kLt a0 b0)
  | .FloatRem a0, .FloatRem b0 => (KayoKeyOrd.kLt a0 b0)
  | .FloatSqrt a0, .FloatSqrt b0 => (KayoKeyOrd.kLt a0 b0)
  | .FloatIeeeEq a0, .FloatIeeeEq b0 => (KayoKeyOrd.kLt a0 b0)
  | .FloatIeeeLt a0, .FloatIeeeLt b0 => (KayoKeyOrd.kLt a0 b0)
  | .FloatIeeeLe a0, .FloatIeeeLe b0 => (KayoKeyOrd.kLt a0 b0)
  | .FloatIeeeGt a0, .FloatIeeeGt b0 => (KayoKeyOrd.kLt a0 b0)
  | .FloatIeeeGe a0, .FloatIeeeGe b0 => (KayoKeyOrd.kLt a0 b0)
  | .FloatCast a0 a1, .FloatCast b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_BuiltinOp x' < __kayo_tag_BuiltinOp y'
instance : KayoKeyOrd BuiltinOp := ⟨__kayo_lt_BuiltinOp⟩
inductive VarId where
  | Id : Int → VarId
def __kayo_canon_VarId (x : VarId) : String :=
  match x with
  | .Id a0 => "ctor(VarId::Id(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon VarId := ⟨__kayo_canon_VarId⟩
instance : Repr VarId where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_VarId (x y : VarId) : Bool :=
  match x, y with
  | .Id a0, .Id b0 => (a0 == b0)
instance : BEq VarId := ⟨__kayo_eq_VarId⟩
def __kayo_lt_VarId (x y : VarId) : Bool :=
  match x, y with
  | .Id a0, .Id b0 => (KayoKeyOrd.kLt a0 b0)
instance : KayoKeyOrd VarId := ⟨__kayo_lt_VarId⟩
inductive BitPart where
  | Lit : Int → Int → BitPart
  | Take : VarId → Int → BitPart
def __kayo_canon_BitPart (x : BitPart) : String :=
  match x with
  | .Lit a0 a1 => "ctor(BitPart::Lit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Take a0 a1 => "ctor(BitPart::Take(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon BitPart := ⟨__kayo_canon_BitPart⟩
instance : Repr BitPart where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_BitPart (x y : BitPart) : Bool :=
  match x, y with
  | .Lit a0 a1, .Lit b0 b1 => (a0 == b0) && (a1 == b1)
  | .Take a0 a1, .Take b0 b1 => (a0 == b0) && (a1 == b1)
  | _, _ => false
instance : BEq BitPart := ⟨__kayo_eq_BitPart⟩
def __kayo_tag_BitPart : BitPart → Nat
  | .Lit _ _ => 0
  | .Take _ _ => 1
def __kayo_lt_BitPart (x y : BitPart) : Bool :=
  match x, y with
  | .Lit a0 a1, .Lit b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Take a0 a1, .Take b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_BitPart x' < __kayo_tag_BitPart y'
instance : KayoKeyOrd BitPart := ⟨__kayo_lt_BitPart⟩
inductive Signed where
  | Positive : Int → Signed
  | Negative : Int → Signed
def __kayo_canon_Signed (x : Signed) : String :=
  match x with
  | .Positive a0 => "ctor(Signed::Positive(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Negative a0 => "ctor(Signed::Negative(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon Signed := ⟨__kayo_canon_Signed⟩
instance : Repr Signed where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_Signed (x y : Signed) : Bool :=
  match x, y with
  | .Positive a0, .Positive b0 => (a0 == b0)
  | .Negative a0, .Negative b0 => (a0 == b0)
  | _, _ => false
instance : BEq Signed := ⟨__kayo_eq_Signed⟩
def __kayo_tag_Signed : Signed → Nat
  | .Positive _ => 0
  | .Negative _ => 1
def __kayo_lt_Signed (x y : Signed) : Bool :=
  match x, y with
  | .Positive a0, .Positive b0 => (KayoKeyOrd.kLt a0 b0)
  | .Negative a0, .Negative b0 => (KayoKeyOrd.kLt a0 b0)
  | x', y' => __kayo_tag_Signed x' < __kayo_tag_Signed y'
instance : KayoKeyOrd Signed := ⟨__kayo_lt_Signed⟩
mutual
inductive CorePat where
  | Wild : CorePat
  | Num : Signed → CorePat
  | Float : String → Int → CorePat
  | True : CorePat
  | False : CorePat
  | Text : String → CorePat
  | Bind : VarId → CorePat
  | EqVar : VarId → CorePat
  | At : VarId → CorePat → CorePat
  | Or : CorePat → CorePat → CorePat
  | Pair : CorePat → CorePat → CorePat
  | Some : CorePat → CorePat
  | None : CorePat
  | Ok : CorePat → CorePat
  | Err : CorePat → CorePat
  | Ctor : String → String → (List CorePat) → CorePat
  | Variant : String → String → (List FieldPat) → CorePat
  | Record : String → (List FieldPat) → CorePat
  | Bits : (List BitPart) → CorePat
  | Nil : CorePat
  | Single : CorePat → CorePat
  | Cons : CorePat → CorePat → CorePat
inductive FieldPat where
  | Field : String → CorePat → FieldPat
  | Rest : FieldPat
end
mutual
def __kayo_canon_CorePat (x : CorePat) : String :=
  match x with
  | .Wild => "ctor(CorePat::Wild" ++ String.intercalate ", " [] ++ ")"
  | .Num a0 => "ctor(CorePat::Num(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Float a0 a1 => "ctor(CorePat::Float(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .True => "ctor(CorePat::True" ++ String.intercalate ", " [] ++ ")"
  | .False => "ctor(CorePat::False" ++ String.intercalate ", " [] ++ ")"
  | .Text a0 => "ctor(CorePat::Text(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Bind a0 => "ctor(CorePat::Bind(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .EqVar a0 => "ctor(CorePat::EqVar(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .At a0 a1 => "ctor(CorePat::At(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_CorePat a1)] ++ "))"
  | .Or a0 a1 => "ctor(CorePat::Or(" ++ String.intercalate ", " [(__kayo_canon_CorePat a0), (__kayo_canon_CorePat a1)] ++ "))"
  | .Pair a0 a1 => "ctor(CorePat::Pair(" ++ String.intercalate ", " [(__kayo_canon_CorePat a0), (__kayo_canon_CorePat a1)] ++ "))"
  | .Some a0 => "ctor(CorePat::Some(" ++ String.intercalate ", " [(__kayo_canon_CorePat a0)] ++ "))"
  | .None => "ctor(CorePat::None" ++ String.intercalate ", " [] ++ ")"
  | .Ok a0 => "ctor(CorePat::Ok(" ++ String.intercalate ", " [(__kayo_canon_CorePat a0)] ++ "))"
  | .Err a0 => "ctor(CorePat::Err(" ++ String.intercalate ", " [(__kayo_canon_CorePat a0)] ++ "))"
  | .Ctor a0 a1 a2 => "ctor(CorePat::Ctor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), ("list([" ++ String.intercalate ", " (__kayo_canon_CorePat_nested0 a2) ++ "])" )] ++ "))"
  | .Variant a0 a1 a2 => "ctor(CorePat::Variant(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), ("list([" ++ String.intercalate ", " (__kayo_canon_CorePat_nested1 a2) ++ "])" )] ++ "))"
  | .Record a0 a1 => "ctor(CorePat::Record(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_CorePat_nested1 a1) ++ "])" )] ++ "))"
  | .Bits a0 => "ctor(CorePat::Bits(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Nil => "ctor(CorePat::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(CorePat::Single(" ++ String.intercalate ", " [(__kayo_canon_CorePat a0)] ++ "))"
  | .Cons a0 a1 => "ctor(CorePat::Cons(" ++ String.intercalate ", " [(__kayo_canon_CorePat a0), (__kayo_canon_CorePat a1)] ++ "))"
termination_by structural x
def __kayo_canon_FieldPat (x : FieldPat) : String :=
  match x with
  | .Field a0 a1 => "ctor(FieldPat::Field(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_CorePat a1)] ++ "))"
  | .Rest => "ctor(FieldPat::Rest" ++ String.intercalate ", " [] ++ ")"
termination_by structural x
def __kayo_canon_CorePat_nested0 (x : (List CorePat)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_CorePat a) :: __kayo_canon_CorePat_nested0 xs
termination_by structural x
def __kayo_canon_CorePat_nested1 (x : (List FieldPat)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_FieldPat a) :: __kayo_canon_CorePat_nested1 xs
termination_by structural x
end
instance : KayoCanon CorePat := ⟨__kayo_canon_CorePat⟩
instance : Repr CorePat where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon FieldPat := ⟨__kayo_canon_FieldPat⟩
instance : Repr FieldPat where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_CorePat (x y : CorePat) : Bool :=
  match x, y with
  | .Wild, .Wild => true
  | .Num a0, .Num b0 => (a0 == b0)
  | .Float a0 a1, .Float b0 b1 => (a0 == b0) && (a1 == b1)
  | .True, .True => true
  | .False, .False => true
  | .Text a0, .Text b0 => (a0 == b0)
  | .Bind a0, .Bind b0 => (a0 == b0)
  | .EqVar a0, .EqVar b0 => (a0 == b0)
  | .At a0 a1, .At b0 b1 => (a0 == b0) && (__kayo_eq_CorePat a1 b1)
  | .Or a0 a1, .Or b0 b1 => (__kayo_eq_CorePat a0 b0) && (__kayo_eq_CorePat a1 b1)
  | .Pair a0 a1, .Pair b0 b1 => (__kayo_eq_CorePat a0 b0) && (__kayo_eq_CorePat a1 b1)
  | .Some a0, .Some b0 => (__kayo_eq_CorePat a0 b0)
  | .None, .None => true
  | .Ok a0, .Ok b0 => (__kayo_eq_CorePat a0 b0)
  | .Err a0, .Err b0 => (__kayo_eq_CorePat a0 b0)
  | .Ctor a0 a1 a2, .Ctor b0 b1 b2 => (a0 == b0) && (a1 == b1) && (__kayo_eq_CorePat_nested0 a2 b2)
  | .Variant a0 a1 a2, .Variant b0 b1 b2 => (a0 == b0) && (a1 == b1) && (__kayo_eq_CorePat_nested1 a2 b2)
  | .Record a0 a1, .Record b0 b1 => (a0 == b0) && (__kayo_eq_CorePat_nested1 a1 b1)
  | .Bits a0, .Bits b0 => (a0 == b0)
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (__kayo_eq_CorePat a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (__kayo_eq_CorePat a0 b0) && (__kayo_eq_CorePat a1 b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_FieldPat (x y : FieldPat) : Bool :=
  match x, y with
  | .Field a0 a1, .Field b0 b1 => (a0 == b0) && (__kayo_eq_CorePat a1 b1)
  | .Rest, .Rest => true
  | _, _ => false
termination_by structural x
def __kayo_eq_CorePat_nested0 (x y : (List CorePat)) : Bool :=
  match x, y with
  | [], [] => true
  | a :: xs, b :: ys => (__kayo_eq_CorePat a b) && __kayo_eq_CorePat_nested0 xs ys
  | _, _ => false
termination_by structural x
def __kayo_eq_CorePat_nested1 (x y : (List FieldPat)) : Bool :=
  match x, y with
  | [], [] => true
  | a :: xs, b :: ys => (__kayo_eq_FieldPat a b) && __kayo_eq_CorePat_nested1 xs ys
  | _, _ => false
termination_by structural x
end
instance : BEq CorePat := ⟨__kayo_eq_CorePat⟩
instance : BEq FieldPat := ⟨__kayo_eq_FieldPat⟩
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
def __kayo_lt_CorePat (x y : CorePat) : Bool :=
  match x, y with
  | .Wild, .Wild => false
  | .Num a0, .Num b0 => (KayoKeyOrd.kLt a0 b0)
  | .Float a0 a1, .Float b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .True, .True => false
  | .False, .False => false
  | .Text a0, .Text b0 => (KayoKeyOrd.kLt a0 b0)
  | .Bind a0, .Bind b0 => (KayoKeyOrd.kLt a0 b0)
  | .EqVar a0, .EqVar b0 => (KayoKeyOrd.kLt a0 b0)
  | .At a0 a1, .At b0 b1 => (if (a0 == b0) then (__kayo_lt_CorePat a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Or a0 a1, .Or b0 b1 => (if (a0 == b0) then (__kayo_lt_CorePat a1 b1) else (__kayo_lt_CorePat a0 b0))
  | .Pair a0 a1, .Pair b0 b1 => (if (a0 == b0) then (__kayo_lt_CorePat a1 b1) else (__kayo_lt_CorePat a0 b0))
  | .Some a0, .Some b0 => (__kayo_lt_CorePat a0 b0)
  | .None, .None => false
  | .Ok a0, .Ok b0 => (__kayo_lt_CorePat a0 b0)
  | .Err a0, .Err b0 => (__kayo_lt_CorePat a0 b0)
  | .Ctor a0 a1 a2, .Ctor b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (__kayo_lt_CorePat_nested0 a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .Variant a0 a1 a2, .Variant b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (__kayo_lt_CorePat_nested1 a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .Record a0 a1, .Record b0 b1 => (if (a0 == b0) then (__kayo_lt_CorePat_nested1 a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Bits a0, .Bits b0 => (KayoKeyOrd.kLt a0 b0)
  | .Nil, .Nil => false
  | .Single a0, .Single b0 => (__kayo_lt_CorePat a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (if (a0 == b0) then (__kayo_lt_CorePat a1 b1) else (__kayo_lt_CorePat a0 b0))
  | x', y' => __kayo_tag_CorePat x' < __kayo_tag_CorePat y'
termination_by structural x
def __kayo_lt_FieldPat (x y : FieldPat) : Bool :=
  match x, y with
  | .Field a0 a1, .Field b0 b1 => (if (a0 == b0) then (__kayo_lt_CorePat a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Rest, .Rest => false
  | x', y' => __kayo_tag_FieldPat x' < __kayo_tag_FieldPat y'
termination_by structural x
def __kayo_lt_CorePat_nested0 (x y : (List CorePat)) : Bool :=
  match x, y with
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => if a == b then __kayo_lt_CorePat_nested0 xs ys else (__kayo_lt_CorePat a b)
termination_by structural x
def __kayo_lt_CorePat_nested1 (x y : (List FieldPat)) : Bool :=
  match x, y with
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => if a == b then __kayo_lt_CorePat_nested1 xs ys else (__kayo_lt_FieldPat a b)
termination_by structural x
end
instance : KayoKeyOrd CorePat := ⟨__kayo_lt_CorePat⟩
instance : KayoKeyOrd FieldPat := ⟨__kayo_lt_FieldPat⟩
mutual
inductive Arm where
  | Case : CorePat → CoreExpr → Arm
inductive CoreExpr where
  | Typed : CoreTy → Node → CoreExpr
inductive FieldExpr where
  | Field : String → CoreExpr → FieldExpr
inductive MaybeExpr where
  | Absent : MaybeExpr
  | Present : CoreExpr → MaybeExpr
inductive Node where
  | Unconstrained : Node
  | Unit : Node
  | Num : Signed → Node
  | Float : String → Int → Node
  | True : Node
  | False : Node
  | Text : String → Node
  | Var : VarId → Node
  | Const : String → Node
  | Coerce : String → CoreExpr → Node
  | Pair : CoreExpr → CoreExpr → Node
  | Some : CoreExpr → Node
  | None : Node
  | Ok : CoreExpr → Node
  | Err : CoreExpr → Node
  | List : (List CoreExpr) → Node
  | Cons : CoreExpr → CoreExpr → Node
  | Fold : CoreExpr → CoreExpr → VarId → VarId → CoreExpr → Node
  | Quant : String → VarId → VarId → CoreExpr → Node
  | Builtin : BuiltinOp → (List CoreExpr) → Node
  | Call : String → (List CoreExpr) → Node
  | Ctor : String → String → (List CoreExpr) → Node
  | Variant : String → String → (List FieldExpr) → Node
  | Record : String → MaybeExpr → (List FieldExpr) → Node
  | Field : String → CoreExpr → Node
  | Try : String → CoreExpr → Node
  | Assert : CoreExpr → MaybeExpr → Node
  | Let : CorePat → CoreTy → CoreExpr → CoreExpr → Node
  | If : CoreExpr → CoreExpr → CoreExpr → Node
  | Match : CoreExpr → (List Arm) → Node
  | Unary : String → CoreExpr → Node
  | Binary : String → String → CoreExpr → CoreExpr → Node
  | Is : CoreExpr → CorePat → Node
end
mutual
def __kayo_canon_Arm (x : Arm) : String :=
  match x with
  | .Case a0 a1 => "ctor(Arm::Case(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_CoreExpr a1)] ++ "))"
termination_by structural x
def __kayo_canon_CoreExpr (x : CoreExpr) : String :=
  match x with
  | .Typed a0 a1 => "ctor(CoreExpr::Typed(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_Node a1)] ++ "))"
termination_by structural x
def __kayo_canon_FieldExpr (x : FieldExpr) : String :=
  match x with
  | .Field a0 a1 => "ctor(FieldExpr::Field(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_CoreExpr a1)] ++ "))"
termination_by structural x
def __kayo_canon_MaybeExpr (x : MaybeExpr) : String :=
  match x with
  | .Absent => "ctor(MaybeExpr::Absent" ++ String.intercalate ", " [] ++ ")"
  | .Present a0 => "ctor(MaybeExpr::Present(" ++ String.intercalate ", " [(__kayo_canon_CoreExpr a0)] ++ "))"
termination_by structural x
def __kayo_canon_Node (x : Node) : String :=
  match x with
  | .Unconstrained => "ctor(Node::Unconstrained" ++ String.intercalate ", " [] ++ ")"
  | .Unit => "ctor(Node::Unit" ++ String.intercalate ", " [] ++ ")"
  | .Num a0 => "ctor(Node::Num(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Float a0 a1 => "ctor(Node::Float(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .True => "ctor(Node::True" ++ String.intercalate ", " [] ++ ")"
  | .False => "ctor(Node::False" ++ String.intercalate ", " [] ++ ")"
  | .Text a0 => "ctor(Node::Text(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Var a0 => "ctor(Node::Var(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Const a0 => "ctor(Node::Const(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Coerce a0 a1 => "ctor(Node::Coerce(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_CoreExpr a1)] ++ "))"
  | .Pair a0 a1 => "ctor(Node::Pair(" ++ String.intercalate ", " [(__kayo_canon_CoreExpr a0), (__kayo_canon_CoreExpr a1)] ++ "))"
  | .Some a0 => "ctor(Node::Some(" ++ String.intercalate ", " [(__kayo_canon_CoreExpr a0)] ++ "))"
  | .None => "ctor(Node::None" ++ String.intercalate ", " [] ++ ")"
  | .Ok a0 => "ctor(Node::Ok(" ++ String.intercalate ", " [(__kayo_canon_CoreExpr a0)] ++ "))"
  | .Err a0 => "ctor(Node::Err(" ++ String.intercalate ", " [(__kayo_canon_CoreExpr a0)] ++ "))"
  | .List a0 => "ctor(Node::List(" ++ String.intercalate ", " [("list([" ++ String.intercalate ", " (__kayo_canon_Arm_nested0 a0) ++ "])" )] ++ "))"
  | .Cons a0 a1 => "ctor(Node::Cons(" ++ String.intercalate ", " [(__kayo_canon_CoreExpr a0), (__kayo_canon_CoreExpr a1)] ++ "))"
  | .Fold a0 a1 a2 a3 a4 => "ctor(Node::Fold(" ++ String.intercalate ", " [(__kayo_canon_CoreExpr a0), (__kayo_canon_CoreExpr a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (__kayo_canon_CoreExpr a4)] ++ "))"
  | .Quant a0 a1 a2 a3 => "ctor(Node::Quant(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (__kayo_canon_CoreExpr a3)] ++ "))"
  | .Builtin a0 a1 => "ctor(Node::Builtin(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_Arm_nested0 a1) ++ "])" )] ++ "))"
  | .Call a0 a1 => "ctor(Node::Call(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_Arm_nested0 a1) ++ "])" )] ++ "))"
  | .Ctor a0 a1 a2 => "ctor(Node::Ctor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), ("list([" ++ String.intercalate ", " (__kayo_canon_Arm_nested0 a2) ++ "])" )] ++ "))"
  | .Variant a0 a1 a2 => "ctor(Node::Variant(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), ("list([" ++ String.intercalate ", " (__kayo_canon_Arm_nested1 a2) ++ "])" )] ++ "))"
  | .Record a0 a1 a2 => "ctor(Node::Record(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_MaybeExpr a1), ("list([" ++ String.intercalate ", " (__kayo_canon_Arm_nested1 a2) ++ "])" )] ++ "))"
  | .Field a0 a1 => "ctor(Node::Field(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_CoreExpr a1)] ++ "))"
  | .Try a0 a1 => "ctor(Node::Try(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_CoreExpr a1)] ++ "))"
  | .Assert a0 a1 => "ctor(Node::Assert(" ++ String.intercalate ", " [(__kayo_canon_CoreExpr a0), (__kayo_canon_MaybeExpr a1)] ++ "))"
  | .Let a0 a1 a2 a3 => "ctor(Node::Let(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_CoreExpr a2), (__kayo_canon_CoreExpr a3)] ++ "))"
  | .If a0 a1 a2 => "ctor(Node::If(" ++ String.intercalate ", " [(__kayo_canon_CoreExpr a0), (__kayo_canon_CoreExpr a1), (__kayo_canon_CoreExpr a2)] ++ "))"
  | .Match a0 a1 => "ctor(Node::Match(" ++ String.intercalate ", " [(__kayo_canon_CoreExpr a0), ("list([" ++ String.intercalate ", " (__kayo_canon_Arm_nested2 a1) ++ "])" )] ++ "))"
  | .Unary a0 a1 => "ctor(Node::Unary(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_CoreExpr a1)] ++ "))"
  | .Binary a0 a1 a2 a3 => "ctor(Node::Binary(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_CoreExpr a2), (__kayo_canon_CoreExpr a3)] ++ "))"
  | .Is a0 a1 => "ctor(Node::Is(" ++ String.intercalate ", " [(__kayo_canon_CoreExpr a0), (KayoCanon.kCanon a1)] ++ "))"
termination_by structural x
def __kayo_canon_Arm_nested0 (x : (List CoreExpr)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_CoreExpr a) :: __kayo_canon_Arm_nested0 xs
termination_by structural x
def __kayo_canon_Arm_nested1 (x : (List FieldExpr)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_FieldExpr a) :: __kayo_canon_Arm_nested1 xs
termination_by structural x
def __kayo_canon_Arm_nested2 (x : (List Arm)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_Arm a) :: __kayo_canon_Arm_nested2 xs
termination_by structural x
end
instance : KayoCanon Arm := ⟨__kayo_canon_Arm⟩
instance : Repr Arm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon CoreExpr := ⟨__kayo_canon_CoreExpr⟩
instance : Repr CoreExpr where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon FieldExpr := ⟨__kayo_canon_FieldExpr⟩
instance : Repr FieldExpr where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon MaybeExpr := ⟨__kayo_canon_MaybeExpr⟩
instance : Repr MaybeExpr where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon Node := ⟨__kayo_canon_Node⟩
instance : Repr Node where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_Arm (x y : Arm) : Bool :=
  match x, y with
  | .Case a0 a1, .Case b0 b1 => (a0 == b0) && (__kayo_eq_CoreExpr a1 b1)
termination_by structural x
def __kayo_eq_CoreExpr (x y : CoreExpr) : Bool :=
  match x, y with
  | .Typed a0 a1, .Typed b0 b1 => (a0 == b0) && (__kayo_eq_Node a1 b1)
termination_by structural x
def __kayo_eq_FieldExpr (x y : FieldExpr) : Bool :=
  match x, y with
  | .Field a0 a1, .Field b0 b1 => (a0 == b0) && (__kayo_eq_CoreExpr a1 b1)
termination_by structural x
def __kayo_eq_MaybeExpr (x y : MaybeExpr) : Bool :=
  match x, y with
  | .Absent, .Absent => true
  | .Present a0, .Present b0 => (__kayo_eq_CoreExpr a0 b0)
  | _, _ => false
termination_by structural x
def __kayo_eq_Node (x y : Node) : Bool :=
  match x, y with
  | .Unconstrained, .Unconstrained => true
  | .Unit, .Unit => true
  | .Num a0, .Num b0 => (a0 == b0)
  | .Float a0 a1, .Float b0 b1 => (a0 == b0) && (a1 == b1)
  | .True, .True => true
  | .False, .False => true
  | .Text a0, .Text b0 => (a0 == b0)
  | .Var a0, .Var b0 => (a0 == b0)
  | .Const a0, .Const b0 => (a0 == b0)
  | .Coerce a0 a1, .Coerce b0 b1 => (a0 == b0) && (__kayo_eq_CoreExpr a1 b1)
  | .Pair a0 a1, .Pair b0 b1 => (__kayo_eq_CoreExpr a0 b0) && (__kayo_eq_CoreExpr a1 b1)
  | .Some a0, .Some b0 => (__kayo_eq_CoreExpr a0 b0)
  | .None, .None => true
  | .Ok a0, .Ok b0 => (__kayo_eq_CoreExpr a0 b0)
  | .Err a0, .Err b0 => (__kayo_eq_CoreExpr a0 b0)
  | .List a0, .List b0 => (__kayo_eq_Arm_nested0 a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (__kayo_eq_CoreExpr a0 b0) && (__kayo_eq_CoreExpr a1 b1)
  | .Fold a0 a1 a2 a3 a4, .Fold b0 b1 b2 b3 b4 => (__kayo_eq_CoreExpr a0 b0) && (__kayo_eq_CoreExpr a1 b1) && (a2 == b2) && (a3 == b3) && (__kayo_eq_CoreExpr a4 b4)
  | .Quant a0 a1 a2 a3, .Quant b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (__kayo_eq_CoreExpr a3 b3)
  | .Builtin a0 a1, .Builtin b0 b1 => (a0 == b0) && (__kayo_eq_Arm_nested0 a1 b1)
  | .Call a0 a1, .Call b0 b1 => (a0 == b0) && (__kayo_eq_Arm_nested0 a1 b1)
  | .Ctor a0 a1 a2, .Ctor b0 b1 b2 => (a0 == b0) && (a1 == b1) && (__kayo_eq_Arm_nested0 a2 b2)
  | .Variant a0 a1 a2, .Variant b0 b1 b2 => (a0 == b0) && (a1 == b1) && (__kayo_eq_Arm_nested1 a2 b2)
  | .Record a0 a1 a2, .Record b0 b1 b2 => (a0 == b0) && (__kayo_eq_MaybeExpr a1 b1) && (__kayo_eq_Arm_nested1 a2 b2)
  | .Field a0 a1, .Field b0 b1 => (a0 == b0) && (__kayo_eq_CoreExpr a1 b1)
  | .Try a0 a1, .Try b0 b1 => (a0 == b0) && (__kayo_eq_CoreExpr a1 b1)
  | .Assert a0 a1, .Assert b0 b1 => (__kayo_eq_CoreExpr a0 b0) && (__kayo_eq_MaybeExpr a1 b1)
  | .Let a0 a1 a2 a3, .Let b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (__kayo_eq_CoreExpr a2 b2) && (__kayo_eq_CoreExpr a3 b3)
  | .If a0 a1 a2, .If b0 b1 b2 => (__kayo_eq_CoreExpr a0 b0) && (__kayo_eq_CoreExpr a1 b1) && (__kayo_eq_CoreExpr a2 b2)
  | .Match a0 a1, .Match b0 b1 => (__kayo_eq_CoreExpr a0 b0) && (__kayo_eq_Arm_nested2 a1 b1)
  | .Unary a0 a1, .Unary b0 b1 => (a0 == b0) && (__kayo_eq_CoreExpr a1 b1)
  | .Binary a0 a1 a2 a3, .Binary b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (__kayo_eq_CoreExpr a2 b2) && (__kayo_eq_CoreExpr a3 b3)
  | .Is a0 a1, .Is b0 b1 => (__kayo_eq_CoreExpr a0 b0) && (a1 == b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_Arm_nested0 (x y : (List CoreExpr)) : Bool :=
  match x, y with
  | [], [] => true
  | a :: xs, b :: ys => (__kayo_eq_CoreExpr a b) && __kayo_eq_Arm_nested0 xs ys
  | _, _ => false
termination_by structural x
def __kayo_eq_Arm_nested1 (x y : (List FieldExpr)) : Bool :=
  match x, y with
  | [], [] => true
  | a :: xs, b :: ys => (__kayo_eq_FieldExpr a b) && __kayo_eq_Arm_nested1 xs ys
  | _, _ => false
termination_by structural x
def __kayo_eq_Arm_nested2 (x y : (List Arm)) : Bool :=
  match x, y with
  | [], [] => true
  | a :: xs, b :: ys => (__kayo_eq_Arm a b) && __kayo_eq_Arm_nested2 xs ys
  | _, _ => false
termination_by structural x
end
instance : BEq Arm := ⟨__kayo_eq_Arm⟩
instance : BEq CoreExpr := ⟨__kayo_eq_CoreExpr⟩
instance : BEq FieldExpr := ⟨__kayo_eq_FieldExpr⟩
instance : BEq MaybeExpr := ⟨__kayo_eq_MaybeExpr⟩
instance : BEq Node := ⟨__kayo_eq_Node⟩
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
  | .Coerce _ _ => 9
  | .Pair _ _ => 10
  | .Some _ => 11
  | .None => 12
  | .Ok _ => 13
  | .Err _ => 14
  | .List _ => 15
  | .Cons _ _ => 16
  | .Fold _ _ _ _ _ => 17
  | .Quant _ _ _ _ => 18
  | .Builtin _ _ => 19
  | .Call _ _ => 20
  | .Ctor _ _ _ => 21
  | .Variant _ _ _ => 22
  | .Record _ _ _ => 23
  | .Field _ _ => 24
  | .Try _ _ => 25
  | .Assert _ _ => 26
  | .Let _ _ _ _ => 27
  | .If _ _ _ => 28
  | .Match _ _ => 29
  | .Unary _ _ => 30
  | .Binary _ _ _ _ => 31
  | .Is _ _ => 32
mutual
def __kayo_lt_Arm (x y : Arm) : Bool :=
  match x, y with
  | .Case a0 a1, .Case b0 b1 => (if (a0 == b0) then (__kayo_lt_CoreExpr a1 b1) else (KayoKeyOrd.kLt a0 b0))
termination_by structural x
def __kayo_lt_CoreExpr (x y : CoreExpr) : Bool :=
  match x, y with
  | .Typed a0 a1, .Typed b0 b1 => (if (a0 == b0) then (__kayo_lt_Node a1 b1) else (KayoKeyOrd.kLt a0 b0))
termination_by structural x
def __kayo_lt_FieldExpr (x y : FieldExpr) : Bool :=
  match x, y with
  | .Field a0 a1, .Field b0 b1 => (if (a0 == b0) then (__kayo_lt_CoreExpr a1 b1) else (KayoKeyOrd.kLt a0 b0))
termination_by structural x
def __kayo_lt_MaybeExpr (x y : MaybeExpr) : Bool :=
  match x, y with
  | .Absent, .Absent => false
  | .Present a0, .Present b0 => (__kayo_lt_CoreExpr a0 b0)
  | x', y' => __kayo_tag_MaybeExpr x' < __kayo_tag_MaybeExpr y'
termination_by structural x
def __kayo_lt_Node (x y : Node) : Bool :=
  match x, y with
  | .Unconstrained, .Unconstrained => false
  | .Unit, .Unit => false
  | .Num a0, .Num b0 => (KayoKeyOrd.kLt a0 b0)
  | .Float a0 a1, .Float b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .True, .True => false
  | .False, .False => false
  | .Text a0, .Text b0 => (KayoKeyOrd.kLt a0 b0)
  | .Var a0, .Var b0 => (KayoKeyOrd.kLt a0 b0)
  | .Const a0, .Const b0 => (KayoKeyOrd.kLt a0 b0)
  | .Coerce a0 a1, .Coerce b0 b1 => (if (a0 == b0) then (__kayo_lt_CoreExpr a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Pair a0 a1, .Pair b0 b1 => (if (a0 == b0) then (__kayo_lt_CoreExpr a1 b1) else (__kayo_lt_CoreExpr a0 b0))
  | .Some a0, .Some b0 => (__kayo_lt_CoreExpr a0 b0)
  | .None, .None => false
  | .Ok a0, .Ok b0 => (__kayo_lt_CoreExpr a0 b0)
  | .Err a0, .Err b0 => (__kayo_lt_CoreExpr a0 b0)
  | .List a0, .List b0 => (__kayo_lt_Arm_nested0 a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (if (a0 == b0) then (__kayo_lt_CoreExpr a1 b1) else (__kayo_lt_CoreExpr a0 b0))
  | .Fold a0 a1 a2 a3 a4, .Fold b0 b1 b2 b3 b4 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (if (a3 == b3) then (__kayo_lt_CoreExpr a4 b4) else (KayoKeyOrd.kLt a3 b3)) else (KayoKeyOrd.kLt a2 b2)) else (__kayo_lt_CoreExpr a1 b1)) else (__kayo_lt_CoreExpr a0 b0))
  | .Quant a0 a1 a2 a3, .Quant b0 b1 b2 b3 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (__kayo_lt_CoreExpr a3 b3) else (KayoKeyOrd.kLt a2 b2)) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .Builtin a0 a1, .Builtin b0 b1 => (if (a0 == b0) then (__kayo_lt_Arm_nested0 a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Call a0 a1, .Call b0 b1 => (if (a0 == b0) then (__kayo_lt_Arm_nested0 a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Ctor a0 a1 a2, .Ctor b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (__kayo_lt_Arm_nested0 a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .Variant a0 a1 a2, .Variant b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (__kayo_lt_Arm_nested1 a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .Record a0 a1 a2, .Record b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (__kayo_lt_Arm_nested1 a2 b2) else (__kayo_lt_MaybeExpr a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .Field a0 a1, .Field b0 b1 => (if (a0 == b0) then (__kayo_lt_CoreExpr a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Try a0 a1, .Try b0 b1 => (if (a0 == b0) then (__kayo_lt_CoreExpr a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Assert a0 a1, .Assert b0 b1 => (if (a0 == b0) then (__kayo_lt_MaybeExpr a1 b1) else (__kayo_lt_CoreExpr a0 b0))
  | .Let a0 a1 a2 a3, .Let b0 b1 b2 b3 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (__kayo_lt_CoreExpr a3 b3) else (__kayo_lt_CoreExpr a2 b2)) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .If a0 a1 a2, .If b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (__kayo_lt_CoreExpr a2 b2) else (__kayo_lt_CoreExpr a1 b1)) else (__kayo_lt_CoreExpr a0 b0))
  | .Match a0 a1, .Match b0 b1 => (if (a0 == b0) then (__kayo_lt_Arm_nested2 a1 b1) else (__kayo_lt_CoreExpr a0 b0))
  | .Unary a0 a1, .Unary b0 b1 => (if (a0 == b0) then (__kayo_lt_CoreExpr a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Binary a0 a1 a2 a3, .Binary b0 b1 b2 b3 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (__kayo_lt_CoreExpr a3 b3) else (__kayo_lt_CoreExpr a2 b2)) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .Is a0 a1, .Is b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (__kayo_lt_CoreExpr a0 b0))
  | x', y' => __kayo_tag_Node x' < __kayo_tag_Node y'
termination_by structural x
def __kayo_lt_Arm_nested0 (x y : (List CoreExpr)) : Bool :=
  match x, y with
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => if a == b then __kayo_lt_Arm_nested0 xs ys else (__kayo_lt_CoreExpr a b)
termination_by structural x
def __kayo_lt_Arm_nested1 (x y : (List FieldExpr)) : Bool :=
  match x, y with
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => if a == b then __kayo_lt_Arm_nested1 xs ys else (__kayo_lt_FieldExpr a b)
termination_by structural x
def __kayo_lt_Arm_nested2 (x y : (List Arm)) : Bool :=
  match x, y with
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => if a == b then __kayo_lt_Arm_nested2 xs ys else (__kayo_lt_Arm a b)
termination_by structural x
end
instance : KayoKeyOrd Arm := ⟨__kayo_lt_Arm⟩
instance : KayoKeyOrd CoreExpr := ⟨__kayo_lt_CoreExpr⟩
instance : KayoKeyOrd FieldExpr := ⟨__kayo_lt_FieldExpr⟩
instance : KayoKeyOrd MaybeExpr := ⟨__kayo_lt_MaybeExpr⟩
instance : KayoKeyOrd Node := ⟨__kayo_lt_Node⟩
inductive CoreConst where
  | Const : String → CoreTy → CoreExpr → CoreConst
def __kayo_canon_CoreConst (x : CoreConst) : String :=
  match x with
  | .Const a0 a1 a2 => "ctor(CoreConst::Const(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon CoreConst := ⟨__kayo_canon_CoreConst⟩
instance : Repr CoreConst where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_CoreConst (x y : CoreConst) : Bool :=
  match x, y with
  | .Const a0 a1 a2, .Const b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
instance : BEq CoreConst := ⟨__kayo_eq_CoreConst⟩
def __kayo_lt_CoreConst (x y : CoreConst) : Bool :=
  match x, y with
  | .Const a0 a1 a2, .Const b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (KayoKeyOrd.kLt a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
instance : KayoKeyOrd CoreConst := ⟨__kayo_lt_CoreConst⟩
inductive Param where
  | Arg : VarId → CoreTy → Param
def __kayo_canon_Param (x : Param) : String :=
  match x with
  | .Arg a0 a1 => "ctor(Param::Arg(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon Param := ⟨__kayo_canon_Param⟩
instance : Repr Param where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_Param (x y : Param) : Bool :=
  match x, y with
  | .Arg a0 a1, .Arg b0 b1 => (a0 == b0) && (a1 == b1)
instance : BEq Param := ⟨__kayo_eq_Param⟩
def __kayo_lt_Param (x y : Param) : Bool :=
  match x, y with
  | .Arg a0 a1, .Arg b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
instance : KayoKeyOrd Param := ⟨__kayo_lt_Param⟩
inductive ParamName where
  | Name : String → ParamName
def __kayo_canon_ParamName (x : ParamName) : String :=
  match x with
  | .Name a0 => "ctor(ParamName::Name(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon ParamName := ⟨__kayo_canon_ParamName⟩
instance : Repr ParamName where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_ParamName (x y : ParamName) : Bool :=
  match x, y with
  | .Name a0, .Name b0 => (a0 == b0)
instance : BEq ParamName := ⟨__kayo_eq_ParamName⟩
def __kayo_lt_ParamName (x y : ParamName) : Bool :=
  match x, y with
  | .Name a0, .Name b0 => (KayoKeyOrd.kLt a0 b0)
instance : KayoKeyOrd ParamName := ⟨__kayo_lt_ParamName⟩
inductive CoreFn where
  | Fn : String → String → (List ParamName) → (List Param) → CoreTy → MaybeExpr → MaybeExpr → CoreExpr → CoreFn
def __kayo_canon_CoreFn (x : CoreFn) : String :=
  match x with
  | .Fn a0 a1 a2 a3 a4 a5 a6 a7 => "ctor(CoreFn::Fn(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4), (KayoCanon.kCanon a5), (KayoCanon.kCanon a6), (KayoCanon.kCanon a7)] ++ "))"
instance : KayoCanon CoreFn := ⟨__kayo_canon_CoreFn⟩
instance : Repr CoreFn where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_CoreFn (x y : CoreFn) : Bool :=
  match x, y with
  | .Fn a0 a1 a2 a3 a4 a5 a6 a7, .Fn b0 b1 b2 b3 b4 b5 b6 b7 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3) && (a4 == b4) && (a5 == b5) && (a6 == b6) && (a7 == b7)
instance : BEq CoreFn := ⟨__kayo_eq_CoreFn⟩
def __kayo_lt_CoreFn (x y : CoreFn) : Bool :=
  match x, y with
  | .Fn a0 a1 a2 a3 a4 a5 a6 a7, .Fn b0 b1 b2 b3 b4 b5 b6 b7 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (if (a3 == b3) then (if (a4 == b4) then (if (a5 == b5) then (if (a6 == b6) then (KayoKeyOrd.kLt a7 b7) else (KayoKeyOrd.kLt a6 b6)) else (KayoKeyOrd.kLt a5 b5)) else (KayoKeyOrd.kLt a4 b4)) else (KayoKeyOrd.kLt a3 b3)) else (KayoKeyOrd.kLt a2 b2)) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
instance : KayoKeyOrd CoreFn := ⟨__kayo_lt_CoreFn⟩
inductive CoreTest where
  | Test : String → CoreExpr → CoreTest
def __kayo_canon_CoreTest (x : CoreTest) : String :=
  match x with
  | .Test a0 a1 => "ctor(CoreTest::Test(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon CoreTest := ⟨__kayo_canon_CoreTest⟩
instance : Repr CoreTest where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_CoreTest (x y : CoreTest) : Bool :=
  match x, y with
  | .Test a0 a1, .Test b0 b1 => (a0 == b0) && (a1 == b1)
instance : BEq CoreTest := ⟨__kayo_eq_CoreTest⟩
def __kayo_lt_CoreTest (x y : CoreTest) : Bool :=
  match x, y with
  | .Test a0 a1, .Test b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
instance : KayoKeyOrd CoreTest := ⟨__kayo_lt_CoreTest⟩
inductive FieldTy where
  | Field : String → CoreTy → FieldTy
def __kayo_canon_FieldTy (x : FieldTy) : String :=
  match x with
  | .Field a0 a1 => "ctor(FieldTy::Field(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon FieldTy := ⟨__kayo_canon_FieldTy⟩
instance : Repr FieldTy where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_FieldTy (x y : FieldTy) : Bool :=
  match x, y with
  | .Field a0 a1, .Field b0 b1 => (a0 == b0) && (a1 == b1)
instance : BEq FieldTy := ⟨__kayo_eq_FieldTy⟩
def __kayo_lt_FieldTy (x y : FieldTy) : Bool :=
  match x, y with
  | .Field a0 a1, .Field b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
instance : KayoKeyOrd FieldTy := ⟨__kayo_lt_FieldTy⟩
inductive Variant where
  | Unit : String → Variant
  | Tuple : String → (List CoreTy) → Variant
  | Record : String → (List FieldTy) → Variant
def __kayo_canon_Variant (x : Variant) : String :=
  match x with
  | .Unit a0 => "ctor(Variant::Unit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Tuple a0 a1 => "ctor(Variant::Tuple(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Record a0 a1 => "ctor(Variant::Record(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon Variant := ⟨__kayo_canon_Variant⟩
instance : Repr Variant where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_Variant (x y : Variant) : Bool :=
  match x, y with
  | .Unit a0, .Unit b0 => (a0 == b0)
  | .Tuple a0 a1, .Tuple b0 b1 => (a0 == b0) && (a1 == b1)
  | .Record a0 a1, .Record b0 b1 => (a0 == b0) && (a1 == b1)
  | _, _ => false
instance : BEq Variant := ⟨__kayo_eq_Variant⟩
def __kayo_tag_Variant : Variant → Nat
  | .Unit _ => 0
  | .Tuple _ _ => 1
  | .Record _ _ => 2
def __kayo_lt_Variant (x y : Variant) : Bool :=
  match x, y with
  | .Unit a0, .Unit b0 => (KayoKeyOrd.kLt a0 b0)
  | .Tuple a0 a1, .Tuple b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Record a0 a1, .Record b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_Variant x' < __kayo_tag_Variant y'
instance : KayoKeyOrd Variant := ⟨__kayo_lt_Variant⟩
inductive DataDecl where
  | Struct : String → (List ParamName) → (List FieldTy) → DataDecl
  | Enum : String → (List ParamName) → (List Variant) → DataDecl
def __kayo_canon_DataDecl (x : DataDecl) : String :=
  match x with
  | .Struct a0 a1 a2 => "ctor(DataDecl::Struct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Enum a0 a1 a2 => "ctor(DataDecl::Enum(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon DataDecl := ⟨__kayo_canon_DataDecl⟩
instance : Repr DataDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_DataDecl (x y : DataDecl) : Bool :=
  match x, y with
  | .Struct a0 a1 a2, .Struct b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .Enum a0 a1 a2, .Enum b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | _, _ => false
instance : BEq DataDecl := ⟨__kayo_eq_DataDecl⟩
def __kayo_tag_DataDecl : DataDecl → Nat
  | .Struct _ _ _ => 0
  | .Enum _ _ _ => 1
def __kayo_lt_DataDecl (x y : DataDecl) : Bool :=
  match x, y with
  | .Struct a0 a1 a2, .Struct b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (KayoKeyOrd.kLt a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .Enum a0 a1 a2, .Enum b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (KayoKeyOrd.kLt a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_DataDecl x' < __kayo_tag_DataDecl y'
instance : KayoKeyOrd DataDecl := ⟨__kayo_lt_DataDecl⟩
inductive CoreProgram where
  | Program : (List DataDecl) → (List CoreConst) → (List CoreFn) → (List CoreTest) → CoreProgram
def __kayo_canon_CoreProgram (x : CoreProgram) : String :=
  match x with
  | .Program a0 a1 a2 a3 => "ctor(CoreProgram::Program(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
instance : KayoCanon CoreProgram := ⟨__kayo_canon_CoreProgram⟩
instance : Repr CoreProgram where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_CoreProgram (x y : CoreProgram) : Bool :=
  match x, y with
  | .Program a0 a1 a2 a3, .Program b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
instance : BEq CoreProgram := ⟨__kayo_eq_CoreProgram⟩
def __kayo_lt_CoreProgram (x y : CoreProgram) : Bool :=
  match x, y with
  | .Program a0 a1 a2 a3, .Program b0 b1 b2 b3 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (KayoKeyOrd.kLt a3 b3) else (KayoKeyOrd.kLt a2 b2)) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
instance : KayoKeyOrd CoreProgram := ⟨__kayo_lt_CoreProgram⟩
inductive CoreVal where
  | Unit : CoreVal
  | Num : String → Int → CoreVal
  | Float : String → Int → CoreVal
  | Bool : Bool → CoreVal
  | Text : String → CoreVal
  | Raw : KayoBytes → CoreVal
  | Opt : (Option CoreVal) → CoreVal
  | Outcome : (Except CoreVal CoreVal) → CoreVal
  | Pair : CoreVal → CoreVal → CoreVal
  | Seq : (List CoreVal) → CoreVal
  | Dict : (KayoMap CoreVal CoreVal) → CoreVal
  | Keys : (KayoMap CoreVal CoreVal) → CoreVal
  | Record : String → (KayoMap String CoreVal) → CoreVal
  | Ctor : String → String → (List CoreVal) → CoreVal
  | Variant : String → String → (KayoMap String CoreVal) → CoreVal
mutual
def __kayo_canon_CoreVal (x : CoreVal) : String :=
  match x with
  | .Unit => "ctor(CoreVal::Unit" ++ String.intercalate ", " [] ++ ")"
  | .Num a0 a1 => "ctor(CoreVal::Num(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Float a0 a1 => "ctor(CoreVal::Float(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Bool a0 => "ctor(CoreVal::Bool(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Text a0 => "ctor(CoreVal::Text(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Raw a0 => "ctor(CoreVal::Raw(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Opt a0 => "ctor(CoreVal::Opt(" ++ String.intercalate ", " [(__kayo_canon_CoreVal_nested0 a0)] ++ "))"
  | .Outcome a0 => "ctor(CoreVal::Outcome(" ++ String.intercalate ", " [(__kayo_canon_CoreVal_nested1 a0)] ++ "))"
  | .Pair a0 a1 => "ctor(CoreVal::Pair(" ++ String.intercalate ", " [(__kayo_canon_CoreVal a0), (__kayo_canon_CoreVal a1)] ++ "))"
  | .Seq a0 => "ctor(CoreVal::Seq(" ++ String.intercalate ", " [("list([" ++ String.intercalate ", " (__kayo_canon_CoreVal_nested2 a0) ++ "])" )] ++ "))"
  | .Dict a0 => "ctor(CoreVal::Dict(" ++ String.intercalate ", " [(__kayo_canon_CoreVal_nested3 a0)] ++ "))"
  | .Keys a0 => "ctor(CoreVal::Keys(" ++ String.intercalate ", " [(__kayo_canon_CoreVal_nested3 a0)] ++ "))"
  | .Record a0 a1 => "ctor(CoreVal::Record(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_CoreVal_nested4 a1)] ++ "))"
  | .Ctor a0 a1 a2 => "ctor(CoreVal::Ctor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), ("list([" ++ String.intercalate ", " (__kayo_canon_CoreVal_nested2 a2) ++ "])" )] ++ "))"
  | .Variant a0 a1 a2 => "ctor(CoreVal::Variant(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_CoreVal_nested4 a2)] ++ "))"
termination_by structural x
def __kayo_canon_CoreVal_nested0 (x : (Option CoreVal)) : String :=
  match x with
  | none => "none"
  | some a => "some(" ++ (__kayo_canon_CoreVal a) ++ ")"
termination_by structural x
def __kayo_canon_CoreVal_nested1 (x : (Except CoreVal CoreVal)) : String :=
  match x with
  | .ok a => "ok(" ++ (__kayo_canon_CoreVal a) ++ ")"
  | .error c => "err(" ++ (__kayo_canon_CoreVal c) ++ ")"
termination_by structural x
def __kayo_canon_CoreVal_nested2 (x : (List CoreVal)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_CoreVal a) :: __kayo_canon_CoreVal_nested2 xs
termination_by structural x
def __kayo_canon_CoreVal_nested3 (x : (KayoMap CoreVal CoreVal)) : String :=
  match x with
  | ⟨a⟩ => "map({" ++ String.intercalate ", " (__kayo_canon_CoreVal_nested3_entries a) ++ "})"
termination_by structural x
def __kayo_canon_CoreVal_nested3_entries (x : List (CoreVal × CoreVal)) : List String :=
  match x with
  | [] => []
  | (a,b) :: xs => ((__kayo_canon_CoreVal a) ++ " => " ++ (__kayo_canon_CoreVal b)) :: __kayo_canon_CoreVal_nested3_entries xs
termination_by structural x
def __kayo_canon_CoreVal_nested4 (x : (KayoMap String CoreVal)) : String :=
  match x with
  | ⟨a⟩ => "map({" ++ String.intercalate ", " (__kayo_canon_CoreVal_nested4_entries a) ++ "})"
termination_by structural x
def __kayo_canon_CoreVal_nested4_entries (x : List (String × CoreVal)) : List String :=
  match x with
  | [] => []
  | (a,b) :: xs => ((KayoCanon.kCanon a) ++ " => " ++ (__kayo_canon_CoreVal b)) :: __kayo_canon_CoreVal_nested4_entries xs
termination_by structural x
end
instance : KayoCanon CoreVal := ⟨__kayo_canon_CoreVal⟩
instance : Repr CoreVal where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_CoreVal (x y : CoreVal) : Bool :=
  match x, y with
  | .Unit, .Unit => true
  | .Num a0 a1, .Num b0 b1 => (a0 == b0) && (a1 == b1)
  | .Float a0 a1, .Float b0 b1 => (a0 == b0) && (a1 == b1)
  | .Bool a0, .Bool b0 => (a0 == b0)
  | .Text a0, .Text b0 => (a0 == b0)
  | .Raw a0, .Raw b0 => (a0 == b0)
  | .Opt a0, .Opt b0 => (__kayo_eq_CoreVal_nested0 a0 b0)
  | .Outcome a0, .Outcome b0 => (__kayo_eq_CoreVal_nested1 a0 b0)
  | .Pair a0 a1, .Pair b0 b1 => (__kayo_eq_CoreVal a0 b0) && (__kayo_eq_CoreVal a1 b1)
  | .Seq a0, .Seq b0 => (__kayo_eq_CoreVal_nested2 a0 b0)
  | .Dict a0, .Dict b0 => (__kayo_eq_CoreVal_nested3 a0 b0)
  | .Keys a0, .Keys b0 => (__kayo_eq_CoreVal_nested3 a0 b0)
  | .Record a0 a1, .Record b0 b1 => (a0 == b0) && (__kayo_eq_CoreVal_nested4 a1 b1)
  | .Ctor a0 a1 a2, .Ctor b0 b1 b2 => (a0 == b0) && (a1 == b1) && (__kayo_eq_CoreVal_nested2 a2 b2)
  | .Variant a0 a1 a2, .Variant b0 b1 b2 => (a0 == b0) && (a1 == b1) && (__kayo_eq_CoreVal_nested4 a2 b2)
  | _, _ => false
termination_by structural x
def __kayo_eq_CoreVal_nested0 (x y : (Option CoreVal)) : Bool :=
  match x, y with
  | none, none => true
  | some a, some b => (__kayo_eq_CoreVal a b)
  | _, _ => false
termination_by structural x
def __kayo_eq_CoreVal_nested1 (x y : (Except CoreVal CoreVal)) : Bool :=
  match x, y with
  | .ok a, .ok b => (__kayo_eq_CoreVal a b)
  | .error c, .error d => (__kayo_eq_CoreVal c d)
  | _, _ => false
termination_by structural x
def __kayo_eq_CoreVal_nested2 (x y : (List CoreVal)) : Bool :=
  match x, y with
  | [], [] => true
  | a :: xs, b :: ys => (__kayo_eq_CoreVal a b) && __kayo_eq_CoreVal_nested2 xs ys
  | _, _ => false
termination_by structural x
def __kayo_eq_CoreVal_nested3 (x y : (KayoMap CoreVal CoreVal)) : Bool :=
  match x, y with
  | ⟨a⟩, ⟨b⟩ => (__kayo_eq_CoreVal_nested5 a b)
termination_by structural x
def __kayo_eq_CoreVal_nested4 (x y : (KayoMap String CoreVal)) : Bool :=
  match x, y with
  | ⟨a⟩, ⟨b⟩ => (__kayo_eq_CoreVal_nested6 a b)
termination_by structural x
def __kayo_eq_CoreVal_nested5 (x y : (List (CoreVal × CoreVal))) : Bool :=
  match x, y with
  | [], [] => true
  | a :: xs, b :: ys => (__kayo_eq_CoreVal_nested7 a b) && __kayo_eq_CoreVal_nested5 xs ys
  | _, _ => false
termination_by structural x
def __kayo_eq_CoreVal_nested6 (x y : (List (String × CoreVal))) : Bool :=
  match x, y with
  | [], [] => true
  | a :: xs, b :: ys => (__kayo_eq_CoreVal_nested8 a b) && __kayo_eq_CoreVal_nested6 xs ys
  | _, _ => false
termination_by structural x
def __kayo_eq_CoreVal_nested7 (x y : (CoreVal × CoreVal)) : Bool :=
  match x, y with
  | (a,c), (b,d) => (__kayo_eq_CoreVal a b) && (__kayo_eq_CoreVal c d)
termination_by structural x
def __kayo_eq_CoreVal_nested8 (x y : (String × CoreVal)) : Bool :=
  match x, y with
  | (a,c), (b,d) => (a == b) && (__kayo_eq_CoreVal c d)
termination_by structural x
end
instance : BEq CoreVal := ⟨__kayo_eq_CoreVal⟩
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
def __kayo_lt_CoreVal (x y : CoreVal) : Bool :=
  match x, y with
  | .Unit, .Unit => false
  | .Num a0 a1, .Num b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Float a0 a1, .Float b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Bool a0, .Bool b0 => (KayoKeyOrd.kLt a0 b0)
  | .Text a0, .Text b0 => (KayoKeyOrd.kLt a0 b0)
  | .Raw a0, .Raw b0 => (KayoKeyOrd.kLt a0 b0)
  | .Opt a0, .Opt b0 => (__kayo_lt_CoreVal_nested0 a0 b0)
  | .Outcome a0, .Outcome b0 => (__kayo_lt_CoreVal_nested1 a0 b0)
  | .Pair a0 a1, .Pair b0 b1 => (if (a0 == b0) then (__kayo_lt_CoreVal a1 b1) else (__kayo_lt_CoreVal a0 b0))
  | .Seq a0, .Seq b0 => (__kayo_lt_CoreVal_nested2 a0 b0)
  | .Dict a0, .Dict b0 => (__kayo_lt_CoreVal_nested3 a0 b0)
  | .Keys a0, .Keys b0 => (__kayo_lt_CoreVal_nested3 a0 b0)
  | .Record a0 a1, .Record b0 b1 => (if (a0 == b0) then (__kayo_lt_CoreVal_nested4 a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Ctor a0 a1 a2, .Ctor b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (__kayo_lt_CoreVal_nested2 a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .Variant a0 a1 a2, .Variant b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (__kayo_lt_CoreVal_nested4 a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_CoreVal x' < __kayo_tag_CoreVal y'
termination_by structural x
def __kayo_lt_CoreVal_nested0 (x y : (Option CoreVal)) : Bool :=
  match x, y with
  | some a, some b => (__kayo_lt_CoreVal a b)
  | some _, none => true
  | none, _ => false
termination_by structural x
def __kayo_lt_CoreVal_nested1 (x y : (Except CoreVal CoreVal)) : Bool :=
  match x, y with
  | .ok a, .ok b => (__kayo_lt_CoreVal a b)
  | .error c, .error d => (__kayo_lt_CoreVal c d)
  | .ok _, .error _ => true
  | .error _, .ok _ => false
termination_by structural x
def __kayo_lt_CoreVal_nested2 (x y : (List CoreVal)) : Bool :=
  match x, y with
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => if a == b then __kayo_lt_CoreVal_nested2 xs ys else (__kayo_lt_CoreVal a b)
termination_by structural x
def __kayo_lt_CoreVal_nested3 (x y : (KayoMap CoreVal CoreVal)) : Bool :=
  match x, y with
  | ⟨a⟩, ⟨b⟩ => (__kayo_lt_CoreVal_nested5 a b)
termination_by structural x
def __kayo_lt_CoreVal_nested4 (x y : (KayoMap String CoreVal)) : Bool :=
  match x, y with
  | ⟨a⟩, ⟨b⟩ => (__kayo_lt_CoreVal_nested6 a b)
termination_by structural x
def __kayo_lt_CoreVal_nested5 (x y : (List (CoreVal × CoreVal))) : Bool :=
  match x, y with
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => if a == b then __kayo_lt_CoreVal_nested5 xs ys else (__kayo_lt_CoreVal_nested7 a b)
termination_by structural x
def __kayo_lt_CoreVal_nested6 (x y : (List (String × CoreVal))) : Bool :=
  match x, y with
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => if a == b then __kayo_lt_CoreVal_nested6 xs ys else (__kayo_lt_CoreVal_nested8 a b)
termination_by structural x
def __kayo_lt_CoreVal_nested7 (x y : (CoreVal × CoreVal)) : Bool :=
  match x, y with
  | (a,c), (b,d) => if a == b then (__kayo_lt_CoreVal c d) else (__kayo_lt_CoreVal a b)
termination_by structural x
def __kayo_lt_CoreVal_nested8 (x y : (String × CoreVal)) : Bool :=
  match x, y with
  | (a,c), (b,d) => if a == b then (__kayo_lt_CoreVal c d) else (KayoKeyOrd.kLt a b)
termination_by structural x
end
instance : KayoKeyOrd CoreVal := ⟨__kayo_lt_CoreVal⟩

end KayoSpec
end

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace KayoSpec

end KayoSpec
