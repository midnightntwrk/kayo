module
public import Spec.BuiltinsRangemapDecls
public import Spec.AstCmp
public import Spec.BuiltinsCollCmp
public import Spec.BuiltinsFloatCmp
public import Spec.BuiltinsIntCmp
public import Spec.BuiltinsScalarCmp
public import Spec.HookViewsCmp
public import Spec.MintWidthCmp
public import Spec.NormalizeCmp
public import Spec.OverloadCmp
public import Spec.SignatureCmp
public import Spec.TheoryCmp
public import Spec.ValidateCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_cmp_Basis (x y : Basis) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => match y with | .mk b0 b1 b2 b3 b4 b5 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (KayoCmp.kCmp a5 b5) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp Basis := ⟨__kayo_cmp_Basis⟩
instance : BEq Basis := ⟨fun x y => __kayo_cmp_Basis x y == .eq⟩
instance : KayoKeyOrd Basis := ⟨fun x y => __kayo_cmp_Basis x y == .lt⟩
def __kayo_tag_Bound : Bound → Nat
  | .Num _ => 0
  | .Alien => 1
  | .Odd => 2
def __kayo_cmp_Bound (x y : Bound) : Ordering :=
  match x with
  | .Num a0 => match y with | .Num b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_Bound y)
  | .Alien => match y with | .Alien => Ordering.eq | _ => compare 1 (__kayo_tag_Bound y)
  | .Odd => match y with | .Odd => Ordering.eq | _ => compare 2 (__kayo_tag_Bound y)
instance : KayoCmp Bound := ⟨__kayo_cmp_Bound⟩
instance : BEq Bound := ⟨fun x y => __kayo_cmp_Bound x y == .eq⟩
instance : KayoKeyOrd Bound := ⟨fun x y => __kayo_cmp_Bound x y == .lt⟩
def __kayo_tag_Cut : Cut → Nat
  | .Pair _ _ => 0
  | .Foreign => 1
def __kayo_cmp_Cut (x y : Cut) : Ordering :=
  match x with
  | .Pair a0 a1 => match y with | .Pair b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 0 (__kayo_tag_Cut y)
  | .Foreign => match y with | .Foreign => Ordering.eq | _ => compare 1 (__kayo_tag_Cut y)
instance : KayoCmp Cut := ⟨__kayo_cmp_Cut⟩
instance : BEq Cut := ⟨fun x y => __kayo_cmp_Cut x y == .eq⟩
instance : KayoKeyOrd Cut := ⟨fun x y => __kayo_cmp_Cut x y == .lt⟩
def __kayo_cmp_Seg (x y : Seg) : Ordering :=
  match x with
  | .Seg a0 a1 a2 => match y with | .Seg b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp Seg := ⟨__kayo_cmp_Seg⟩
instance : BEq Seg := ⟨fun x y => __kayo_cmp_Seg x y == .eq⟩
instance : KayoKeyOrd Seg := ⟨fun x y => __kayo_cmp_Seg x y == .lt⟩
def __kayo_tag_Dec : Dec → Nat
  | .Gone => 0
  | .Segs _ => 1
def __kayo_cmp_Dec (x y : Dec) : Ordering :=
  match x with
  | .Gone => match y with | .Gone => Ordering.eq | _ => compare 0 (__kayo_tag_Dec y)
  | .Segs a0 => match y with | .Segs b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_Dec y)
instance : KayoCmp Dec := ⟨__kayo_cmp_Dec⟩
instance : BEq Dec := ⟨fun x y => __kayo_cmp_Dec x y == .eq⟩
instance : KayoKeyOrd Dec := ⟨fun x y => __kayo_cmp_Dec x y == .lt⟩
def __kayo_tag_RangeOut : RangeOut → Nat
  | .Val _ => 0
  | .NoVal => 1
  | .Stuck => 2
  | .Halt _ => 3
def __kayo_cmp_RangeOut (x y : RangeOut) : Ordering :=
  match x with
  | .Val a0 => match y with | .Val b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_RangeOut y)
  | .NoVal => match y with | .NoVal => Ordering.eq | _ => compare 1 (__kayo_tag_RangeOut y)
  | .Stuck => match y with | .Stuck => Ordering.eq | _ => compare 2 (__kayo_tag_RangeOut y)
  | .Halt a0 => match y with | .Halt b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_RangeOut y)
instance : KayoCmp RangeOut := ⟨__kayo_cmp_RangeOut⟩
instance : BEq RangeOut := ⟨fun x y => __kayo_cmp_RangeOut x y == .eq⟩
instance : KayoKeyOrd RangeOut := ⟨fun x y => __kayo_cmp_RangeOut x y == .lt⟩
def __kayo_cmp_Roles (x y : Roles) : Ordering :=
  match x with
  | .Roles a0 a1 a2 a3 => match y with | .Roles b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp Roles := ⟨__kayo_cmp_Roles⟩
instance : BEq Roles := ⟨fun x y => __kayo_cmp_Roles x y == .eq⟩
instance : KayoKeyOrd Roles := ⟨fun x y => __kayo_cmp_Roles x y == .lt⟩

end KayoSpec
