module
public import Spec.FamiliesDecls
public import Spec.AnywhereCmp
public import Spec.AstCmp
public import Spec.BuiltinsIntCmp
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
def __kayo_tag_Meet : Meet → Nat
  | .At _ => 0
  | .Apart => 1
  | .Unknown => 2
def __kayo_cmp_Meet (x y : Meet) : Ordering :=
  match x with
  | .At a0 => match y with | .At b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_Meet y)
  | .Apart => match y with | .Apart => Ordering.eq | _ => compare 1 (__kayo_tag_Meet y)
  | .Unknown => match y with | .Unknown => Ordering.eq | _ => compare 2 (__kayo_tag_Meet y)
instance : KayoCmp Meet := ⟨__kayo_cmp_Meet⟩
instance : BEq Meet := ⟨fun x y => __kayo_cmp_Meet x y == .eq⟩
instance : KayoKeyOrd Meet := ⟨fun x y => __kayo_cmp_Meet x y == .lt⟩
def __kayo_cmp_Naming (x y : Naming) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (KayoCmp.kCmp a6 b6) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp Naming := ⟨__kayo_cmp_Naming⟩
instance : BEq Naming := ⟨fun x y => __kayo_cmp_Naming x y == .eq⟩
instance : KayoKeyOrd Naming := ⟨fun x y => __kayo_cmp_Naming x y == .lt⟩
def __kayo_tag_Spot : Spot → Nat
  | .Sort _ => 0
  | .Anywhere => 1
def __kayo_cmp_Spot (x y : Spot) : Ordering :=
  match x with
  | .Sort a0 => match y with | .Sort b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_Spot y)
  | .Anywhere => match y with | .Anywhere => Ordering.eq | _ => compare 1 (__kayo_tag_Spot y)
instance : KayoCmp Spot := ⟨__kayo_cmp_Spot⟩
instance : BEq Spot := ⟨fun x y => __kayo_cmp_Spot x y == .eq⟩
instance : KayoKeyOrd Spot := ⟨fun x y => __kayo_cmp_Spot x y == .lt⟩
def __kayo_cmp_Written (x y : Written) : Ordering :=
  match x with
  | .mk a0 a1 => match y with | .mk b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp Written := ⟨__kayo_cmp_Written⟩
instance : BEq Written := ⟨fun x y => __kayo_cmp_Written x y == .eq⟩
instance : KayoKeyOrd Written := ⟨fun x y => __kayo_cmp_Written x y == .lt⟩

end KayoSpec
