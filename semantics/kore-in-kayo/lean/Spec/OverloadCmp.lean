module
public import Spec.OverloadDecls
public import Spec.AstCmp
public import Spec.SignatureCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_cmp_Anywhere (x y : Anywhere) : Ordering :=
  match x with
  | .mk a0 a1 => match y with | .mk b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp Anywhere := ⟨__kayo_cmp_Anywhere⟩
instance : BEq Anywhere := ⟨fun x y => __kayo_cmp_Anywhere x y == .eq⟩
instance : KayoKeyOrd Anywhere := ⟨fun x y => __kayo_cmp_Anywhere x y == .lt⟩
def __kayo_cmp_Inverse (x y : Inverse) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp Inverse := ⟨__kayo_cmp_Inverse⟩
instance : BEq Inverse := ⟨fun x y => __kayo_cmp_Inverse x y == .eq⟩
instance : KayoKeyOrd Inverse := ⟨fun x y => __kayo_cmp_Inverse x y == .lt⟩
def __kayo_cmp_Overloads (x y : Overloads) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (match (KayoCmp.kCmp a7 b7) with | .eq => (match (KayoCmp.kCmp a8 b8) with | .eq => (match (KayoCmp.kCmp a9 b9) with | .eq => (match (KayoCmp.kCmp a10 b10) with | .eq => (match (KayoCmp.kCmp a11 b11) with | .eq => (KayoCmp.kCmp a12 b12) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp Overloads := ⟨__kayo_cmp_Overloads⟩
instance : BEq Overloads := ⟨fun x y => __kayo_cmp_Overloads x y == .eq⟩
instance : KayoKeyOrd Overloads := ⟨fun x y => __kayo_cmp_Overloads x y == .lt⟩
def __kayo_tag_Link : Link → Nat
  | .Family _ _ => 0
  | .Function _ _ => 1
  | .Unlinked => 2
def __kayo_cmp_Link (x y : Link) : Ordering :=
  match x with
  | .Family a0 a1 => match y with | .Family b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 0 (__kayo_tag_Link y)
  | .Function a0 a1 => match y with | .Function b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_Link y)
  | .Unlinked => match y with | .Unlinked => Ordering.eq | _ => compare 2 (__kayo_tag_Link y)
instance : KayoCmp Link := ⟨__kayo_cmp_Link⟩
instance : BEq Link := ⟨fun x y => __kayo_cmp_Link x y == .eq⟩
instance : KayoKeyOrd Link := ⟨fun x y => __kayo_cmp_Link x y == .lt⟩

end KayoSpec
