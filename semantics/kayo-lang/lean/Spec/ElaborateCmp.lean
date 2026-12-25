module
public import Spec.ElaborateDecls
public import Spec.AstCmp
public import Spec.HelpersCmp
public import Spec.TyformsCmp
public import Spec.VerifyCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_cmp_BoundUse (x y : BoundUse) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp BoundUse := ⟨__kayo_cmp_BoundUse⟩
instance : BEq BoundUse := ⟨fun x y => __kayo_cmp_BoundUse x y == .eq⟩
instance : KayoKeyOrd BoundUse := ⟨fun x y => __kayo_cmp_BoundUse x y == .lt⟩
def __kayo_cmp_NatFloor (x y : NatFloor) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp NatFloor := ⟨__kayo_cmp_NatFloor⟩
instance : BEq NatFloor := ⟨fun x y => __kayo_cmp_NatFloor x y == .eq⟩
instance : KayoKeyOrd NatFloor := ⟨fun x y => __kayo_cmp_NatFloor x y == .lt⟩
def __kayo_tag_VarKind : VarKind → Nat
  | .Any => 0
  | .Nat => 1
  | .Integer => 2
  | .Float => 3
  | .Scalar => 4
def __kayo_cmp_VarKind (x y : VarKind) : Ordering :=
  compare (__kayo_tag_VarKind x) (__kayo_tag_VarKind y)
instance : KayoCmp VarKind := ⟨__kayo_cmp_VarKind⟩
instance : BEq VarKind := ⟨fun x y => __kayo_cmp_VarKind x y == .eq⟩
instance : KayoKeyOrd VarKind := ⟨fun x y => __kayo_cmp_VarKind x y == .lt⟩
def __kayo_cmp_Elab (x y : Elab) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (match (KayoCmp.kCmp a7 b7) with | .eq => (match (KayoCmp.kCmp a8 b8) with | .eq => (match (KayoCmp.kCmp a9 b9) with | .eq => (match (KayoCmp.kCmp a10 b10) with | .eq => (KayoCmp.kCmp a11 b11) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp Elab := ⟨__kayo_cmp_Elab⟩
instance : BEq Elab := ⟨fun x y => __kayo_cmp_Elab x y == .eq⟩
instance : KayoKeyOrd Elab := ⟨fun x y => __kayo_cmp_Elab x y == .lt⟩
def __kayo_cmp_ElabCall (x y : ElabCall) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp ElabCall := ⟨__kayo_cmp_ElabCall⟩
instance : BEq ElabCall := ⟨fun x y => __kayo_cmp_ElabCall x y == .eq⟩
instance : KayoKeyOrd ElabCall := ⟨fun x y => __kayo_cmp_ElabCall x y == .lt⟩

end KayoSpec
