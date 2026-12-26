module
public import Spec.ElaborateDecls
public import Spec.UsefulnessCmp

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
def __kayo_tag_Due : Due → Nat
  | .Literal _ _ => 0
  | .Fixed _ => 1
  | .Bits _ _ => 2
  | .Measure _ => 3
  | .Covered _ => 4
def __kayo_cmp_Due (x y : Due) : Ordering :=
  match x with
  | .Literal a0 a1 => match y with | .Literal b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 0 (__kayo_tag_Due y)
  | .Fixed a0 => match y with | .Fixed b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_Due y)
  | .Bits a0 a1 => match y with | .Bits b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 2 (__kayo_tag_Due y)
  | .Measure a0 => match y with | .Measure b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_Due y)
  | .Covered a0 => match y with | .Covered b0 => (KayoCmp.kCmp a0 b0) | _ => compare 4 (__kayo_tag_Due y)
instance : KayoCmp Due := ⟨__kayo_cmp_Due⟩
instance : BEq Due := ⟨fun x y => __kayo_cmp_Due x y == .eq⟩
instance : KayoKeyOrd Due := ⟨fun x y => __kayo_cmp_Due x y == .lt⟩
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
def __kayo_cmp_VarKind.beq (x y : VarKind) : Bool := __kayo_tag_VarKind x == __kayo_tag_VarKind y
theorem __kayo_cmp_VarKind.beq_eq (x y : VarKind) : __kayo_cmp_VarKind.beq x y = (__kayo_cmp_VarKind x y == .eq) := Std.compare_beq_eq_beq.symm
instance : BEq VarKind := ⟨__kayo_cmp_VarKind.beq⟩
instance : KayoKeyOrd VarKind := ⟨fun x y => __kayo_cmp_VarKind x y == .lt⟩
def __kayo_cmp_Elab (x y : Elab) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (match (KayoCmp.kCmp a7 b7) with | .eq => (match (KayoCmp.kCmp a8 b8) with | .eq => (match (KayoCmp.kCmp a9 b9) with | .eq => (match (KayoCmp.kCmp a10 b10) with | .eq => (match (KayoCmp.kCmp a11 b11) with | .eq => (match (KayoCmp.kCmp a12 b12) with | .eq => (match (KayoCmp.kCmp a13 b13) with | .eq => (KayoCmp.kCmp a14 b14) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp Elab := ⟨__kayo_cmp_Elab⟩
instance : BEq Elab := ⟨fun x y => __kayo_cmp_Elab x y == .eq⟩
instance : KayoKeyOrd Elab := ⟨fun x y => __kayo_cmp_Elab x y == .lt⟩
def __kayo_cmp_ElabCall (x y : ElabCall) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp ElabCall := ⟨__kayo_cmp_ElabCall⟩
instance : BEq ElabCall := ⟨fun x y => __kayo_cmp_ElabCall x y == .eq⟩
instance : KayoKeyOrd ElabCall := ⟨fun x y => __kayo_cmp_ElabCall x y == .lt⟩
def __kayo_cmp_Elaboration (x y : Elaboration) : Ordering :=
  match x with
  | .mk a0 a1 => match y with | .mk b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp Elaboration := ⟨__kayo_cmp_Elaboration⟩
instance : BEq Elaboration := ⟨fun x y => __kayo_cmp_Elaboration x y == .eq⟩
instance : KayoKeyOrd Elaboration := ⟨fun x y => __kayo_cmp_Elaboration x y == .lt⟩

end KayoSpec
