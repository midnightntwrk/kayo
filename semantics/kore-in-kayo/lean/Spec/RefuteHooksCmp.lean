module
public import Spec.RefuteHooksDecls
public import Spec.EvalCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_tag_HkHv : HkHv → Nat
  | .Val _ => 0
  | .NoVal => 1
  | .Unknown => 2
def __kayo_cmp_HkHv (x y : HkHv) : Ordering :=
  match x with
  | .Val a0 => match y with | .Val b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_HkHv y)
  | .NoVal => match y with | .NoVal => Ordering.eq | _ => compare 1 (__kayo_tag_HkHv y)
  | .Unknown => match y with | .Unknown => Ordering.eq | _ => compare 2 (__kayo_tag_HkHv y)
instance : KayoCmp HkHv := ⟨__kayo_cmp_HkHv⟩
instance : BEq HkHv := ⟨fun x y => __kayo_cmp_HkHv x y == .eq⟩
instance : KayoKeyOrd HkHv := ⟨fun x y => __kayo_cmp_HkHv x y == .lt⟩
def __kayo_cmp_HkMarks (x y : HkMarks) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 => match y with | .mk b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp HkMarks := ⟨__kayo_cmp_HkMarks⟩
instance : BEq HkMarks := ⟨fun x y => __kayo_cmp_HkMarks x y == .eq⟩
instance : KayoKeyOrd HkMarks := ⟨fun x y => __kayo_cmp_HkMarks x y == .lt⟩
def __kayo_cmp_HkPaint (x y : HkPaint) : Ordering :=
  match x with
  | .HkPaint a0 a1 a2 => match y with | .HkPaint b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp HkPaint := ⟨__kayo_cmp_HkPaint⟩
instance : BEq HkPaint := ⟨fun x y => __kayo_cmp_HkPaint x y == .eq⟩
instance : KayoKeyOrd HkPaint := ⟨fun x y => __kayo_cmp_HkPaint x y == .lt⟩

end KayoSpec
