module
public import Spec.FactsDecls
public import Spec.RefuteCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_tag_Fm : Fm → Nat
  | .True => 0
  | .False => 1
  | .Same _ _ => 2
  | .SameId _ _ => 3
  | .Free _ => 4
  | .Neg _ => 5
  | .All _ => 6
  | .Any _ => 7
mutual
def __kayo_cmp_Fm (x y : Fm) : Ordering :=
  match x with
  | .True => match y with | .True => Ordering.eq | _ => compare 0 (__kayo_tag_Fm y)
  | .False => match y with | .False => Ordering.eq | _ => compare 1 (__kayo_tag_Fm y)
  | .Same a0 a1 => match y with | .Same b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 2 (__kayo_tag_Fm y)
  | .SameId a0 a1 => match y with | .SameId b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 3 (__kayo_tag_Fm y)
  | .Free a0 => match y with | .Free b0 => (KayoCmp.kCmp a0 b0) | _ => compare 4 (__kayo_tag_Fm y)
  | .Neg a0 => match y with | .Neg b0 => (__kayo_cmp_Fm a0 b0) | _ => compare 5 (__kayo_tag_Fm y)
  | .All a0 => match y with | .All b0 => (__kayo_cmp_Fm_nested0 a0 b0) | _ => compare 6 (__kayo_tag_Fm y)
  | .Any a0 => match y with | .Any b0 => (__kayo_cmp_Fm_nested0 a0 b0) | _ => compare 7 (__kayo_tag_Fm y)
termination_by structural x
def __kayo_cmp_Fm_nested0 (x y : (List Fm)) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_Fm a b) with | .eq => __kayo_cmp_Fm_nested0 xs ys | o => o
termination_by structural x
end
instance : KayoCmp Fm := ⟨__kayo_cmp_Fm⟩
instance : BEq Fm := ⟨fun x y => __kayo_cmp_Fm x y == .eq⟩
instance : KayoKeyOrd Fm := ⟨fun x y => __kayo_cmp_Fm x y == .lt⟩
def __kayo_cmp_Known (x y : Known) : Ordering :=
  match x with
  | .mk a0 a1 => match y with | .mk b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp Known := ⟨__kayo_cmp_Known⟩
instance : BEq Known := ⟨fun x y => __kayo_cmp_Known x y == .eq⟩
instance : KayoKeyOrd Known := ⟨fun x y => __kayo_cmp_Known x y == .lt⟩

end KayoSpec
