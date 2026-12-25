module
public import Spec.UsefulnessDecls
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
def __kayo_tag_MPat : MPat → Nat
  | .Wild => 0
  | .Ctor _ _ => 1
  | .Rec _ _ => 2
mutual
def __kayo_cmp_MPat (x y : MPat) : Ordering :=
  match x with
  | .Wild => match y with | .Wild => Ordering.eq | _ => compare 0 (__kayo_tag_MPat y)
  | .Ctor a0 a1 => match y with | .Ctor b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_MPat_nested0 a1 b1) | o => o) | _ => compare 1 (__kayo_tag_MPat y)
  | .Rec a0 a1 => match y with | .Rec b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_MPat_nested1 a1 b1) | o => o) | _ => compare 2 (__kayo_tag_MPat y)
termination_by structural x
def __kayo_cmp_MPat_nested0 (x y : (List MPat)) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_MPat a b) with | .eq => __kayo_cmp_MPat_nested0 xs ys | o => o
termination_by structural x
def __kayo_cmp_MPat_nested1 (x y : (List (String × MPat))) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_MPat_nested2 a b) with | .eq => __kayo_cmp_MPat_nested1 xs ys | o => o
termination_by structural x
def __kayo_cmp_MPat_nested2 (x y : (String × MPat)) : Ordering :=
  match x, y with
  | (a,c), (b,d) => match (KayoCmp.kCmp a b) with | .eq => (__kayo_cmp_MPat c d) | o => o
termination_by structural x
end
instance : KayoCmp MPat := ⟨__kayo_cmp_MPat⟩
instance : BEq MPat := ⟨fun x y => __kayo_cmp_MPat x y == .eq⟩
instance : KayoKeyOrd MPat := ⟨fun x y => __kayo_cmp_MPat x y == .lt⟩

end KayoSpec
