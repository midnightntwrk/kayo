module
public import Spec.FactsDecls
public import Spec.AstCmp
public import Spec.BuiltinsCollCmp
public import Spec.BuiltinsFloatCmp
public import Spec.BuiltinsIntCmp
public import Spec.BuiltinsJsonCmp
public import Spec.BuiltinsRangemapCmp
public import Spec.BuiltinsScalarCmp
public import Spec.BuiltinsWorldCmp
public import Spec.EvalCmp
public import Spec.HookViewsCmp
public import Spec.HooksCmp
public import Spec.LooseCmp
public import Spec.MatchingCmp
public import Spec.MintWidthCmp
public import Spec.NormalizeCmp
public import Spec.OverloadCmp
public import Spec.RefuteCmp
public import Spec.RefuteHooksCmp
public import Spec.SignatureCmp
public import Spec.TheoryCmp
public import Spec.UnwrittenCmp
public import Spec.ValidateCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_cmp_Classes (x y : Classes) : Ordering :=
  match x with
  | .mk a0 a1 => match y with | .mk b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp Classes := ⟨__kayo_cmp_Classes⟩
instance : BEq Classes := ⟨fun x y => __kayo_cmp_Classes x y == .eq⟩
instance : KayoKeyOrd Classes := ⟨fun x y => __kayo_cmp_Classes x y == .lt⟩
def __kayo_tag_Fm : Fm → Nat
  | .True => 0
  | .False => 1
  | .Same _ _ _ _ => 2
  | .Free _ => 3
  | .Neg _ => 4
  | .All _ => 5
  | .Any _ => 6
mutual
def __kayo_cmp_Fm (x y : Fm) : Ordering :=
  match x with
  | .True => match y with | .True => Ordering.eq | _ => compare 0 (__kayo_tag_Fm y)
  | .False => match y with | .False => Ordering.eq | _ => compare 1 (__kayo_tag_Fm y)
  | .Same a0 a1 a2 a3 => match y with | .Same b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 2 (__kayo_tag_Fm y)
  | .Free a0 => match y with | .Free b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_Fm y)
  | .Neg a0 => match y with | .Neg b0 => (__kayo_cmp_Fm a0 b0) | _ => compare 4 (__kayo_tag_Fm y)
  | .All a0 => match y with | .All b0 => (__kayo_cmp_Fm_nested0 a0 b0) | _ => compare 5 (__kayo_tag_Fm y)
  | .Any a0 => match y with | .Any b0 => (__kayo_cmp_Fm_nested0 a0 b0) | _ => compare 6 (__kayo_tag_Fm y)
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
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp Known := ⟨__kayo_cmp_Known⟩
instance : BEq Known := ⟨fun x y => __kayo_cmp_Known x y == .eq⟩
instance : KayoKeyOrd Known := ⟨fun x y => __kayo_cmp_Known x y == .lt⟩
def __kayo_cmp_Node (x y : Node) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => match y with | .mk b0 b1 b2 b3 b4 b5 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (KayoCmp.kCmp a5 b5) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp Node := ⟨__kayo_cmp_Node⟩
instance : BEq Node := ⟨fun x y => __kayo_cmp_Node x y == .eq⟩
instance : KayoKeyOrd Node := ⟨fun x y => __kayo_cmp_Node x y == .lt⟩
def __kayo_cmp_Pass (x y : Pass) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp Pass := ⟨__kayo_cmp_Pass⟩
instance : BEq Pass := ⟨fun x y => __kayo_cmp_Pass x y == .eq⟩
instance : KayoKeyOrd Pass := ⟨fun x y => __kayo_cmp_Pass x y == .lt⟩

end KayoSpec
