module
public import Spec.ValidateDecls
public import Spec.MintWidthCmp
public import Spec.NormalizeCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_cmp_Admitted (x y : Admitted) : Ordering :=
  match x with
  | .Admitted a0 a1 a2 => match y with | .Admitted b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp Admitted := ⟨__kayo_cmp_Admitted⟩
instance : BEq Admitted := ⟨fun x y => __kayo_cmp_Admitted x y == .eq⟩
instance : KayoKeyOrd Admitted := ⟨fun x y => __kayo_cmp_Admitted x y == .lt⟩
def __kayo_tag_InferFrame : InferFrame → Nat
  | .Visit _ _ => 0
  | .Build _ _ _ => 1
def __kayo_cmp_InferFrame (x y : InferFrame) : Ordering :=
  match x with
  | .Visit a0 a1 => match y with | .Visit b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 0 (__kayo_tag_InferFrame y)
  | .Build a0 a1 a2 => match y with | .Build b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 1 (__kayo_tag_InferFrame y)
instance : KayoCmp InferFrame := ⟨__kayo_cmp_InferFrame⟩
instance : BEq InferFrame := ⟨fun x y => __kayo_cmp_InferFrame x y == .eq⟩
instance : KayoKeyOrd InferFrame := ⟨fun x y => __kayo_cmp_InferFrame x y == .lt⟩
def __kayo_tag_P1Outcome : P1Outcome → Nat
  | .Accept _ => 0
  | .Refuse _ => 1
  | .Unsupported _ => 2
def __kayo_cmp_P1Outcome (x y : P1Outcome) : Ordering :=
  match x with
  | .Accept a0 => match y with | .Accept b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_P1Outcome y)
  | .Refuse a0 => match y with | .Refuse b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_P1Outcome y)
  | .Unsupported a0 => match y with | .Unsupported b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_P1Outcome y)
instance : KayoCmp P1Outcome := ⟨__kayo_cmp_P1Outcome⟩
instance : BEq P1Outcome := ⟨fun x y => __kayo_cmp_P1Outcome x y == .eq⟩
instance : KayoKeyOrd P1Outcome := ⟨fun x y => __kayo_cmp_P1Outcome x y == .lt⟩
def __kayo_tag_PSort : PSort → Nat
  | .Invalid => 0
  | .Unknown => 1
  | .Known _ => 2
def __kayo_cmp_PSort (x y : PSort) : Ordering :=
  match x with
  | .Invalid => match y with | .Invalid => Ordering.eq | _ => compare 0 (__kayo_tag_PSort y)
  | .Unknown => match y with | .Unknown => Ordering.eq | _ => compare 1 (__kayo_tag_PSort y)
  | .Known a0 => match y with | .Known b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_PSort y)
instance : KayoCmp PSort := ⟨__kayo_cmp_PSort⟩
instance : BEq PSort := ⟨fun x y => __kayo_cmp_PSort x y == .eq⟩
instance : KayoKeyOrd PSort := ⟨fun x y => __kayo_cmp_PSort x y == .lt⟩

end KayoSpec
