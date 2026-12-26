module
public import Spec.MintWidthDecls
public import Spec.BuiltinsIntCmp
public import Spec.HookViewsCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_cmp_Words (x y : Words) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 => match y with | .mk b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp Words := ⟨__kayo_cmp_Words⟩
instance : BEq Words := ⟨fun x y => __kayo_cmp_Words x y == .eq⟩
instance : KayoKeyOrd Words := ⟨fun x y => __kayo_cmp_Words x y == .lt⟩
def __kayo_tag_Spelling : Spelling → Nat
  | .Keep => 0
  | .Respell _ => 1
  | .NoValue => 2
  | .Ticket _ => 3
def __kayo_cmp_Spelling (x y : Spelling) : Ordering :=
  match x with
  | .Keep => match y with | .Keep => Ordering.eq | _ => compare 0 (__kayo_tag_Spelling y)
  | .Respell a0 => match y with | .Respell b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_Spelling y)
  | .NoValue => match y with | .NoValue => Ordering.eq | _ => compare 2 (__kayo_tag_Spelling y)
  | .Ticket a0 => match y with | .Ticket b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_Spelling y)
instance : KayoCmp Spelling := ⟨__kayo_cmp_Spelling⟩
instance : BEq Spelling := ⟨fun x y => __kayo_cmp_Spelling x y == .eq⟩
instance : KayoKeyOrd Spelling := ⟨fun x y => __kayo_cmp_Spelling x y == .lt⟩
def __kayo_cmp_Suffixes (x y : Suffixes) : Ordering :=
  match x with
  | .mk a0 a1 => match y with | .mk b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp Suffixes := ⟨__kayo_cmp_Suffixes⟩
instance : BEq Suffixes := ⟨fun x y => __kayo_cmp_Suffixes x y == .eq⟩
instance : KayoKeyOrd Suffixes := ⟨fun x y => __kayo_cmp_Suffixes x y == .lt⟩

end KayoSpec
