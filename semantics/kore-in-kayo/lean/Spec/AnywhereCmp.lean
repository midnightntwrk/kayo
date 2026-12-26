module
public import Spec.AnywhereDecls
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
def __kayo_cmp_Decl_m8anywhere (x y : Decl_m8anywhere) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp Decl_m8anywhere := ⟨__kayo_cmp_Decl_m8anywhere⟩
instance : BEq Decl_m8anywhere := ⟨fun x y => __kayo_cmp_Decl_m8anywhere x y == .eq⟩
instance : KayoKeyOrd Decl_m8anywhere := ⟨fun x y => __kayo_cmp_Decl_m8anywhere x y == .lt⟩
def __kayo_cmp_Root (x y : Root) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp Root := ⟨__kayo_cmp_Root⟩
instance : BEq Root := ⟨fun x y => __kayo_cmp_Root x y == .eq⟩
instance : KayoKeyOrd Root := ⟨fun x y => __kayo_cmp_Root x y == .lt⟩

end KayoSpec
