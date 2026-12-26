module
public import Spec.LooseDecls
public import Spec.MatchingCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_cmp_Walk (x y : Walk) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp Walk := ⟨__kayo_cmp_Walk⟩
instance : BEq Walk := ⟨fun x y => __kayo_cmp_Walk x y == .eq⟩
instance : KayoKeyOrd Walk := ⟨fun x y => __kayo_cmp_Walk x y == .lt⟩

end KayoSpec
