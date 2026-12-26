module
public import Spec.NormalizeDecls
public import Spec.AstCmp
public import Spec.SignatureCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_cmp_AlphaEnv (x y : AlphaEnv) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => match y with | .mk b0 b1 b2 b3 b4 b5 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (KayoCmp.kCmp a5 b5) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp AlphaEnv := ⟨__kayo_cmp_AlphaEnv⟩
instance : BEq AlphaEnv := ⟨fun x y => __kayo_cmp_AlphaEnv x y == .eq⟩
instance : KayoKeyOrd AlphaEnv := ⟨fun x y => __kayo_cmp_AlphaEnv x y == .lt⟩

end KayoSpec
