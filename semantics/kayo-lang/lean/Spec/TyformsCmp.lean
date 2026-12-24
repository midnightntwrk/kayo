module
public import Spec.TyformsDecls
public import Spec.AstCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_cmp_NatForm_m7tyforms (x y : NatForm_m7tyforms) : Ordering :=
  match x with
  | .mk a0 a1 => match y with | .mk b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp NatForm_m7tyforms := ⟨__kayo_cmp_NatForm_m7tyforms⟩
instance : BEq NatForm_m7tyforms := ⟨fun x y => __kayo_cmp_NatForm_m7tyforms x y == .eq⟩
instance : KayoKeyOrd NatForm_m7tyforms := ⟨fun x y => __kayo_cmp_NatForm_m7tyforms x y == .lt⟩
def __kayo_cmp_StateSet (x y : StateSet) : Ordering :=
  match x with
  | .mk a0 => match y with | .mk b0 => (KayoCmp.kCmp a0 b0)
instance : KayoCmp StateSet := ⟨__kayo_cmp_StateSet⟩
instance : BEq StateSet := ⟨fun x y => __kayo_cmp_StateSet x y == .eq⟩
instance : KayoKeyOrd StateSet := ⟨fun x y => __kayo_cmp_StateSet x y == .lt⟩

end KayoSpec
