module
public import Spec.PrettyDecls
public import Spec.AstCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_tag_PrintItem : PrintItem → Nat
  | .Text _ => 0
  | .Pat _ => 1
def __kayo_cmp_PrintItem (x y : PrintItem) : Ordering :=
  match x with
  | .Text a0 => match y with | .Text b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_PrintItem y)
  | .Pat a0 => match y with | .Pat b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_PrintItem y)
instance : KayoCmp PrintItem := ⟨__kayo_cmp_PrintItem⟩
instance : BEq PrintItem := ⟨fun x y => __kayo_cmp_PrintItem x y == .eq⟩
instance : KayoKeyOrd PrintItem := ⟨fun x y => __kayo_cmp_PrintItem x y == .lt⟩

end KayoSpec
