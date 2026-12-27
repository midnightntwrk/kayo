module
public import Spec.PrettyDecls
public import Spec.AstCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_PrintItem (x : PrintItem) : String :=
  match x with
  | .Text a0 => "ctor(PrintItem::Text(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Pat a0 => "ctor(PrintItem::Pat(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon PrintItem := ⟨__kayo_canon_PrintItem⟩
instance : Repr PrintItem where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
