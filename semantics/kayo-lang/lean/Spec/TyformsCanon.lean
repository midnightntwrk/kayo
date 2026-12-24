module
public import Spec.TyformsDecls
public import Spec.AstCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_NatForm_m7tyforms (x : NatForm_m7tyforms) : String :=
  match x with
  | .mk a0 a1 => "struct(NatForm_m7tyforms{" ++ String.intercalate ", " [("constant: " ++ (KayoCanon.kCanon a0)), ("terms: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon NatForm_m7tyforms := ⟨__kayo_canon_NatForm_m7tyforms⟩
instance : Repr NatForm_m7tyforms where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_StateSet (x : StateSet) : String :=
  match x with
  | .mk a0 => "struct(StateSet{" ++ String.intercalate ", " [("names: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon StateSet := ⟨__kayo_canon_StateSet⟩
instance : Repr StateSet where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
