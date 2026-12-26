module
public import Spec.LooseDecls
public import Spec.MatchingCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_Walk (x : Walk) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(Walk{conds: " ++ (KayoCanon.kCanon a2) ++ ", env: " ++ (KayoCanon.kCanon a0) ++ ", pairs: " ++ (KayoCanon.kCanon a1) ++ "})"
instance : KayoCanon Walk := ⟨__kayo_canon_Walk⟩
instance : Repr Walk where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
