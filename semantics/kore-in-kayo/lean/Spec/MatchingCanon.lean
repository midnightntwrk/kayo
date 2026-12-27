module
public import Spec.MatchingDecls
public import Spec.BuiltinsRangemapCanon
public import Spec.EgraphCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_Env (x : Env) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(Env{doubt: " ++ (KayoCanon.kCanon a3) ++ ", loose: " ++ (KayoCanon.kCanon a2) ++ ", sorts: " ++ (KayoCanon.kCanon a1) ++ ", terms: " ++ (KayoCanon.kCanon a0) ++ "})"
instance : KayoCanon Env := ⟨__kayo_canon_Env⟩
instance : Repr Env where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Matches (x : Matches) : String :=
  match x with
  | .Envs a0 => "ctor(Matches::Envs(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Maybe => "ctor(Matches::Maybe)"
  | .Unsure => "ctor(Matches::Unsure)"
instance : KayoCanon Matches := ⟨__kayo_canon_Matches⟩
instance : Repr Matches where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
