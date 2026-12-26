module
public import Spec.NormalizeDecls
public import Spec.AstCanon
public import Spec.SignatureCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_AlphaEnv (x : AlphaEnv) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => "struct(AlphaEnv{" ++ String.intercalate ", " [("elems: " ++ (KayoCanon.kCanon a1)), ("next_e: " ++ (KayoCanon.kCanon a4)), ("next_s: " ++ (KayoCanon.kCanon a3)), ("next_v: " ++ (KayoCanon.kCanon a5)), ("sets: " ++ (KayoCanon.kCanon a2)), ("sorts: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon AlphaEnv := ⟨__kayo_canon_AlphaEnv⟩
instance : Repr AlphaEnv where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
