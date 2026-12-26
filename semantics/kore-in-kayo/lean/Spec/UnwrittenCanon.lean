module
public import Spec.UnwrittenDecls
public import Spec.AstCanon
public import Spec.BuiltinsCollCanon
public import Spec.BuiltinsFloatCanon
public import Spec.BuiltinsIntCanon
public import Spec.BuiltinsScalarCanon
public import Spec.HookViewsCanon
public import Spec.MintWidthCanon
public import Spec.NormalizeCanon
public import Spec.OverloadCanon
public import Spec.SignatureCanon
public import Spec.TheoryCanon
public import Spec.ValidateCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_Lone (x : Lone) : String :=
  match x with
  | .mk a0 a1 => "struct(Lone{" ++ String.intercalate ", " [("ids: " ++ (KayoCanon.kCanon a1)), ("sort: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon Lone := ⟨__kayo_canon_Lone⟩
instance : Repr Lone where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
