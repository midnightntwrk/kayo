module
public import Spec.AnywhereDecls
public import Spec.AstCanon
public import Spec.BuiltinsIntCanon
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
def __kayo_canon_Decl_m8anywhere (x : Decl_m8anywhere) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(Decl_m8anywhere{" ++ String.intercalate ", " [("args: " ++ (KayoCanon.kCanon a1)), ("attrs: " ++ (KayoCanon.kCanon a3)), ("name: " ++ (KayoCanon.kCanon a0)), ("result: " ++ (KayoCanon.kCanon a2))] ++ "})"
instance : KayoCanon Decl_m8anywhere := ⟨__kayo_canon_Decl_m8anywhere⟩
instance : Repr Decl_m8anywhere where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Root (x : Root) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(Root{" ++ String.intercalate ", " [("left: " ++ (KayoCanon.kCanon a0)), ("right: " ++ (KayoCanon.kCanon a1)), ("sort: " ++ (KayoCanon.kCanon a2))] ++ "})"
instance : KayoCanon Root := ⟨__kayo_canon_Root⟩
instance : Repr Root where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
