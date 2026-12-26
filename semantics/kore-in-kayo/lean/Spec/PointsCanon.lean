module
public import Spec.PointsDecls
public import Spec.AstCanon
public import Spec.BuiltinsCollCanon
public import Spec.BuiltinsFloatCanon
public import Spec.BuiltinsIntCanon
public import Spec.BuiltinsJsonCanon
public import Spec.BuiltinsRangemapCanon
public import Spec.BuiltinsScalarCanon
public import Spec.BuiltinsWorldCanon
public import Spec.ConditionalCanon
public import Spec.EvalCanon
public import Spec.FactsCanon
public import Spec.HookViewsCanon
public import Spec.HooksCanon
public import Spec.LooseCanon
public import Spec.MatchingCanon
public import Spec.MintWidthCanon
public import Spec.NormalizeCanon
public import Spec.OverloadCanon
public import Spec.RefuteCanon
public import Spec.RefuteHooksCanon
public import Spec.SignatureCanon
public import Spec.TheoryCanon
public import Spec.UnwrittenCanon
public import Spec.ValidateCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_Hooked (x : Hooked) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 => "struct(Hooked{" ++ String.intercalate ", " [("args: " ++ (KayoCanon.kCanon a2)), ("attrs: " ++ (KayoCanon.kCanon a4)), ("key: " ++ (KayoCanon.kCanon a1)), ("name: " ++ (KayoCanon.kCanon a0)), ("result: " ++ (KayoCanon.kCanon a3))] ++ "})"
instance : KayoCanon Hooked := ⟨__kayo_canon_Hooked⟩
instance : Repr Hooked where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Text (x : Text) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 => "struct(Text{" ++ String.intercalate ", " [("bodies: " ++ (KayoCanon.kCanon a2)), ("hooked: " ++ (KayoCanon.kCanon a0)), ("rules: " ++ (KayoCanon.kCanon a1)), ("ss: " ++ (KayoCanon.kCanon a4)), ("start: " ++ (KayoCanon.kCanon a3))] ++ "})"
instance : KayoCanon Text := ⟨__kayo_canon_Text⟩
instance : Repr Text where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
