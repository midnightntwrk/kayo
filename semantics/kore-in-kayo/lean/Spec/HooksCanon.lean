module
public import Spec.HooksDecls
public import Spec.AstCanon
public import Spec.BuiltinsCollCanon
public import Spec.BuiltinsFloatCanon
public import Spec.BuiltinsIntCanon
public import Spec.BuiltinsJsonCanon
public import Spec.BuiltinsRangemapCanon
public import Spec.BuiltinsScalarCanon
public import Spec.BuiltinsWorldCanon
public import Spec.HookViewsCanon
public import Spec.MatchingCanon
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
def __kayo_canon_HookOut (x : HookOut) : String :=
  match x with
  | .Value a0 => "ctor(HookOut::Value(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Raw => "ctor(HookOut::Raw" ++ String.intercalate ", " [] ++ ")"
  | .Itself => "ctor(HookOut::Itself" ++ String.intercalate ", " [] ++ ")"
  | .Undefined => "ctor(HookOut::Undefined" ++ String.intercalate ", " [] ++ ")"
  | .Unknown => "ctor(HookOut::Unknown" ++ String.intercalate ", " [] ++ ")"
  | .Stop a0 => "ctor(HookOut::Stop(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon HookOut := ⟨__kayo_canon_HookOut⟩
instance : Repr HookOut where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
