module
public import Spec.BuiltinsScalarDecls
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
def __kayo_canon_Arg (x : Arg) : String :=
  match x with
  | .Read a0 => "ctor(Arg::Read(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Held => "ctor(Arg::Held" ++ String.intercalate ", " [] ++ ")"
  | .NoDv => "ctor(Arg::NoDv" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon Arg := ⟨__kayo_canon_Arg⟩
instance : Repr Arg where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_HookResult (x : HookResult) : String :=
  match x with
  | .Value a0 => "ctor(HookResult::Value(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Undefined => "ctor(HookResult::Undefined" ++ String.intercalate ", " [] ++ ")"
  | .Held => "ctor(HookResult::Held" ++ String.intercalate ", " [] ++ ")"
  | .Past => "ctor(HookResult::Past" ++ String.intercalate ", " [] ++ ")"
  | .Unsupported a0 => "ctor(HookResult::Unsupported(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Unimplemented => "ctor(HookResult::Unimplemented" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon HookResult := ⟨__kayo_canon_HookResult⟩
instance : Repr HookResult where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
