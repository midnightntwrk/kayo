module
public import Spec.BuiltinsJsonDecls
public import Spec.AstCanon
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
def __kayo_canon_JwOut (x : JwOut) : String :=
  match x with
  | .Val a0 => "ctor(JwOut::Val(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Itself a0 => "ctor(JwOut::Itself(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .NoVal => "ctor(JwOut::NoVal" ++ String.intercalate ", " [] ++ ")"
  | .Unknown => "ctor(JwOut::Unknown" ++ String.intercalate ", " [] ++ ")"
  | .Halt a0 => "ctor(JwOut::Halt(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon JwOut := ⟨__kayo_canon_JwOut⟩
instance : Repr JwOut where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Ruled (x : Ruled) : String :=
  match x with
  | .Value => "ctor(Ruled::Value" ++ String.intercalate ", " [] ++ ")"
  | .Nothing => "ctor(Ruled::Nothing" ++ String.intercalate ", " [] ++ ")"
  | .Silent => "ctor(Ruled::Silent" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon Ruled := ⟨__kayo_canon_Ruled⟩
instance : Repr Ruled where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Scan (x : Scan) : String :=
  match x with
  | .Rest a0 => "ctor(Scan::Rest(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Reject => "ctor(Scan::Reject" ++ String.intercalate ", " [] ++ ")"
  | .Exhausted => "ctor(Scan::Exhausted" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon Scan := ⟨__kayo_canon_Scan⟩
instance : Repr Scan where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
