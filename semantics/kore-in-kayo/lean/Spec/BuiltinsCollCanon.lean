module
public import Spec.BuiltinsCollDecls
public import Spec.AstCanon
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
def __kayo_canon_CollOut (x : CollOut) : String :=
  match x with
  | .Val a0 => "ctor(CollOut::Val(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .NoVal => "ctor(CollOut::NoVal" ++ String.intercalate ", " [] ++ ")"
  | .Stuck => "ctor(CollOut::Stuck" ++ String.intercalate ", " [] ++ ")"
  | .Halt a0 => "ctor(CollOut::Halt(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon CollOut := ⟨__kayo_canon_CollOut⟩
instance : Repr CollOut where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Seek (x : Seek) : String :=
  match x with
  | .Hit a0 => "ctor(Seek::Hit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Miss => "ctor(Seek::Miss" ++ String.intercalate ", " [] ++ ")"
  | .Unsure => "ctor(Seek::Unsure" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon Seek := ⟨__kayo_canon_Seek⟩
instance : Repr Seek where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
