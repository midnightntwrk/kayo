module
public import Spec.BuiltinsCollDecls
public import Spec.BuiltinsFloatCanon
public import Spec.BuiltinsScalarCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_CollOut (x : CollOut) : String :=
  match x with
  | .Val a0 => "ctor(CollOut::Val(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .NoVal => "ctor(CollOut::NoVal)"
  | .Stuck => "ctor(CollOut::Stuck)"
  | .Halt a0 => "ctor(CollOut::Halt(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon CollOut := ⟨__kayo_canon_CollOut⟩
instance : Repr CollOut where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Seek (x : Seek) : String :=
  match x with
  | .Hit a0 => "ctor(Seek::Hit(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Miss => "ctor(Seek::Miss)"
  | .Unsure => "ctor(Seek::Unsure)"
instance : KayoCanon Seek := ⟨__kayo_canon_Seek⟩
instance : Repr Seek where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
