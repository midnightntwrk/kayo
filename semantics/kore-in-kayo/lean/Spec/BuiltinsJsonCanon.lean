module
public import Spec.BuiltinsJsonDecls
public import Spec.BuiltinsScalarCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_JwOut (x : JwOut) : String :=
  match x with
  | .Val a0 => "ctor(JwOut::Val(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Itself a0 => "ctor(JwOut::Itself(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .NoVal => "ctor(JwOut::NoVal)"
  | .Unknown => "ctor(JwOut::Unknown)"
  | .Halt a0 => "ctor(JwOut::Halt(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon JwOut := ⟨__kayo_canon_JwOut⟩
instance : Repr JwOut where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Ruled (x : Ruled) : String :=
  match x with
  | .Value => "ctor(Ruled::Value)"
  | .Nothing => "ctor(Ruled::Nothing)"
  | .Silent => "ctor(Ruled::Silent)"
instance : KayoCanon Ruled := ⟨__kayo_canon_Ruled⟩
instance : Repr Ruled where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Scan (x : Scan) : String :=
  match x with
  | .Rest a0 => "ctor(Scan::Rest(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Reject => "ctor(Scan::Reject)"
  | .Exhausted => "ctor(Scan::Exhausted)"
instance : KayoCanon Scan := ⟨__kayo_canon_Scan⟩
instance : Repr Scan where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
