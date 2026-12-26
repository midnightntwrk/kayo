module
public import Spec.BuiltinsScalarDecls
public import Spec.TheoryCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_Arg (x : Arg) : String :=
  match x with
  | .Read a0 => "ctor(Arg::Read(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Held => "ctor(Arg::Held)"
  | .NoDv => "ctor(Arg::NoDv)"
instance : KayoCanon Arg := ⟨__kayo_canon_Arg⟩
instance : Repr Arg where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_HookResult (x : HookResult) : String :=
  match x with
  | .Value a0 => "ctor(HookResult::Value(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Undefined => "ctor(HookResult::Undefined)"
  | .Held => "ctor(HookResult::Held)"
  | .Past => "ctor(HookResult::Past)"
  | .Unsupported a0 => "ctor(HookResult::Unsupported(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Unimplemented => "ctor(HookResult::Unimplemented)"
instance : KayoCanon HookResult := ⟨__kayo_canon_HookResult⟩
instance : Repr HookResult where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
