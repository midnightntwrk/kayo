module
public import Spec.HooksDecls
public import Spec.BuiltinsWorldCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_HookOut (x : HookOut) : String :=
  match x with
  | .Value a0 => "ctor(HookOut::Value(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Raw => "ctor(HookOut::Raw)"
  | .Itself => "ctor(HookOut::Itself)"
  | .Undefined => "ctor(HookOut::Undefined)"
  | .Unknown => "ctor(HookOut::Unknown)"
  | .Stop a0 => "ctor(HookOut::Stop(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon HookOut := ⟨__kayo_canon_HookOut⟩
instance : Repr HookOut where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
