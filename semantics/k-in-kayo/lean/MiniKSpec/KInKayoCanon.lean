module
public import MiniKSpec.KInKayoDecls
public import MiniKSpec.TypesCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.MiniKSpec
def __kayo_canon_KEvent (x : KEvent) : String :=
  match x with
  | .Compiled a0 => "ctor_struct(KEvent::Compiled{" ++ String.intercalate ", " [("kore: " ++ (KayoCanon.kCanon a0))] ++ "})"
  | .Rewrote a0 => "ctor_struct(KEvent::Rewrote{" ++ String.intercalate ", " [("term: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon KEvent := ⟨__kayo_canon_KEvent⟩
instance : Repr KEvent where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec.MiniKSpec
