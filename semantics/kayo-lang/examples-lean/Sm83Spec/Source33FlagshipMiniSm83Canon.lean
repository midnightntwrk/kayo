module
public import Sm83Spec.Source33FlagshipMiniSm83Decls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.Sm83Spec
def __kayo_canon_CpuEvent (x : CpuEvent) : String :=
  match x with
  | .Tick a0 => "ctor_struct(CpuEvent::Tick{" ++ String.intercalate ", " [("cycles: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon CpuEvent := ⟨__kayo_canon_CpuEvent⟩
instance : Repr CpuEvent where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Op (x : Op) : String :=
  match x with
  | .Nop => "ctor(Op::Nop" ++ String.intercalate ", " [] ++ ")"
  | .Ld a0 a1 => "ctor_struct(Op::Ld{" ++ String.intercalate ", " [("dst: " ++ (KayoCanon.kCanon a0)), ("src: " ++ (KayoCanon.kCanon a1))] ++ "})"
  | .Add a0 => "ctor_struct(Op::Add{" ++ String.intercalate ", " [("src: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon Op := ⟨__kayo_canon_Op⟩
instance : Repr Op where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec.Sm83Spec
