module
public import EvmSpec.Source34FlagshipMiniEvmDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.EvmSpec
def __kayo_canon_EvmEvent (x : EvmEvent) : String :=
  match x with
  | .Op a0 => "ctor_struct(EvmEvent::Op{" ++ String.intercalate ", " [("cost: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon EvmEvent := ⟨__kayo_canon_EvmEvent⟩
instance : Repr EvmEvent where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_EvmOp (x : EvmOp) : String :=
  match x with
  | .Push a0 => "ctor(EvmOp::Push(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Add => "ctor(EvmOp::Add" ++ String.intercalate ", " [] ++ ")"
  | .Hash => "ctor(EvmOp::Hash" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon EvmOp := ⟨__kayo_canon_EvmOp⟩
instance : Repr EvmOp where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec.EvmSpec
