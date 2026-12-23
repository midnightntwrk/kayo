module
public import Spec.LimitsDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_Limits (x : Limits) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(Limits{" ++ String.intercalate ", " [("call_depth: " ++ (KayoCanon.kCanon a1)), ("call_fuel: " ++ (KayoCanon.kCanon a2)), ("machine_steps: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon Limits := ⟨__kayo_canon_Limits⟩
instance : Repr Limits where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
