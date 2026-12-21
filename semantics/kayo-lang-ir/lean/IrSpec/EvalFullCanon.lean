module
public import IrSpec.EvalFullDecls
public import IrSpec.CoreAstCanon
public import IrSpec.EvalCoreCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.IrSpec
def __kayo_canon_FireOutcome (x : FireOutcome) : String :=
  match x with
  | .Fired a0 => "ctor(FireOutcome::Fired(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .NotEnabled => "ctor(FireOutcome::NotEnabled" ++ String.intercalate ", " [] ++ ")"
  | .Refused a0 => "ctor(FireOutcome::Refused(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon FireOutcome := ⟨__kayo_canon_FireOutcome⟩
instance : Repr FireOutcome where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_StepValue (x : StepValue) : String :=
  match x with
  | .Done a0 => "ctor(StepValue::Done(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Skip => "ctor(StepValue::Skip" ++ String.intercalate ", " [] ++ ")"
  | .Fail a0 => "ctor(StepValue::Fail(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon StepValue := ⟨__kayo_canon_StepValue⟩
instance : Repr StepValue where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_WhereStep (x : WhereStep) : String :=
  match x with
  | .Matched a0 a1 => "ctor(WhereStep::Matched(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Rollback => "ctor(WhereStep::Rollback" ++ String.intercalate ", " [] ++ ")"
  | .Refused a0 => "ctor(WhereStep::Refused(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon WhereStep := ⟨__kayo_canon_WhereStep⟩
instance : Repr WhereStep where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec.IrSpec
