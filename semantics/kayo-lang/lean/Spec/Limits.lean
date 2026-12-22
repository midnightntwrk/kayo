module
public import Spec.LimitsDecls
public import Spec.LimitsCmp
public import Spec.LimitsCanon
public import Spec.Types

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
@[expose] def __kayo_fn_call_depth_reason (l : Limits) : String :=
  Id.run ((pure (KayoConcat.kConcat "call-depth-limit:" (toString ((l).call_depth : Int)))) : Id String)
@[expose] def __kayo_fn_machine_fuel_reason (l : Limits) : String :=
  Id.run ((pure (KayoConcat.kConcat "fuel-exhausted:" (toString ((l).machine_steps : Int)))) : Id String)
@[expose] def __kayo_fn_incomplete_code (reason : String) : String :=
  Id.run ((pure (KayoConcat.kConcat "incomplete:" reason)) : Id String)
@[expose] def __kayo_fn_normative_limits : Limits :=
  Id.run ((pure ({ machine_steps := (200000 : Int), call_depth := (512 : Int), call_fuel := (100000 : Int) } : Limits)) : Id Limits)

end KayoSpec
