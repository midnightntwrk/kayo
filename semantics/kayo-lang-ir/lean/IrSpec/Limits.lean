module
public import IrSpec.Types

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.IrSpec
@[expose] def __kayo_fn_call_depth_limit : Int :=
  (512 : Int)
@[expose] def __kayo_fn_incomplete_call_depth : String :=
  Id.run ((pure (KayoConcat.kConcat "incomplete:call-depth-limit:" (toString ((__kayo_fn_call_depth_limit ) : Int)))) : Id String)
@[expose] def __kayo_fn_call_fuel_limit : Int :=
  (100000 : Int)
@[expose] def __kayo_fn_machine_steps_limit : Int :=
  (200000 : Int)
@[expose] def __kayo_fn_incomplete_fuel_exhausted : String :=
  Id.run ((pure (KayoConcat.kConcat "incomplete:fuel-exhausted:" (toString ((__kayo_fn_machine_steps_limit ) : Int)))) : Id String)

end KayoSpec.IrSpec
