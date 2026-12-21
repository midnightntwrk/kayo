module
public import KayoPrelude
public import IrSpec.CoreAstDecls
public import IrSpec.EvalCoreDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.IrSpec
inductive FireOutcome where
  | Fired : CoreStep → FireOutcome
  | NotEnabled : FireOutcome
  | Refused : String → FireOutcome
inductive StepValue where
  | Done : CoreVal → StepValue
  | Skip : StepValue
  | Fail : String → StepValue
inductive WhereStep where
  | Matched : (KayoMap Int CoreVal) → (Option CoreVal) → WhereStep
  | Rollback : WhereStep
  | Refused : String → WhereStep

end KayoSpec.IrSpec
