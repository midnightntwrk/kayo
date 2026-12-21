module
public import KayoPrelude

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.EvmSpec
inductive EvmEvent where
  | Op : (cost : UInt64) → EvmEvent
inductive EvmOp where
  | Push : UInt64 → EvmOp
  | Add : EvmOp
  | Hash : EvmOp

end KayoSpec.EvmSpec
