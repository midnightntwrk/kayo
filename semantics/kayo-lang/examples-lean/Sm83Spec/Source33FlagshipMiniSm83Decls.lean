module
public import KayoPrelude

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.Sm83Spec
inductive CpuEvent where
  | Tick : (cycles : UInt64) → CpuEvent
inductive Op where
  | Nop : Op
  | Ld : (dst : UInt8) → (src : UInt8) → Op
  | Add : (src : UInt8) → Op

end KayoSpec.Sm83Spec
