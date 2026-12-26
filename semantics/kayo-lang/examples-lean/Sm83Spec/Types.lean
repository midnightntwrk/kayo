module
public import KayoPrelude

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.Sm83Spec
structure GroupSm83Regs where
  a : UInt8
  b : UInt8
  pc : UInt16
  deriving Repr, BEq

class HasSm83Regs (S : Type) where
  get : S → GroupSm83Regs
  set : S → GroupSm83Regs → S

structure __KayoHooks where
  __dummy : Unit := ()
  deriving Repr

def __KayoHooks.empty : __KayoHooks := {}


end KayoSpec.Sm83Spec
