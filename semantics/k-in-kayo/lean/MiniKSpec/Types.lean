module
public import MiniKSpec.TypesCmp
public import MiniKSpec.TypesCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.MiniKSpec
structure GroupKCompilerState where
  src_rules : (List (List String))
  kore_out : (List String)
  parsed_rules : (List KAst)
  deriving Repr, BEq

class HasKCompilerState (S : Type) where
  get : S → GroupKCompilerState
  set : S → GroupKCompilerState → S

structure __KayoHooks where
  __dummy : Unit := ()
  deriving Repr

def __KayoHooks.empty : __KayoHooks := {}


end KayoSpec.MiniKSpec
