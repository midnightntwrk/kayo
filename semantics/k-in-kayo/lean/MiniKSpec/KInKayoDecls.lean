module
public import KayoPrelude
public import MiniKSpec.TypesDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.MiniKSpec
inductive KEvent where
  | Compiled : (kore : String) → KEvent
  | Rewrote : (term : KAst) → KEvent

end KayoSpec.MiniKSpec
