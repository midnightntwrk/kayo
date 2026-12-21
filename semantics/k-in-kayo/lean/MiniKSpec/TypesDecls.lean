module
public import KayoPrelude

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.MiniKSpec
inductive KAst where
  | Rule : KAst → KAst → KAst
  | Add : KAst → KAst → KAst
  | Lit : Int → KAst
  | Var : String → KAst

end KayoSpec.MiniKSpec
