module
public import Spec.MatchingDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
structure Walk where
  env : Env
  pairs : (List (KorePattern × KorePattern))
  conds : (List KorePattern)

end KayoSpec
