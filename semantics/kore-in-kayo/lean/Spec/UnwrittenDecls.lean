module
public import Spec.BuiltinsCollDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
structure Lone where
  sort : KoreSort
  ids : (List String)

end KayoSpec
