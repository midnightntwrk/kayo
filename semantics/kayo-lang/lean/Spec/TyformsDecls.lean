module
public import KayoPrelude
public import Spec.AstDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
structure NatForm_m7tyforms where
  constant : Int
  terms : (List (String × Int))
structure StateSet where
  names : (List String)

end KayoSpec
