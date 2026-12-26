module
public import Spec.TheoryDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
structure Decl_m8anywhere where
  name : String
  args : (List KoreSort)
  result : KoreSort
  attrs : (List KoreApp)
structure Root where
  left : (Option String)
  right : (Option String)
  sort : KoreSort

end KayoSpec
