module
public import Spec.ConditionalDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
structure Hooked where
  name : String
  key : String
  args : (List KoreSort)
  result : KoreSort
  attrs : (List KoreApp)
structure Text where
  hooked : (List Hooked)
  rules : (List (KorePattern × KorePattern))
  bodies : (List (KorePattern × (List KoreApp)))
  start : KorePattern
  ss : (List KoreSentence)

end KayoSpec
