module
public import Spec.BuiltinsFloatDecls
public import Spec.BuiltinsScalarDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
inductive CollOut where
  | Val : KorePattern → CollOut
  | NoVal : CollOut
  | Stuck : CollOut
  | Halt : KoreEnd → CollOut
inductive Seek where
  | Hit : KorePattern → Seek
  | Miss : Seek
  | Unsure : Seek

end KayoSpec
