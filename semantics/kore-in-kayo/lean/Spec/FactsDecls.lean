module
public import Spec.RefuteDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
inductive Fm where
  | True : Fm
  | False : Fm
  | Same : KorePattern → KorePattern → Fm
  | SameId : Int → Int → Fm
  | Free : String → Fm
  | Neg : Fm → Fm
  | All : (List Fm) → Fm
  | Any : (List Fm) → Fm
structure Known where
  eg : EGraph
  props : (KayoMap String Bool)

end KayoSpec
