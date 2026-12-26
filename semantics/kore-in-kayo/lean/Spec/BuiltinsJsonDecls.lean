module
public import Spec.BuiltinsScalarDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
inductive JwOut where
  | Val : KorePattern → JwOut
  | Itself : Bool → JwOut
  | NoVal : JwOut
  | Unknown : JwOut
  | Halt : KoreEnd → JwOut
inductive Ruled where
  | Value : Ruled
  | Nothing : Ruled
  | Silent : Ruled
inductive Scan where
  | Rest : Int → Scan
  | Reject : Scan
  | Exhausted : Scan

end KayoSpec
