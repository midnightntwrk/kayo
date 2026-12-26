module
public import KayoPrelude
public import Spec.AstDecls
public import Spec.BuiltinsIntDecls
public import Spec.BuiltinsScalarDecls
public import Spec.HookViewsDecls
public import Spec.MintWidthDecls
public import Spec.NormalizeDecls
public import Spec.OverloadDecls
public import Spec.SignatureDecls
public import Spec.TheoryDecls
public import Spec.ValidateDecls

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
