module
public import KayoPrelude
public import Spec.AstDecls
public import Spec.HelpersDecls
public import Spec.TyformsDecls
public import Spec.VerifyDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
inductive MPat where
  | Wild : MPat
  | Ctor : String → (List MPat) → MPat
  | Rec : String → (List (String × MPat)) → MPat

end KayoSpec
