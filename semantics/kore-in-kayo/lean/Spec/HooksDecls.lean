module
public import KayoPrelude
public import Spec.AstDecls
public import Spec.BuiltinsCollDecls
public import Spec.BuiltinsFloatDecls
public import Spec.BuiltinsIntDecls
public import Spec.BuiltinsJsonDecls
public import Spec.BuiltinsRangemapDecls
public import Spec.BuiltinsScalarDecls
public import Spec.BuiltinsWorldDecls
public import Spec.HookViewsDecls
public import Spec.MatchingDecls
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
inductive HookOut where
  | Value : KorePattern → HookOut
  | Raw : HookOut
  | Itself : HookOut
  | Undefined : HookOut
  | Unknown : HookOut
  | Stop : KoreEnd → HookOut

end KayoSpec
