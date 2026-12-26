module
public import KayoPrelude
public import Spec.AstDecls
public import Spec.BuiltinsIntDecls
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
inductive Arg where
  | Read : HVal → Arg
  | Held : Arg
  | NoDv : Arg
inductive HookResult where
  | Value : KorePattern → HookResult
  | Undefined : HookResult
  | Held : HookResult
  | Past : HookResult
  | Unsupported : String → HookResult
  | Unimplemented : HookResult

end KayoSpec
