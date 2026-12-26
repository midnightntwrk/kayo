module
public import Spec.BuiltinsWorldDecls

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
