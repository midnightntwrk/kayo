module
public import KayoPrelude
public import Spec.AstDecls
public import Spec.SignatureDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
structure AlphaEnv where
  sorts : (KayoMap String String)
  elems : (KayoMap String String)
  sets : (KayoMap String String)
  next_s : Int
  next_e : Int
  next_v : Int

end KayoSpec
