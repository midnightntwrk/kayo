module
public import Spec.PrettyDecls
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
inductive AlphaFrame where
  | Visit : KorePattern → AlphaFrame
  | Build : KorePattern → UInt64 → AlphaFrame
  | RestoreElem : String → (Option String) → AlphaFrame
  | RestoreSet : String → (Option String) → AlphaFrame
inductive NormFrame where
  | Visit : KorePattern → NormFrame
  | Build : KorePattern → UInt64 → NormFrame

end KayoSpec
