module
public import Spec.CheckDecls
public import IrSpec.CoreAstDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.IrSpec
open KayoSpec.RegexSpec
structure LowerCtx where
  vars : (KayoMap String Int)
  next_id : Int
  consts : (KayoSet String)
  env : CheckEnv
  expected : (Option KType)
structure PatScope where
  outer : LowerCtx
  binders : (KayoMap String Int)
  seed : (KayoMap String Int)

end KayoSpec
