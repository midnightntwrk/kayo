module
public import KayoPrelude
public import IrSpec.CoreAstDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.IrSpec
inductive CoreFlow where
  | Value : CoreVal → CoreFlow
  | Escape : CoreVal → CoreFlow
  | Fault : String → CoreFlow
structure Env where
  locals : (KayoMap Int CoreVal)
  measure : (Option (String × Int))
  depth : Int
structure EvalHookEntry where
  hook_ns : String
  op_name : String
  args : (List CoreVal)
  result : CoreVal
inductive Exit where
  | Fault : String → Exit
  | Return : CoreVal → Exit
structure World where
  constants : (KayoMap String CoreVal)
  functions : (KayoMap String CoreFn)
  hooks : (List EvalHookEntry)
  decls : (List DataDecl)

end KayoSpec.IrSpec
