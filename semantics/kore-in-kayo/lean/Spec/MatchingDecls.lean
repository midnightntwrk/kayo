module
public import Spec.BuiltinsRangemapDecls
public import Spec.EgraphDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
structure Env where
  terms : (KayoMap String KorePattern)
  sorts : (KayoMap String KoreSort)
  loose : (List String)
  doubt : Bool
inductive Matches where
  | Envs : (List Env) → Matches
  | Maybe : Matches
  | Unsure : Matches

end KayoSpec
