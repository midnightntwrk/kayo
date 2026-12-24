module
public import KayoPrelude

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
inductive VarintStmt where
  | Decode : String → VarintStmt
  | Prefix : String → VarintStmt
  | Encode : String → VarintStmt
  | Roundtrip : String → VarintStmt
inductive VarintDoc where
  | Doc : (List VarintStmt) → VarintDoc

end KayoSpec
