module
public import KayoPrelude

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.RegexSpec
inductive Re where
  | Empty : Re
  | Eps : Re
  | Byte : UInt8 → Re
  | Class : Bool → (List (UInt8 × UInt8)) → Re
  | Utf8Mb : Re
  | Utf8MbExcept : (List (List UInt8)) → Re
  | Utf8Ws : Bool → Re
  | Utf8Tail : UInt8 → UInt8 → UInt8 → Re
  | Utf8TailExcept : UInt8 → UInt8 → UInt8 → (List (List UInt8)) → Re
  | StartAnchor : Re
  | EndAnchor : Re
  | WordBoundary : Bool → Re
  | Seq : Re → Re → Re
  | Alt : Re → Re → Re
  | Star : Re → Re
  | Plus : Re → Re
  | Rep : Re → UInt64 → (Option UInt64) → Re
inductive RegexStmt where
  | Check : String → String → RegexStmt
  | Prefix : String → String → RegexStmt
  | Valid : String → RegexStmt
  | Exact : String → String → RegexStmt
inductive RegexDoc where
  | Doc : (List RegexStmt) → RegexDoc

end KayoSpec.RegexSpec
