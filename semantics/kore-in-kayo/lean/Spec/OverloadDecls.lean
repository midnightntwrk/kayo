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
structure Anywhere where
  apart : (List String)
  fixed : (KayoSet String)
structure Inverse where
  lower : KoreSort
  upper : KoreSort
  factor : Int
  generated : Bool
structure Overloads where
  on : Bool
  named : (KayoSet String)
  members : (KayoSet String)
  links : (KayoSet String)
  parents : (KayoMap String (List String))
  closed : (KayoSet String)
  «open» : (KayoSet String)
  clean : (KayoSet String)
  lawful : (KayoSet String)
  commuting : (KayoSet String)
  fn_heads : (KayoSet String)
  inverse : (KayoMap String Inverse)
  marked : (KayoSet String)
inductive Link where
  | Family : String → String → Link
  | Function : String → String → Link
  | Unlinked : Link

end KayoSpec
