module
public import KayoPrelude
public import EarleySpec.AstDecls
public import EarleySpec.DisambigDecls
public import EarleySpec.EarleyDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.EarleySpec
structure AttrAcc where
  assoc : Int
  prefer : Bool
  avoid : Bool
  bracket : Bool
  cost : Int
structure CaseState where
  has_start : Bool
  start : Int
  prods : (List Prod)
  prod_ids : (KayoSet Int)
  prio_reject : (List (Int × Int))
  left_reject : (List (Int × Int))
  right_reject : (List (Int × Int))
  out : String

end KayoSpec.EarleySpec
