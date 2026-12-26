module
public import KayoPrelude
public import EarleySpec.AstDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.EarleySpec
structure AltEval where
  pref : Int
  cost : Int
  count : Int
  tree : ParseTree
structure NodeEval where
  count : Int
  tree : (Option ParseTree)
  best_cost : Int
  blocked : (List Int)
structure ChildrenAcc where
  alive : Bool
  count : Int
  cost : Int
  trees : (List ParseTree)
  blocked : (List Int)
  memo : (KayoMap (Int × (Int × Int)) NodeEval)
structure DisambigCtx where
  nodes : (List ForestNode)
  prods_by_id : (KayoMap Int Prod)
  prio_set : (KayoSet (Int × Int))
  left_set : (KayoSet (Int × Int))
  right_set : (KayoSet (Int × Int))
structure PackedLoopAcc where
  alts : (List AltEval)
  blocked : (List Int)
  memo : (KayoMap (Int × (Int × Int)) NodeEval)

end KayoSpec.EarleySpec
