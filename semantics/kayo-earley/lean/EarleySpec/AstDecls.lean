module
public import KayoPrelude

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.EarleySpec
inductive ParseTree where
  | Leaf : Int → Int → ParseTree
  | Node : Int → Int → Int → (List ParseTree) → ParseTree
inductive SymKind where
  | Term : Int → SymKind
  | NonTerm : Int → SymKind
structure Prod where
  id : Int
  lhs : Int
  rhs : (List SymKind)
  assoc : Int
  prefer : Bool
  avoid : Bool
  bracket : Bool
  cost : Int
structure Packed where
  prod_id : Int
  split : Int
  left : (Option Int)
  right : (Option Int)
structure Pair where
  split : Int
  left : Int
  right : Int
inductive ForestNode where
  | Tok : Int → Int → ForestNode
  | Sym : Int → Int → Int → (List Packed) → ForestNode
  | Inter : Int → Int → Int → Int → (List Pair) → ForestNode
inductive DisambigResult where
  | Unique : ParseTree → DisambigResult
  | Ambiguous : Int → DisambigResult
  | NoParse : Int → DisambigResult
inductive ProdAttr where
  | Left : ProdAttr
  | Right : ProdAttr
  | NonAssoc : ProdAttr
  | Prefer : ProdAttr
  | Avoid : ProdAttr
  | Bracket : ProdAttr
  | Cost : String → ProdAttr
inductive SymSpec where
  | Term : String → SymSpec
  | NonTerm : String → SymSpec
inductive RhsSpec where
  | Eps : RhsSpec
  | Syms : (List SymSpec) → RhsSpec
inductive EarleyStmt where
  | Start : String → EarleyStmt
  | ProdDecl : String → String → RhsSpec → (List ProdAttr) → EarleyStmt
  | Prio : String → String → EarleyStmt
  | LeftRej : String → String → EarleyStmt
  | RightRej : String → String → EarleyStmt
  | Nullable : EarleyStmt
  | Parse : (List String) → EarleyStmt
  | Sppf : (List String) → EarleyStmt
inductive EarleyDoc where
  | Doc : (List EarleyStmt) → EarleyDoc
structure Grammar where
  start : Int
  prods : (List Prod)
  prio_reject : (List (Int × Int))
  left_reject : (List (Int × Int))
  right_reject : (List (Int × Int))
structure ParseForest where
  nodes : (List ForestNode)
  root : (Option Int)
  farthest_col : Int
structure Token where
  kind : Int
  text : String
  start : Int
  «end» : Int

end KayoSpec.EarleySpec
