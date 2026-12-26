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
structure EarleyItem where
  prod_id : Int
  dot : Int
  origin : Int
  node : (Option Int)
structure ColState where
  items : (KayoSet (Int × (Int × Int)))
  waiting : (KayoMap Int (List EarleyItem))
  predicted : (KayoSet Int)
  completed : (KayoSet (Int × Int))
inductive NodeKind where
  | TokK : Int → Int → NodeKind
  | SymK : Int → Int → Int → NodeKind
  | InterK : Int → Int → Int → Int → NodeKind
structure SppfState where
  next_id : Int
  kinds : (List NodeKind)
  tok_map : (KayoMap (Int × Int) Int)
  sym_map : (KayoMap (Int × (Int × Int)) Int)
  inter_map : (KayoMap (Int × (Int × (Int × Int))) Int)
  sym_packed : (KayoMap Int (List Packed))
  inter_pairs : (KayoMap Int (List Pair))
structure ColWork where
  col : ColState
  queue : (List EarleyItem)
  next_seeds : (List EarleyItem)
  sppf : SppfState
structure GrammarIndex where
  prods_by_id : (KayoMap Int Prod)
  prods_by_lhs : (KayoMap Int (List Prod))
  nulls : (KayoSet Int)

end KayoSpec.EarleySpec
