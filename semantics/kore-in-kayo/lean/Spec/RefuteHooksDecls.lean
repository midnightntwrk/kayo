module
public import KayoPrelude
public import Spec.AstDecls
public import Spec.BuiltinsCollDecls
public import Spec.BuiltinsFloatDecls
public import Spec.BuiltinsIntDecls
public import Spec.BuiltinsJsonDecls
public import Spec.BuiltinsRangemapDecls
public import Spec.BuiltinsScalarDecls
public import Spec.BuiltinsWorldDecls
public import Spec.EvalDecls
public import Spec.HookViewsDecls
public import Spec.HooksDecls
public import Spec.LooseDecls
public import Spec.MatchingDecls
public import Spec.MintWidthDecls
public import Spec.NormalizeDecls
public import Spec.OverloadDecls
public import Spec.SignatureDecls
public import Spec.TheoryDecls
public import Spec.UnwrittenDecls
public import Spec.ValidateDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
structure HkDecl where
  name : String
  params : (List String)
  args : (List KoreSort)
  result : KoreSort
  hooked : Bool
  attrs : (List KoreApp)
structure HkFp where
  state : KoreSort
  mid : KoreSort
  list : KoreSort
  num : KoreSort
  flag : (Option KoreSort)
  start : String
  direct : Bool
  sibling : (Option String)
  outer : String
  inner : String
  make : String
  key : String
  elements : (List String)
  sizes : (List String)
  base : (Option String)
  second : (Option String)
  count : String
  literal : String
inductive HkHv where
  | Val : KorePattern → HkHv
  | NoVal : HkHv
  | Unknown : HkHv
structure HkMarks where
  total_fn : (KayoSet String)
  one_value : (KayoSet String)
  claim : (KayoSet String)
  hooked_total : Bool
  apps : (List KorePattern)
inductive HkPaint where
  | HkPaint : (KayoMap String Int) → Bool → Bool → HkPaint

end KayoSpec
