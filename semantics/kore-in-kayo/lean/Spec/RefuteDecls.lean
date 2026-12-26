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
public import Spec.RefuteHooksDecls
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
structure RfKb where
  funcs : (KayoSet String)
  hooked : (KayoSet String)
  ctor_mark : (KayoSet String)
  stable : (KayoSet String)
  term : (KayoSet String)
  law : (KayoSet String)
  family : (KayoSet String)
  paired : (KayoSet String)
  fattr : (KayoSet String)
  tattr : (KayoSet String)
  fmark : (KayoSet String)
  idem : (KayoSet String)
  wfun : (KayoSet String)
  winj : (KayoSet String)
  ainj : (KayoSet String)
  apart : (KayoSet String)
  owise : (KayoMap String Int)
  ctor_bears : Bool
  inj_bears : Bool
  ovl : Bool
  hsort : (KayoSet String)
  ctor_mode : (Option String)
  inj_on : Bool
  fn_axiom : Bool
  one_value : Bool
  at_least_one : Bool
  several : Bool
  same : (List (KorePattern × (List KorePattern)))
inductive RfEqv where
  | Fixed : (List KorePattern) → RfEqv
  | Unsure : RfEqv
inductive RfFinding where
  | Clash : KorePattern → KorePattern → KorePattern → RfFinding
  | Many : KorePattern → KorePattern → RfFinding
structure RfGd where
  name : String
  params : (List String)
  args : (List KoreSort)
  result : KoreSort
  attrs : (List KoreApp)
inductive RfHit where
  | Applies : (List (Int × KorePattern)) → RfHit
  | Off : RfHit
  | Unknown : RfHit
inductive RfLapse where
  | Lapse : KorePattern → Bool → RfLapse
inductive RfRoute where
  | RfRoute : (List String) → (List String) → RfRoute

end KayoSpec
