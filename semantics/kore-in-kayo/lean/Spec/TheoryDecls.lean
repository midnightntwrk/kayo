module
public import Spec.OverloadDecls
public import Spec.ValidateDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
inductive AliasDef where
  | Alias : (List String) → (List KorePattern) → KorePattern → AliasDef
inductive Coll where
  | Coll : String → String → String → String → Coll
structure BaseTheory where
  nmods : (List KoreModule)
  root : String
  written : (List KoreSentence)
  sig : Sig
  raw_start : KorePattern
  start : KorePattern
  has_mint : Bool
  respelt0 : (List KoreSentence)
  aliases0 : (KayoMap String AliasDef)
  closed_al0 : (KayoMap String AliasDef)
  pre_unmet0 : (List KoreSentence)
  units0 : (KayoMap String String)
  low_units0 : (KayoMap String String)
  unit_read0 : Bool
  hooks0 : (KayoMap String String)
  sort_hooks0 : (KayoMap String String)
  colls0 : (KayoMap String Coll)
  coll_syms0 : (KayoMap String Coll)
  jw0 : JwView
  range_decls0 : (List KoreSentence)
  subsorts0 : (List (KoreSort × KoreSort))
  float_on0 : Bool
  jw_on0 : Bool
  range_on0 : Bool
  make_on0 : Bool
  partial_on0 : Bool
  cast0 : (Option String)
  marks_part0 : Bool
inductive Prio where
  | Known : Int → Prio
  | Unknown : String → Prio
inductive Eqn where
  | Eqn : Prio → KorePattern → (List KorePattern) → KorePattern → (List KorePattern) → Eqn
inductive Rule where
  | Rule : Prio → KorePattern → (List KorePattern) → KorePattern → (List KorePattern) → Bool → Rule
structure Theory where
  syms : (KayoMap String SymInfo)
  funcs : (KayoSet String)
  hooks : (KayoMap String String)
  sort_hooks : (KayoMap String String)
  colls : (KayoMap String Coll)
  coll_syms : (KayoMap String Coll)
  apart : (KayoSet String)
  injective : (KayoSet String)
  inj_marks : (List String)
  fn_marks : (List String)
  cast_scope : (KayoSet String)
  law_heads : (KayoSet String)
  manifold : (KayoSet String)
  comm_heads : (KayoSet String)
  uncounted_terms : (KayoSet String)
  uncounted : (KayoMap String Int)
  shape_clash : Bool
  units : (KayoMap String String)
  low_units : (KayoMap String String)
  unit_void : (List String)
  unit_read : Bool
  unit_ctors : (List String)
  law_bound : Bool
  idems : (KayoSet String)
  ctors : (KayoSet String)
  total : (KayoSet String)
  subsorts : (List (KoreSort × KoreSort))
  rules : (List Rule)
  eqns : (KayoMap String (List Eqn))
  readings : (KayoMap String String)
  explicit : Bool
  claimed : (KayoSet String)
  facts : (List KorePattern)
  sentences : (List KoreSentence)
  aside : (List KorePattern)
  words : Words
  jw : JwView
  range_decls : (List KoreSentence)
  float_on : Bool
  open_literals : (KayoSet String)
  jw_on : Bool
  range_on : Bool
  make_on : Bool
  partial_on : Bool
  equated : (KayoSet String)
  equated_on : Bool
  equated_ctors : (KayoSet String)
  ctor_equated : Bool
  plain_terms : (KayoSet String)
  cast : (Option String)
  ovl : Overloads
  stop : (Option KoreEnd)
  weighed : Bool
  anywhere : Anywhere
  assumed : (List KorePattern)
  residuals : (List KorePattern)
  loose : Bool
inductive Built where
  | Ready : Theory → (List KoreSentence) → Built
  | Stop : KoreEnd → Built
inductive Collected where
  | Collected : (List Rule) → (KayoMap String (List Eqn)) → Bool → (List String) → (List KoreSentence) → (List KorePattern) → Collected
structure Reader where
  sig : Sig
  funcs : (KayoSet String)
  ctors : (KayoSet String)
  hooks : (KayoMap String String)
  injections : (List String)
  resolved : (KayoMap String String)
  start : KorePattern
  live : (List KorePattern)
  steps : (List (KorePattern × KorePattern))
  valued : (KayoSet String)
  bare_consts : (KayoSet String)
  imp_eqns : (KayoSet String)
  singletons : (KayoMap KoreSort KorePattern)
inductive Shape where
  | RuleShape : Rule → Shape
  | EqnShape : String → Eqn → Shape
  | Known : String → Shape
  | Contradiction : Shape
  | Unread : String → Shape

end KayoSpec
