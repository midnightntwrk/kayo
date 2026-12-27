module
public import Spec.ConditionalDecls
public import Spec.FamiliesDecls
public import Spec.RefuteGroundDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
inductive Diff where
  | Same : Diff
  | NamingOnly : Diff
  | Parts : Diff
  | Unsure : String → Diff
inductive PatKind where
  | HasHook : PatKind
  | WritesInf : PatKind
  | CeilOrLoose : PatKind
  | BoolDv : PatKind
  | AnyLoose : PatKind
  | LooseNonNameless : PatKind
  | CeilLoose : PatKind
  | TokenDv : PatKind
  | MayLackVal : PatKind
  | CastsToIo : PatKind
structure Ready where
  th : Theory
  ss : (List KoreSentence)
  start : KorePattern
structure Prepared where
  base : BaseTheory
  rs : (List KoreReading)
  «given» : (KayoMap String String)
  def_resolved : (KayoMap String String)
  def_ready : (Option Ready)
  def_end : KoreEnd
  rule_lhs_fn : Bool
inductive Probe where
  | Settled : KoreEnd → Probe
  | Refused : Probe
  | Unknown : String → Probe
structure SweepState where
  parts : (List String)
  naming : (List String)
  unsure : (List String)
  witnesses : (List (String × (String × KoreEnd)))
  hook_wits : (List (String × (String × KoreEnd)))
structure Traits where
  steps : Int
  ctors : Bool
  ctor_with_args : Bool
  unvalued_fn : Bool
  uncounted_ctor : Bool
  bare_total : Bool
  injective : Bool
  unwritten_inj : Bool
  non_fn_inj : Bool
  fn_injective : Bool
  fn_with_args : Bool
  inj : Bool
  anywhere : Bool
  ovl : Bool
  ovl_fn_member : Bool
  free_set : Bool
  two_marks : Bool
  odd_prio : Bool
  has_bool : Bool
  has_requires : Bool
  unhooked_fn : Bool
  eqless_fn : Bool
  dvs : Bool
  has_zero : Bool
  token_sort : Bool
  array_on : Bool
  io_sort : Bool
  nonexec_owise : Bool
  kseq : Bool
  off_enum : Bool
  off_ite : Bool
  off_ffi : Bool
  other_coll_dom : Bool
  json_j2s : Bool
  cell_coll : Bool
  ctor_ovl_fn : Bool
  only_fn_unvalued : Bool
  zeros_select : Bool
  valued : (KayoSet String)
  written_inj : (KayoSet String)
  unhooked_fns : (KayoSet String)
  loose_hook : (List String)

end KayoSpec
