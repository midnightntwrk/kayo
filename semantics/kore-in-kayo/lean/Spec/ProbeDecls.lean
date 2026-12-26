module
public import KayoPrelude
public import Spec.AnywhereDecls
public import Spec.AstDecls
public import Spec.BuiltinsCollDecls
public import Spec.BuiltinsFloatDecls
public import Spec.BuiltinsIntDecls
public import Spec.BuiltinsJsonDecls
public import Spec.BuiltinsRangemapDecls
public import Spec.BuiltinsScalarDecls
public import Spec.BuiltinsWorldDecls
public import Spec.ConditionalDecls
public import Spec.EvalDecls
public import Spec.FactsDecls
public import Spec.FamiliesDecls
public import Spec.HookViewsDecls
public import Spec.HooksDecls
public import Spec.LooseDecls
public import Spec.MatchingDecls
public import Spec.MintWidthDecls
public import Spec.NormalizeDecls
public import Spec.OverloadDecls
public import Spec.PointsDecls
public import Spec.RefuteDecls
public import Spec.RefuteGroundDecls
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
structure Ask where
  nmods : (List KoreModule)
  root : String
  rs : (List KoreReading)
  start : KorePattern
  base : KoreEnd
structure Loose where
  calls : (List String)
  marked : (List String)
  plain : (List String)
structure Named where
  keys : (List String)
  ids : (List String)
  valued : (List String)
  none : (List String)
  blocks : Bool
  unsure : Bool
  free : Bool
  «open» : Bool
inductive Point where
  | Point : String → String → (List String) → Bool → Point
inductive Probe where
  | Settled : KoreEnd → Probe
  | Refused : Probe
  | Unknown : Probe
structure Seen where
  parts : (List String)
  «open» : (List String)
structure Traits where
  ctors : Bool
  unvalued : (List String)
  lone_functional : Bool
  bare_total : (List String)
  covers : (List String)
  injective : Bool
  two : Bool
  odd : Bool
  steps : Int
  dvs : Bool
  zeros : Bool
  loose_hook : (List String)
  valued : (KayoSet String)

end KayoSpec
