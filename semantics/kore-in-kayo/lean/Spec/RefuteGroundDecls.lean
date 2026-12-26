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
public import Spec.EvalDecls
public import Spec.FamiliesDecls
public import Spec.HookViewsDecls
public import Spec.HooksDecls
public import Spec.LooseDecls
public import Spec.MatchingDecls
public import Spec.MintWidthDecls
public import Spec.NormalizeDecls
public import Spec.OverloadDecls
public import Spec.RefuteDecls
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
structure GkCover where
  sort : KoreSort
  gens : (List KorePattern)
structure GkLaw where
  vars : (List (String × KoreSort))
  body : KorePattern
  least : Bool
  spread : Bool
  source : String
structure GkCx where
  th : Theory
  kb : RfKb
  off : (KayoSet String)
  covers : (List GkCover)
  laws : (List GkLaw)
  seeds : (List KorePattern)
  wits : (List (KorePattern × KorePattern))
  small : (List KoreSort)
  covered : (KayoSet String)
  kin : (List (String × String))
  ways : Bool
  closed : Bool
structure GkSt where
  rules : (List (KorePattern × KorePattern))
  live : (List KorePattern)
  neq : (List (KorePattern × KorePattern))
  held : (List (KorePattern × KorePattern))
  parts : (KayoMap KorePattern (KayoSet KorePattern))
  bad : Bool

end KayoSpec
