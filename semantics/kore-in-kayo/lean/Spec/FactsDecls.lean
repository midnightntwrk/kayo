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
structure Classes where
  reps : (KayoMap String String)
  clash : Bool
inductive Fm where
  | True : Fm
  | False : Fm
  | Same : String → String → KorePattern → KorePattern → Fm
  | Free : String → Fm
  | Neg : Fm → Fm
  | All : (List Fm) → Fm
  | Any : (List Fm) → Fm
structure Known where
  reps : (KayoMap String String)
  joined : Bool
  apart : (List (String × String))
  props : (KayoMap String Bool)
structure Node where
  key : String
  head : String
  args : (List String)
  pat : KorePattern
  one : Bool
  way : Bool
structure Pass where
  reps : (KayoMap String String)
  sigs : (KayoMap String String)
  held : (KayoMap String (List Node))
  clash : Bool

end KayoSpec
