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
public import Spec.FactsDecls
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
inductive CnOpen where
  | Side : KorePattern → CnOpen
  | Req : KorePattern → CnOpen
  | Told : KorePattern → CnOpen
inductive CnState where
  | At : KorePattern → (List KorePattern) → (List KorePattern) → CnState
inductive CnVerdict where
  | Taken : CnVerdict
  | Held : KorePattern → CnVerdict
  | Cut : CnVerdict
  | Fires : CnVerdict
  | Unknown : CnVerdict
  | Bail : CnVerdict
inductive CnVisit where
  | Final : KorePattern → CnVisit
  | Next : (List CnState) → Bool → CnVisit
  | Stop : CnVisit
inductive CnWalk where
  | Walked : (List KorePattern) → (List KorePattern) → Bool → CnWalk
  | Halted : CnWalk
structure Fired where
  masks : (List Int)
  unsure : (List String)
inductive Varied where
  | Same : Varied
  | Parts : Varied
  | Unsettled : Varied

end KayoSpec
