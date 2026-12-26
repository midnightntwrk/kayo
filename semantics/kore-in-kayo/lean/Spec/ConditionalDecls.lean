module
public import Spec.FactsDecls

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
  | Parts : (List String) → Varied
  | Unsettled : Varied

end KayoSpec
