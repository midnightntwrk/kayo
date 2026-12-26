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
inductive Ev where
  | Val : KorePattern → Ev
  | Stop : KoreEnd → Ev
inductive Evs where
  | Vals : (List KorePattern) → Evs
  | Halt : KoreEnd → Evs
structure Reached where
  term : KorePattern
  needs : (List KorePattern)
inductive Explored where
  | Done : (List Reached) → Explored
  | Halt : KoreEnd → Explored
inductive Fire where
  | Skip : Fire
  | Hit : Prio → (Option KorePattern) → Fire
  | Dead : Prio → Fire
  | Many : (List (Prio × ((Option KorePattern) × Bool))) → Fire
  | Halt : KoreEnd → Fire
inductive Pick where
  | Scanning : Pick
  | Spanned : KorePattern → Pick
  | Found : Prio → (List KorePattern) → Pick
  | Halted : KoreEnd → Pick
inductive StepOut where
  | Succ : (List KorePattern) → StepOut
  | Final : StepOut
  | Halt : KoreEnd → StepOut
inductive Truth where
  | Holds : Truth
  | Fails : Truth
  | Undecided : KoreEnd → Truth

end KayoSpec
