module
public import Spec.HooksDecls
public import Spec.LooseDecls
public import Spec.UnwrittenDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
inductive Cover where
  | None : Cover
  | Sure : Cover
  | Needs : (List String) → Cover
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
