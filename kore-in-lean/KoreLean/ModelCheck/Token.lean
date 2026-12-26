import KoreLean.Proofs.Generated.Finite

namespace KoreLean.TokenModel

open Builtin

def noSortHooks (sig : Signature) : Bool :=
  sig.sentences.all fun
    | .sortDecl d => decide (hookName? d.attrs = none)
    | .symbol d => !World.freeDecl d
    | _ => true

/-- The free term algebra contains elements outside the constructor
    images. If coverage is required this particular test abstains. -/
def supports (ps : Registry.Table) (x : Request) : Bool :=
  let ctor := Registry.completion ps x.readings Point.constructorMeaning.key
  decide (noSortHooks x.signature = true ∧ unopposed x.signature = true ∧
    GeneratedModel.staticRules x.signature = true ∧ P1.refusal x = none ∧
    (SingletonModel.noConstructors x.signature = true ∨
     (ctor ≠ "constructors-for-sort" ∧ ctor ≠ "constructors-unless-equated")))

def model? (ps : Registry.Table) (x : Request) : Option Bool :=
  if supports ps x then some (Registry.satisfiable ps x.readings) else none

end KoreLean.TokenModel
