import KoreLean.ModelCheck.Generated

namespace KoreLean.TokenModel

open Builtin

def noSortHooks (sig : Signature) : Bool :=
  sig.sentences.all fun
    | .sortDecl d => decide (hookName? d.attrs = none)
    | .symbol d => !World.freeDecl d
    | _ => true

/-- The free term algebra contains elements outside the constructor
    images. If coverage is required this particular test abstains. -/
def supportsWith (ps : Registry.Table) (c : ModelCheck.Checks) : Bool :=
  let ctor := Registry.completion ps c.readings Point.constructorMeaning.key
  decide (noSortHooks c.signature.get = true ∧ c.clear.get = true ∧
    c.staticRules.get = true ∧ c.refusal.get = none ∧
    (SingletonModel.noConstructors c.signature.get = true ∨
     (ctor ≠ "constructors-for-sort" ∧ ctor ≠ "constructors-unless-equated")))

def supports (ps : Registry.Table) (x : Request) : Bool :=
  supportsWith ps (.ofRequest x)

def model? (ps : Registry.Table) (x : Request) : Option Bool :=
  if supports ps x then some (Registry.satisfiable ps x.readings) else none

end KoreLean.TokenModel
