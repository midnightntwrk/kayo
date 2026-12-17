import KoreLean.Signature

namespace KoreLean

/-- A citation set has at least one entry. Order and repetitions carry no meaning. -/
structure Reasons where
  first : String
  rest : List String := []
  deriving Inhabited, Repr, DecidableEq

def Reasons.entries (r : Reasons) := r.first :: r.rest

inductive End where
  | finals (patterns : List Pat)
  | noModel (why : Reasons)
  | unwritable (ty : KSort) (entry : String)
  | undetermined (entry : String)
  | openPoints (why : Reasons)
  | refused (entry : String)
  | unsupported (ticket : String)
  deriving Inhabited, Repr, DecidableEq

def SameSet {α : Type} (xs ys : List α) : Prop := ∀ x, x ∈ xs ↔ x ∈ ys

/-- At the syntax boundary strings have already been decoded. -/
def End.Agrees : End → End → Prop
  | .finals xs, .finals ys => SameSet xs ys
  | .noModel x, .noModel y | .openPoints x, .openPoints y => SameSet x.entries y.entries
  | x, y => x = y

end KoreLean
