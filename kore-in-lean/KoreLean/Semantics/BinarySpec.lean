import KoreLean.Semantics.Domains

namespace KoreLean.Builtin

/-- Typed graph for binary operations, independent of any executable codec. -/
structure BinarySpec (a b c : Domain) where
  key : String
  graph : a.Carrier → b.Carrier → c.Carrier → Prop

def BinarySpec.Realized {a b c : Domain} (spec : BinarySpec a b c)
    (M : Model) (h : Head) {s t u : KSort}
    (ra : Representation a M s) (rb : Representation b M t) (rc : Representation c M u) : Prop :=
  ∀ x y z, M.rel h [ra.encode x, rb.encode y] z ↔
    ∃ v, spec.graph x y v ∧ rc.encode v = z

end KoreLean.Builtin
