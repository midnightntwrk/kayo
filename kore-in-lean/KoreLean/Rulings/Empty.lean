import KoreLean.Obligations

namespace KoreLean.Rulings

/-- The t840 sentence by itself is unsatisfiable. No pair of equations,
    sorting decision on a term's arguments or interpreter is involved. -/
def AlwaysEmpty (p : Pat) : Prop :=
  ∀ (M : Model) (σ : SortEnv) (ρ : Valuation M) (z : M.Val), ¬ M.denote σ ρ p z

def EmptyAxiom (sig : Signature) (f : Formula) : Prop :=
  f ∈ sig.axioms ∧ asserted f = true ∧ CellErratum.kept sig f = true ∧
    EquationOrder.lhs? f.body = none ∧ f.params = [] ∧
    (∃ s, sig.result? f.body = some s ∧ sig.sortOK [] (s.subst KSort.var) = true) ∧
    AlwaysEmpty f.body

def emptyId := "kk:t840-axiom-denotes-empty-set"

end KoreLean.Rulings
