import KoreLean.Rewriting

/-! Declarative operational judgment for entire ground constructor patterns.
    The input restriction is checked separately. This judgment mentions
    neither executable selection and search nor the model relation. -/

namespace KoreLean.GroundRules

def Applies (x : Request) (p : Pat) (r : Rule) : Prop :=
  r ∈ x.signature.rules ∧ r.lhs = p ∧
    (r.rhs ≠ Pat.bot r.ty ∨ (Point.blocking.key, "applied-blocks") ∈ x.readings)

def Enabled (x : Request) (p : Pat) (r : Rule) : Prop :=
  Applies x p r ∧ ∃ n, priority? r.attrs = some n ∧
    ∀ a, Applies x p a → ∀ m, priority? a.attrs = some m → n ≤ m

def Edge (x : Request) (p q : Pat) : Prop :=
  ∃ r, Enabled x p r ∧ r.rhs ≠ Pat.bot r.ty ∧ r.rhs = q

/-- A blocked empty result can make a node nonterminal with no outgoing edge. -/
def Terminal (x : Request) (p : Pat) : Prop := ∀ r, ¬ Applies x p r

def Derives (x : Request) (fs : List Pat) : Prop :=
  ∀ q, q ∈ fs ↔ Path (Edge x) x.start q ∧ Terminal x q

theorem Derives.unique {x : Request} {fs gs : List Pat}
    (hf : Derives x fs) (hg : Derives x gs) : SameSet fs gs :=
  fun q => (hf q).trans (hg q).symm

end KoreLean.GroundRules
