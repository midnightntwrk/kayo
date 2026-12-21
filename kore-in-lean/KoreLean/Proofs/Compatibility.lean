import KoreLean.Comparison
import KoreLean.Proofs.Answers

namespace KoreLean

variable {k : Catalogue} {x : Request} {fs gs : List Pat} {e : Evaluator}

/-- Exactly the derivations for which T4 demands an answer. -/
structure Catalogue.Owed (k : Catalogue) (x : Request) (fs : List Pat) : Prop where
  valid : k.valid x
  inside : k.boundary x.definition x.root = true
  ground : x.start.closed = true
  derivation : ∃ used, k.derives x used fs ∧
    ∀ p ∈ used, ∃ v, selected x.readings p = some v

theorem Catalogue.Owed.answer (h : k.Owed x fs) (t4 : Obligations.T4 k e) :
    ∃ ts, Answers e x (.finals ts) ∧ SameSet ts fs := by
  obtain ⟨used, deriv, reads⟩ := h.derivation
  exact t4 x h.valid h.inside h.ground used fs deriv reads

/-- An operational rule deriving an unwritable or semantically wrong set
    inside the boundary would refute the conjunction of T3 and T4. -/
theorem Catalogue.Owed.holds (h : k.Owed x fs) (t3 : Obligations.T3 k e)
    (t4 : Obligations.T4 k e) : Writable x fs ∧ P2 k.standard x fs := by
  obtain ⟨ts, run, same⟩ := h.answer t4
  exact Catalogue.Holds.transfer (b := .finals fs) (t3 x h.valid _ run) same

theorem Catalogue.Owed.forces {host : Exec.HostCompiler} (h : k.Owed x fs)
    (t4 : Obligations.T4 k (Exec.evaluator host)) {a : End}
    (ans : Answers (Exec.evaluator host) x a) : a.Agrees (.finals fs) := by
  obtain ⟨ts, run, same⟩ := h.answer t4
  rw [Exec.answer_unique ans run]
  exact same

/-- Disagreement on a derived set cannot be hidden by equivalent denotations,
    different proof paths, different uses of the readings or different budgets. -/
theorem Catalogue.Owed.coherent {host : Exec.HostCompiler} (h : k.Owed x fs)
    (g : k.Owed x gs) (t4 : Obligations.T4 k (Exec.evaluator host)) : SameSet fs gs := by
  obtain ⟨ts, run, same⟩ := h.answer t4
  exact same.symm.trans (g.forces t4 run)

end KoreLean
