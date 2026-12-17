import KoreLean.Proofs.CellErratum
import KoreLean.Proofs.SortIdentity
import KoreLean.Semantics.Applications
import KoreLean.Semantics.Written
import KoreLean.Interpreter.Consistency

/-! Why t446 matters for P3. Reinstating the sentence forces the image
    of the written injection to exhaust the collection carrier. This is
    a consequence of matching-logic denotation alone. -/

namespace KoreLean.CellErratum.Witness

variable {M : Model} {sig : Signature} {attrs : Attrs}

theorem denote_iff (w : Witness) (σ : SortEnv) (ρ : Valuation M) (z : M.Val) :
    M.denote σ ρ w.body z ↔
      ∃ v, M.carrier (w.cell.subst σ) v ∧ M.rel (w.head.subst σ) [v] z := by
  rw [body, Model.denote, Model.binary]
  change ((∃ v, M.carrier (w.cell.subst σ) v ∧
    M.denote σ (ρ.put w.x v) (.app w.head [.var w.x]) z) ∨ False) ↔ _
  rw [or_false]
  apply exists_congr
  intro v
  apply and_congr_right
  intro _
  have elem : w.x.isSet = false := rfl
  rw [Model.app_unary]
  simp only [Model.elem_iff elem, Valuation.put, beq_self_eq_true, ite_true, exists_eq_left]

theorem satisfies_iff (w : Witness) (sorted : M.Sorted sig) :
    M.Satisfies sig ⟨[], w.body, attrs⟩ ↔
    ∀ σ : SortEnv, ∀ z, M.carrier (w.collection.subst σ) z →
      ∃ v, M.carrier (w.cell.subst σ) v ∧ M.rel (w.head.subst σ) [v] z := by
  constructor
  · intro ax σ z hz
    obtain ⟨ρ, ok⟩ := Exec.valuation_exists sorted σ z
    have none : GroundEnv sig [] σ := fun _ h => by cases h
    exact (denote_iff w σ ρ z).mp (ax w.collection rfl σ none ρ ok z hz)
  · intro onto s hs σ _ ρ _ z hz
    have eq : w.collection = s := Option.some.inj hs
    subst s
    exact (denote_iff w σ ρ z).mpr (onto σ z hz)

def Onto (w : Witness) (M : Model) : Prop :=
  ∀ z, M.carrier w.collection z → ∃ v, M.carrier w.cell v ∧ M.rel w.head [v] z

theorem onto (w : Witness) (sorted : M.Sorted sig)
    (ax : M.Satisfies sig ⟨[], w.body, attrs⟩) : w.Onto M := by
  have image := (satisfies_iff w sorted).mp ax KSort.var
  simpa only [Onto, KSort.subst_id, Head.subst_id] using image

theorem uncovered (w : Witness) (sorted : M.Sorted sig) {u : M.Val}
    (unit : M.carrier w.collection u)
    (miss : ∀ v, M.carrier w.cell v → ¬ M.rel w.head [v] u) :
    ¬ M.Satisfies sig ⟨[], w.body, attrs⟩ := by
  intro ax
  obtain ⟨v, hv, rel⟩ := w.onto sorted ax u unit
  exact miss v hv rel

/-- Under the one-cell reading of t260, an injected collection always
    contains an instance. It cannot cover the empty collection. The
    hypothesis on membership is explicit so this does not choose t260,
    or postulate a List convention that t405 §5 does not state. -/
theorem no_written (w : Witness) (source : Formula.mk [] w.body attrs ∈ sig.axioms)
    (member : M.Val → M.Val → Prop)
    (contains : ∀ x y, M.carrier w.cell x → M.rel w.head [x] y → member x y)
    (empty : ∃ u, M.carrier w.collection u ∧ ∀ x, ¬ member x u) :
    ¬ Written sig M := by
  intro raw
  obtain ⟨u, hu, miss⟩ := empty
  exact w.uncovered raw.sorted hu (fun x hx rel => miss x (contains x u hx rel))
    (raw.axioms _ source)

end KoreLean.CellErratum.Witness

namespace KoreLean.CellErratum

/-- Link the reader to the semantic consequence for direct axioms.
    No alias expansion soundness hypothesis is needed here. -/
theorem plain_omission_onto {sig : Signature} {f : Formula} {M : Model}
    (plain : (plan sig).aliases = []) {w : Witness} (removed : inspect sig f = .ok (some (receipt f w)))
    (sorted : M.Sorted sig) (raw : M.Satisfies sig f) :
    ∃ w, inspect sig f = .ok (some (receipt f w)) ∧ w.Onto M := by
  obtain ⟨params, shape, _⟩ := (plain_iff plain f w).mp removed
  have eq : f = ⟨[], w.body, f.attrs⟩ := by
    cases f with
    | mk ps body attrs =>
      change ps = [] at params
      change body = w.body at shape
      subst ps
      subst body
      rfl
  refine ⟨w, removed, ?_⟩
  rw [eq] at raw
  exact w.onto sorted raw

end KoreLean.CellErratum
