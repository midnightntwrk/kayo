import KoreLean.Parser.Pattern
import KoreLean.Proofs.Sorting

namespace KoreLean.Parser

/-- The visible annotation is enforced also in parameterized axioms.
    This does not require a semantic model or an inhabited carrier. -/
theorem singleton_sort {sig : Signature} {params : List String} {s : KSort}
    {op : Binary} {unit p : Pat}
    (checked : (junction op s unit [p]).every (P1.nodeOK sig params) = true) :
    sig.sortOK params s = true ∧ sig.result? p = some s := by
  change (Pat.bin op s p unit).every (P1.nodeOK sig params) = true at checked
  rw [Pat.every, Pat.fold, Bool.and_eq_true] at checked
  have node := checked.1
  rw [P1.nodeOK, Bool.and_eq_true] at node
  exact ⟨List.all_eq_true.mp node.1 s (.head _), eq_of_beq (Bool.and_eq_true_iff.mp node.2).1⟩

/-- Keeping the unit retains the connective sort but leaves a checked
    operand's denotation unchanged. The conjunction uses the operand's
    carrier bound. Disjunction with bottom is an identity even outside it. -/
theorem singleton_conj {M : Model} {σ : SortEnv} {ρ : Valuation M} {s : KSort} {p : Pat}
    (inside : Included (M.denote σ ρ p) (M.carrier (s.subst σ))) :
    SameRegion (M.denote σ ρ (junction .conj s (.top s) [p])) (M.denote σ ρ p) :=
  fun z => ⟨And.left, fun h => ⟨h, inside z h⟩⟩

theorem singleton_disj (M : Model) (σ : SortEnv) (ρ : Valuation M) (s : KSort) (p : Pat) :
    SameRegion (M.denote σ ρ (junction .disj s (.bot s) [p])) (M.denote σ ρ p) :=
  fun _ => ⟨fun h => Or.elim h id False.elim, Or.inl⟩

theorem singleton_conj_checked {M : Model} {sig : Signature} {ρ : Valuation M}
    {σ : SortEnv} {s : KSort} {p : Pat}
    (model : M.Sorted sig) (env : ρ.Sorted sig σ)
    (checked : (junction .conj s (.top s) [p]).every (P1.nodeOK sig []) = true) :
    sig.result? p = some s ∧
      SameRegion (M.denote σ ρ (junction .conj s (.top s) [p])) (M.denote σ ρ p) := by
  change (Pat.bin .conj s p (.top s)).every (P1.nodeOK sig []) = true at checked
  obtain ⟨ty, _, ok, _⟩ := P1.checked_bin checked
  refine ⟨ty, singleton_conj ?_⟩
  rw [P1.checked_subst σ checked (s := s) (.head _)]
  exact model.of_every p s ok ty ρ env

/-- Neither unit introduces a temporal, fixed-point, or free variable. -/
theorem singleton_final (s : KSort) (p : Pat) :
    (junction .conj s (.top s) [p]).finalForm = p.finalForm ∧
    (junction .disj s (.bot s) [p]).finalForm = p.finalForm ∧
    (junction .conj s (.top s) [p]).freeVars = p.freeVars ∧
    (junction .disj s (.bot s) [p]).freeVars = p.freeVars := by
  simp [junction, Pat.finalForm, Pat.freeVars, Pat.fold]

end KoreLean.Parser
