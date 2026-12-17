import KoreLean.Semantics.Written
import KoreLean.Rewriting

namespace KoreLean

theorem rule_origin {sig : Signature} {r : Rule} (hr : r ∈ sig.rules) :
    r.formula ∈ sig.axioms := by
  obtain ⟨⟨ps, body, attrs⟩, hf, h⟩ := List.mem_filterMap.mp hr
  cases body with
  | bin op s p q =>
    cases op with
    | rewrites =>
      by_cases mark : simplificationAttr attrs = true
      · simp [ruleOf?, mark] at h
      · simp only [ruleOf?, ite_eq_right mark, Option.some.injEq] at h
        subst r
        exact hf
    | _ => simp [ruleOf?] at h
  | _ => simp [ruleOf?] at h

/-- Removing only the final ensures can never lose a witness. This also
    holds when the postcondition is under several existential binders. -/
theorem beforeEnsures_includes {M : Model} (side : Option Bool) (σ : SortEnv) (ρ : Valuation M) (p : Pat) :
    Included (M.denote σ ρ p) (M.denote σ ρ (beforeEnsures side p)) := by
  intro y hy
  cases p with
  | bind b s x body =>
    cases b with
    | ex =>
      rw [beforeEnsures, Model.denote, Model.quantify]
      rw [Model.denote, Model.quantify] at hy
      obtain ⟨v, hv, h⟩ := hy
      exact ⟨v, hv, beforeEnsures_includes side σ (ρ.put x v) body y h⟩
    | all | mu | nu => exact hy
  | bin op s l r =>
    cases op with
    | conj =>
      rw [beforeEnsures]
      split
      · rw [Model.denote, Model.binary] at hy
        exact hy.1
      · split
        · rw [Model.denote, Model.binary] at hy
          exact hy.2
        · exact hy
    | disj | imp | iff | rewrites => exact hy
  | _ => exact hy

namespace Frame

variable {w : Frame} {s : KSort} {r : Rule} {σ : SortEnv} {ρ : Valuation w.M}
  {x : w.M.Val}

theorem applies_of_result (hm : w.MatchAt s r σ ρ x)
    (hr : Inhabits (w.M.denote σ ρ r.rhs)) : w.Applies s r x := by
  obtain ⟨y, hy⟩ := hr
  exact ⟨σ, ρ, hm, .inr ⟨y, beforeEnsures_includes _ σ ρ r.rhs y hy⟩⟩

/-- The actual denotation of the restricted rewrite implication. The
    guard is evaluated at the source. The RHS keeps the same valuation. -/
def Restricted (v : Frame) : Prop :=
  ∀ a ∈ v.sig.rules, ∀ θ, GroundEnv v.sig a.params θ →
    ∀ η : Valuation v.M, η.Sorted v.sig θ →
    Included (v.M.carrier (a.ty.subst θ))
      (v.M.binary (a.ty.subst θ) .rewrites (fun z =>
        v.M.denote θ η a.lhs z ∧
        (∀ b, v.priority b < v.priority a → ¬ v.Applies (a.ty.subst θ) b z) ∧
        Inhabits (v.M.denote θ η a.rhs)) (v.M.denote θ η a.rhs))

theorem Positive.restricted (h : w.Positive) : w.Restricted := by
  intro a ha θ hθ η hη z hz
  refine ⟨hz, ?_⟩
  rintro ⟨lhs, guard, result⟩
  have matched : w.MatchAt (a.ty.subst θ) a θ η z := ⟨ha, hθ, rfl, hη, lhs⟩
  exact h _ a z θ η ⟨applies_of_result matched result, guard⟩ matched result

def MatchesSorted (v : Frame) : Prop :=
  ∀ t a θ η z, v.MatchAt t a θ η z → v.M.carrier t z

theorem restricted_iff (sorted : w.MatchesSorted) : w.Restricted ↔ w.Positive := by
  refine ⟨?_, Positive.restricted⟩
  intro h t a z θ η enabled matched result
  have hz := sorted t a θ η z matched
  obtain ⟨ha, hθ, rfl, hη, lhs⟩ := matched
  have inst := h a ha θ hθ η hη z hz
  exact inst.2 ⟨lhs, enabled.2, result⟩

/-- Raw axioms imply the restricted obligations on sorted sources.
    There is no corresponding inference of closure from positive axioms. -/
theorem positive_of_written (sorted : w.MatchesSorted) (raw : Written w.sig w.M)
    (literal : ∀ r ∈ w.sig.rules, r.lhs = r.writtenLeft) :
    w.Positive := by
  intro t a z θ η _ matched _
  have hz := sorted t a θ η z matched
  obtain ⟨ha, hθ, rfl, hη, lhs⟩ := matched
  have ax := raw.axioms _ (rule_origin ha)
  rw [literal a ha] at lhs
  unfold Rule.formula at ax
  exact Model.satisfies_rewrite.mp ax θ hθ η hη z hz lhs

theorem enabled_single (only : w.sig.rules = [r]) (applies : w.Applies s r x) :
    w.Enabled s r x := by
  refine ⟨applies, ?_⟩
  rintro b lt ⟨_, _, matched, _⟩
  have mem := matched.1
  rw [only, List.mem_singleton] at mem
  subst b
  exact Int.lt_irrefl _ lt

end Frame
end KoreLean
