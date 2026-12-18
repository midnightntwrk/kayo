import KoreLean.Interpreter.EquationOrder
import KoreLean.Proofs.Priority

namespace KoreLean.EquationOrder

theorem enters {g : Formula} {lhs : Lhs} {fs : List Formula}
    (member : g ∈ fs) (key : lhs? g.body = some lhs) :
    g ∈ ((fs.foldr add ({} : Families)).getD lhs.head.name .empty).members := by
  induction fs with
  | nil => contradiction
  | cons f fs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp member with rfl | tail
    · rw [add, key]
      simp [Family.push]
    · have old := ih tail
      unfold add
      cases k : lhs? f.body with
      | none => exact old
      | some a =>
        simp only [Std.HashMap.getD_insert]
        split
        · rename_i same
          have eq : a.head.name = lhs.head.name := eq_of_beq same
          rw [eq]
          exact .tail _ old
        · exact old

variable {rs : Readings} {c : Choice} {f g : Formula} {sig : Signature} {M : Model}
  {policy : Formula → Option Nat} {unstated : Formula → Nat}

private theorem active_choice (ext : ExtendsReadings c rs) (active : participates c f) :
    (bare f.attrs "non-executable" &&
      selected rs Point.equationNonexec == some "outside-order") = false := by
  rcases active.2 with off | inside
  · rw [off]; rfl
  · have ne : selected rs Point.equationNonexec ≠ some "outside-order" := by
      intro outside
      have choice := ext _ _ (Registry.lookup_mem outside)
      rw [inside] at choice
      contradiction
    simp [ne]

theorem known_rank (ext : ExtendsReadings c rs) {n : Int} (found : number? rs f = some n) :
    rank policy unstated c f = n := by
  have eq := (Priority.of_extends ext).resolve_same .equation f.attrs found
  rw [rank, eq]
  rfl

theorem noEarlier_sound (ext : ExtendsReadings c rs) (active : participates c g)
    (ok : noEarlier rs f g = true) :
    rank policy unstated c f ≤ rank policy unstated c g := by
  simp only [noEarlier, active.1, active_choice ext active, Bool.false_eq_true, ite_false] at ok
  cases p : number? rs f with
  | none =>
    simp only [p, decide_eq_true_eq] at ok
    subst g
    exact Int.le_refl _
  | some m =>
    cases q : number? rs g with
    | none =>
      simp only [p, q, decide_eq_true_eq] at ok
      subst g
      exact Int.le_refl _
    | some n =>
      simp only [p, q, decide_eq_true_eq] at ok
      rw [known_rank ext p, known_rank ext q]
      exact ok

theorem direct_clear (ext : ExtendsReadings c rs) (ok : direct rs (families sig) f = true)
    (σ : SortEnv) (ρ : Valuation M) (z : M.Val) :
    ¬ Suppressed sig c (rank policy unstated c) M f σ ρ z := by
  rintro ⟨lhs, ⟨key, active, _⟩, g, member, sibling, ⟨gkey, ga, _⟩, lt,
    τ, _, same, _⟩
  have names := congrArg Head.name same
  change sibling.head.name = lhs.head.name at names
  have listed : g ∈ ((families sig).getD lhs.head.name .empty).members := by
    rw [← names]
    exact enters member gkey
  simp only [direct, key, active_choice ext active, Bool.false_or] at ok
  rcases Bool.or_eq_true_iff.mp ok with first | all
  · obtain ⟨n,hf,lower⟩ := (Option.any_eq_true _ _).mp first
    have step := List.all_eq_true.mp lower g.attrs (Family.covers _ g listed)
    obtain ⟨m,hg,le⟩ := (Option.any_eq_true _ _).mp step
    rw [known_rank ext hf, known_rank (f := g) ext hg] at lt
    exact Int.not_le.mpr lt (of_decide_eq_true le)
  · exact Int.not_le.mpr lt (noEarlier_sound ext ga (List.all_eq_true.mp all g listed))

theorem Holds.direct (h : Holds sig c (rank policy unstated c) M f)
    (ext : ExtendsReadings c rs) (ok : EquationOrder.direct rs (families sig) f = true) :
    M.Satisfies sig f :=
  h.satisfies (direct_clear ext ok)

end KoreLean.EquationOrder
