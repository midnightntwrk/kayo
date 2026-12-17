import KoreLean.Proofs.Ground.Applicability
import KoreLean.Proofs.Answers

namespace KoreLean.Exec.Ground.Ready

variable {x : Request} {s : KSort} {w : Frame} {std : Standard}
  {p : Pat} {ρ : Valuation w.M} {a : w.M.Val}

/-- Each live peer supplies an actual edge, including when there is more
    than one peer. Conversely every edge appears in the selected targets. -/
theorem target_step (h : Ready x s) (hw : w.Realizes std x)
    (sorted : ρ.Sorted w.sig KSort.var) (hp : tree x.signature s p = true)
    (ha : w.M.denotes ρ p a) (y : w.M.Val) :
    w.M.unionOf ρ (targets (candidates x.readings x.signature.rules p)) y ↔
      w.M.step s a y := by
  have enabled := h.winner_enabled hw sorted hp ha
  constructor
  · rintro ⟨q, hq, hy⟩
    obtain ⟨r, hr, live, rfl⟩ := target_iff.mp hq
    have he := (enabled r).mp hr
    have mem := (candidate_iff.mp (winner_iff.mp hr).1).1
    obtain ⟨v, _, unique⟩ := value (h.basis hw) _ _ ((h.checked r mem).target live)
    have eq := (unique KSort.var ρ y).mp hy
    obtain ⟨σ, η, matched, _⟩ := he.1
    exact Frame.step_of_unique hw.2.2.2 he matched ((unique σ η y).mpr eq)
      (fun z hz => ((unique σ η z).mp hz).trans eq.symm)
  · intro step
    obtain ⟨r, σ, η, he, _, hy⟩ := hw.2.2.2.closure _ _ _ step
    have hr := (enabled r).mpr he
    have mem := (candidate_iff.mp (winner_iff.mp hr).1).1
    have live : emptyResult r = false := by
      cases empty : emptyResult r with
      | false => rfl
      | true =>
        rw [empty_iff.mp empty, Model.denote] at hy
        exact False.elim hy
    obtain ⟨v, _, unique⟩ := value (h.basis hw) _ _ ((h.checked r mem).target live)
    exact ⟨r.rhs, target_iff.mpr ⟨r, hr, live, rfl⟩,
      (unique KSort.var ρ y).mpr ((unique σ η y).mp hy)⟩

theorem row (h : Ready x s) (hw : w.Realizes std x)
    (sorted : ρ.Sorted w.sig KSort.var) (mem : p ∈ pool x) :
    Exact w s ρ ⟨p, expand x.readings x.signature.rules p⟩ := by
  have hp := h.source mem
  constructor
  · intro z
    let cs := candidates x.readings x.signature.rules p
    change w.M.unionOf ρ (if cs.isEmpty then [p] else []) z ↔
      w.M.denotes ρ p z ∧ w.Final s z
    by_cases none : cs = []
    · rw [ite_eq_left (List.isEmpty_iff.mpr none)]
      constructor
      · rintro ⟨q, hq, hz⟩
        rw [List.mem_singleton.mp hq] at hz
        exact ⟨hz, (h.no_candidate hw sorted hp hz).mp none⟩
      · exact fun hz => ⟨p, .head _, hz.1⟩
    · rw [ite_eq_right (fun eq => none (List.isEmpty_iff.mp eq))]
      constructor
      · rintro ⟨_, hq, _⟩
        exact False.elim (List.not_mem_nil hq)
      · rintro ⟨hz, final⟩
        exact False.elim (none ((h.no_candidate hw sorted hp hz).mpr final))
  · intro y
    constructor
    · intro hy
      obtain ⟨v, _, val⟩ := value (h.basis hw) s p hp
      have hv := (val KSort.var ρ v).mpr rfl
      exact ⟨v, hv, (h.target_step hw sorted hp hv y).mp hy⟩
    · rintro ⟨z, hz, step⟩
      exact (h.target_step hw sorted hp hz y).mpr step

theorem step_sound (h : Ready x s) (std : Standard) : StepSound std x (step x) := by
  intro v hv t ht η hη q e he
  have eq := Option.some.inj (ht.symm.trans h.sort)
  subst t
  obtain ⟨mem, rfl⟩ := step_result he
  exact .inl (h.row hv hη mem)

end KoreLean.Exec.Ground.Ready
