import KoreLean.Proofs.Ground.Selection
import KoreLean.Proofs.Ground.Separation
import KoreLean.Proofs.SortIdentity
import KoreLean.Proofs.Rules

namespace KoreLean.Exec.Ground

variable {x : Request} {s : KSort} {w : Frame} {std : Standard}
  {p : Pat} {r : Rule} {ρ : Valuation w.M} {a : w.M.Val}

theorem empty_iff : emptyResult r = true ↔ r.rhs = Pat.bot r.ty := by
  simp only [emptyResult, beq_iff_eq]

theorem blocks_iff (hw : w.Realizes std x) (known : knownEmpty x.readings = true) :
    blocksEmpty x.readings = true ↔ w.choice Point.blocking.key = "applied-blocks" := by
  constructor
  · intro yes
    exact hw.2.2.1 _ _ (List.contains_iff_mem.mp yes)
  · intro choice
    rw [knownEmpty, Bool.or_eq_true] at known
    cases known with
    | inl yes => exact yes
    | inr no =>
      have other : w.choice Point.blocking.key = "undefined-rhs-does-not-block" :=
        hw.2.2.1 _ _ (List.contains_iff_mem.mp no)
      exact False.elim ((by decide : "applied-blocks" ≠ "undefined-rhs-does-not-block")
        (choice.symm.trans other))

namespace Ready

theorem guard_iff (h : Ready x s) (hw : w.Realizes std x) (hr : r ∈ x.signature.rules)
    (σ : SortEnv) (η : Valuation w.M) :
    (emptyResult r = false ∨ blocksEmpty x.readings = true) ↔
    (w.choice Point.blocking.key = "applied-blocks" ∨
      Inhabits (w.M.denote σ η (beforeEnsures r.post r.rhs))) := by
  have ok := h.checked r hr
  cases empty : emptyResult r with
  | false =>
    obtain ⟨v, _, hv⟩ := value (h.basis hw) _ _ (ok.target empty)
    have pre := beforeEnsures_includes r.post σ η r.rhs v ((hv σ η v).mpr rfl)
    exact ⟨fun _ => .inr ⟨v, pre⟩, fun _ => .inl rfl⟩
  | true =>
    have bot := empty_iff.mp empty
    have known : knownEmpty x.readings = true := by
      rcases ok.rhs with live | hb
      · rw [bot] at live
        simp [tree] at live
      · exact hb.2
    rw [blocks_iff hw known, bot]
    simp [beforeEnsures, Inhabits, Model.denote]

/-- A match at a ground tree pins the rule's source syntactically.
    For the reverse direction the caller's sorted valuation suffices. -/
theorem candidate_applies (h : Ready x s) (hw : w.Realizes std x)
    (sorted : ρ.Sorted w.sig KSort.var) (hp : tree x.signature s p = true)
    (ha : w.M.denotes ρ p a) (r : Rule) :
    r ∈ candidates x.readings x.signature.rules p ↔ w.Applies s r a := by
  rw [candidate_iff]
  constructor
  · rintro ⟨hr, eq, guard⟩
    have ok := h.checked r hr
    refine ⟨KSort.var, ρ, ⟨?_, ?_, ?_, sorted, ?_⟩, (h.guard_iff hw hr KSort.var ρ).mp guard⟩
    · rw [hw.2.1]
      exact hr
    · intro n hn
      rw [ok.params] at hn
      exact False.elim (List.not_mem_nil hn)
    · rw [ok.sort, KSort.subst_id]
    · rw [eq]
      exact ha
  · rintro ⟨σ, η, matched, guard⟩
    have hr := matched.1
    rw [hw.2.1] at hr
    have ok := h.checked r hr
    exact ⟨hr, overlap (h.basis hw) s r.lhs p ok.lhs hp a matched.2.2.2.2 ha,
      (h.guard_iff hw hr σ η).mpr guard⟩

theorem winner_enabled (h : Ready x s) (hw : w.Realizes std x)
    (sorted : ρ.Sorted w.sig KSort.var) (hp : tree x.signature s p = true)
    (ha : w.M.denotes ρ p a) (r : Rule) :
    r ∈ winners (candidates x.readings x.signature.rules p) ↔ w.Enabled s r a := by
  have applies := h.candidate_applies hw sorted hp ha
  have priority : ∀ t ∈ candidates x.readings x.signature.rules p, rank t = w.priority t :=
    fun t ht => (h.checked t (candidate_iff.mp ht).1).rank_eq w
  rw [winner_iff]
  constructor
  · rintro ⟨hr, first⟩
    refine ⟨(applies r).mp hr, ?_⟩
    intro t earlier matchT
    have ht := (applies t).mpr matchT
    have le := first t ht
    rw [priority r hr, priority t ht] at le
    exact Int.not_lt_of_ge le earlier
  · rintro ⟨matchR, guard⟩
    have hr := (applies r).mpr matchR
    refine ⟨hr, ?_⟩
    intro t ht
    rw [priority r hr, priority t ht]
    exact Int.not_lt.mp (fun earlier => guard t earlier ((applies t).mp ht))

theorem no_candidate (h : Ready x s) (hw : w.Realizes std x)
    (sorted : ρ.Sorted w.sig KSort.var) (hp : tree x.signature s p = true)
    (ha : w.M.denotes ρ p a) :
    candidates x.readings x.signature.rules p = [] ↔ w.Final s a := by
  have applies := h.candidate_applies hw sorted hp ha
  constructor
  · intro empty r matchR
    have mem := (applies r).mpr matchR
    rw [empty] at mem
    exact List.not_mem_nil mem
  · intro final
    cases cs : candidates x.readings x.signature.rules p with
    | nil => rfl
    | cons r rs =>
      have mem : r ∈ candidates x.readings x.signature.rules p := by
        rw [cs]
        exact .head _
      exact False.elim (final r ((applies r).mp mem))

end Ready
end KoreLean.Exec.Ground
