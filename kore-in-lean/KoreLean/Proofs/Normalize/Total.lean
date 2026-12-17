import KoreLean.Proofs.Normalize.Basis

namespace KoreLean.Exec.Normalize

open Guards

variable {ctx : Context} {M : Model} {η : Valuation M} {s : KSort} {q : Pat} {h : Head}

theorem unary_parts (hp : Checked ctx.sig [] s (.app h [q])) :
    ∃ t, ctx.sig.profile? h = some ([t], s) ∧ h.sorts.all (ctx.sig.sortOK []) = true ∧
      Checked ctx.sig [] t q := by
  obtain ⟨ts, profile, sorts, args, children⟩ := P1.checked_app hp.2 hp.1
  cases ts with
  | nil => simp [P1.argumentsOK] at args
  | cons t ts =>
    obtain ⟨head, tail⟩ := P1.checked_args_cons args
    cases ts with
    | nil => exact ⟨t, profile, sorts, head, children q (.head _)⟩
    | cons _ _ => simp [P1.argumentsOK] at tail

/-- A total head has a value at each element of its argument sort. The
    interface states this at a pattern, here the head applied to a variable. -/
theorem total_at (b : Basis ctx M) (sorted : η.Sorted ctx.sig KSort.var)
    (hp : Checked ctx.sig [] s (.app h [q])) (total : ctx.total h = true) {v : M.Val}
    (hv : M.denotes η q v) : ∃ y, M.rel (h.subst KSort.var) [v] y := by
  obtain ⟨t, profile, sorts, hq⟩ := unary_parts hp
  have ty := b.sort t q hq
  have inside := (b.sorted sorted hq).inside v hv
  let x : Var := ⟨"x", t, false⟩
  have nodes : (Pat.app h [.var x]).every (P1.nodeOK ctx.sig []) = true := by
    rw [Pat.every_app_iff]
    refine ⟨?_, ?_⟩
    · simp [P1.nodeOK, Pat.localSorts, profile, sorts, P1.argumentsOK, Signature.result?,
        Pat.annotatedSort?, x]
    · intro a ha
      rw [List.mem_singleton] at ha
      subst a
      simp [Pat.every, Pat.fold, P1.nodeOK, Pat.localSorts, Pat.annotatedSort?, x, ty]
  have check : ctx.inhabited (.app h [.var x]) = true := by
    simp [Context.inhabited, Context.foldInhabited, Pat.fold, Pat.foldList, total, x]
  have put : (η.put x v).Sorted ctx.sig KSort.var :=
    sorted.put (x := x) (by rw [KSort.subst_id] at inside ⊢; exact inside)
  obtain ⟨y, hy⟩ := b.inhabited (η.put x v) put _ nodes check
  rw [Model.denotes, Model.app_unary] at hy
  obtain ⟨a, ha, rel⟩ := hy
  rw [Model.elem_iff rfl] at ha
  have eq : a = v := by simpa [Valuation.put] using ha
  rw [eq] at rel
  exact ⟨y, rel⟩

theorem total_unary (b : Basis ctx M) (sorted : η.Sorted ctx.sig KSort.var)
    (hp : Checked ctx.sig [] s (.app h [q])) (total : ctx.total h = true)
    (alive : Inhabits (M.denotes η q)) : Inhabits (M.denotes η (.app h [q])) := by
  obtain ⟨v, hv⟩ := alive
  obtain ⟨y, rel⟩ := total_at b sorted hp total hv
  exact ⟨y, Model.app_unary.mpr ⟨v, hv, rel⟩⟩

end KoreLean.Exec.Normalize
