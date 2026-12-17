import KoreLean.Proofs.Normalize.Traversal

namespace KoreLean.Exec.Normalize

open Guards

variable {ctx : Context} {M : Model}

private theorem kinds {sig : Signature} {s : KSort} {p : Pat} (hp : Checked sig [] s p) :
    p.binderKinds = true := P1.binderKinds_of_nodes hp.2

theorem narrowScope : Preserves ctx.sig M ctx.narrowScope := by
  intro s raw hp
  unfold Context.narrowScope
  split
  next u x t p q =>
    have eq : u = s := Option.some.inj hp.1
    subst u
    split
    next left =>
      obtain ⟨⟨sort, absent⟩, _⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp left).1,
        (Bool.and_eq_true_iff.mp left).2
      have ts : t = s := eq_of_beq sort
      subst t
      have fresh : x ∉ p.freeVars := fun mem => by
        rw [List.contains_iff_mem.mpr mem] at absent
        cases absent
      apply retain hp
      intro ρ _
      have same := Model.denote_put_of_fresh KSort.var ρ (kinds hp.body.binary.1) fresh
      funext z
      apply propext
      change (∃ v, M.carrier (x.ty.subst KSort.var) v ∧
          (M.denote KSort.var (ρ.put x v) p z ∧ M.denote KSort.var (ρ.put x v) q z)) ↔
        M.denote KSort.var ρ p z ∧
          ∃ v, M.carrier (x.ty.subst KSort.var) v ∧ M.denote KSort.var (ρ.put x v) q z
      constructor
      · rintro ⟨v, hv, hpz, hqz⟩
        exact ⟨by rwa [same v] at hpz, v, hv, hqz⟩
      · rintro ⟨hpz, v, hv, hqz⟩
        exact ⟨v, hv, by rwa [same v], hqz⟩
    next =>
      split
      next right =>
        obtain ⟨⟨sort, absent⟩, _⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp right).1,
          (Bool.and_eq_true_iff.mp right).2
        have ts : t = s := eq_of_beq sort
        subst t
        have fresh : x ∉ q.freeVars := fun mem => by
          rw [List.contains_iff_mem.mpr mem] at absent
          cases absent
        apply retain hp
        intro ρ _
        have same := Model.denote_put_of_fresh KSort.var ρ (kinds hp.body.binary.2) fresh
        funext z
        apply propext
        change (∃ v, M.carrier (x.ty.subst KSort.var) v ∧
            (M.denote KSort.var (ρ.put x v) p z ∧ M.denote KSort.var (ρ.put x v) q z)) ↔
          (∃ v, M.carrier (x.ty.subst KSort.var) v ∧ M.denote KSort.var (ρ.put x v) p z) ∧
            M.denote KSort.var ρ q z
        constructor
        · rintro ⟨v, hv, hpz, hqz⟩
          exact ⟨⟨v, hv, hpz⟩, by rwa [same v] at hqz⟩
        · rintro ⟨⟨v, hv, hpz⟩, hqz⟩
          exact ⟨v, hv, hpz, by rwa [same v]⟩
      next => exact .refl hp
  next u x a t p =>
    have eq : u = s := Option.some.inj hp.1
    subst u
    split
    next same =>
      have ts : t = s := eq_of_beq same
      subst t
      apply retain hp
      intro ρ _
      funext z
      apply propext
      change (∃ v, M.carrier (x.ty.subst KSort.var) v ∧
          (M.carrier (s.subst KSort.var) z ∧ Inhabits (M.denote KSort.var (ρ.put x v) p))) ↔
        M.carrier (s.subst KSort.var) z ∧
          Inhabits (fun w => ∃ v, M.carrier (x.ty.subst KSort.var) v ∧
            M.denote KSort.var (ρ.put x v) p w)
      constructor
      · rintro ⟨v, hv, hz, w, hw⟩
        exact ⟨hz, w, v, hv, hw⟩
      · rintro ⟨hz, w, v, hv, hw⟩
        exact ⟨v, hv, hz, w, hw⟩
    next => exact .refl hp
  next => exact .refl hp

end KoreLean.Exec.Normalize
