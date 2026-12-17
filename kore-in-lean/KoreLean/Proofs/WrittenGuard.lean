import KoreLean.Proofs.Normalize.Basis

namespace KoreLean.Exec.Context

def GuardSound (ctx : Context) (M : Model) : Prop :=
  ∀ lhs, ctx.refutedGuard ctx.singleton lhs = true → ∀ ρ : Valuation M, ρ.Sorted ctx.sig KSort.var →
    ∀ z, ¬ M.denotes ρ lhs z

theorem guardSound {x : Request} {host : Builtin.Host} {std : Standard} {w : Frame}
    (hw : w.Realizes std x) (basis : Normalize.Basis (make x host) w.M) :
    GuardSound (make x host) w.M := by
  intro lhs skip ρ hρ z holds
  unfold refutedGuard at skip
  split at skip
  next s base a r x' h p =>
    obtain ⟨checks, found⟩ := Bool.and_eq_true_iff.mp skip
    obtain ⟨ex, sx, good, nodes, one⟩ := of_decide_eq_true checks
    obtain ⟨⟨ps,body,attrs⟩,src,ok⟩ := List.any_eq_true.mp found
    unfold denies at ok
    simp only at ok
    split at ok
    next t b r' u g v =>
      obtain ⟨form,active⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨rfl,rfl,rfl,rfl,ne,eu,ev,tu,out⟩ := of_decide_eq_true form
      obtain ⟨y,hy⟩ := basis.single ρ hρ p nodes one
      have vy := basis.model.of_every p _ nodes out ρ hρ y ((hy y).mpr rfl)
      have vy' : w.M.carrier (v.ty.subst KSort.var) y := by rw [KSort.subst_id]; exact vy
      have xu : w.M.carrier (u.ty.subst KSort.var) (ρ.elem x') := by
        rw [tu, ← sx]
        exact (hρ x' (by rw [KSort.subst_id,sx]; exact good)).1
      have typed := (hρ.put (x := u) xu).put (x := v) vy'
      have text := hw.2.2.2.text
      rw [hw.2.1] at text
      have sat := text.fact _ src active
      rw [tu] at xu
      have neg := sat _ rfl KSort.var (by intro n mem; contradiction) _ typed _ xu
      rw [Model.denote,Model.unary] at neg
      apply neg.2
      rw [Model.denote,Model.compareRegion]
      refine ⟨xu,?_⟩
      rw [Model.denotes, Model.denote, Model.binary] at holds
      have eq := holds.2
      rw [Model.denote,Model.compareRegion] at eq
      intro w'
      have e := eq.2 w'
      unfold Model.denotes at hy
      simp only [Model.app_unary, Model.elem_iff ex, hy, exists_eq_left] at e
      simpa only [Model.app_unary, Model.elem_iff eu, Model.elem_iff ev, Valuation.put,
        beq_self_eq_true, ite_true, beq_eq_false_iff_ne.mpr ne, Bool.false_eq_true, ite_false, exists_eq_left] using e
    next => contradiction
  next => contradiction

end KoreLean.Exec.Context
