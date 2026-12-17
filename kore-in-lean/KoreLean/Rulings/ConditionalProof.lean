import KoreLean.Rulings.Conditional
import KoreLean.Rulings.SeparationProof

namespace KoreLean.Rulings.Conditional
open Exec Builtin

theorem impossible {ctx : Context} {M : Model} {ρ : Valuation M} {c : Choice}
    (h : Separation.Facts ctx M ρ) (laws : Laws ctx.sig c M) (attrs : AttributeLaws ctx.sig c M)
    (ext : ExtendsReadings c ctx.readings) {es} (ok : citations ctx = some es) : False := by
  unfold citations at ok
  obtain ⟨enabled,ok⟩ := CheckedCall.guard_some ok
  obtain ⟨d,found,_⟩ := Option.bind_eq_some_iff.mp ok
  have test := List.find?_some found
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at enabled
  simp only [violates,Bool.and_eq_true,beq_iff_eq] at test
  obtain ⟨⟨⟨hook,_⟩,bound⟩,cases⟩ := test
  obtain ⟨_,_,more⟩ := List.any_eq_true.mp cases
  obtain ⟨_,_,bad⟩ := List.any_eq_true.mp more
  unfold fails at bad
  split at bad
  next b l r _ =>
    simp only [Bool.and_eq_true,beq_iff_eq] at bad
    obtain ⟨⟨⟨⟨⟨⟨⟨decl,dom⟩,out⟩,left⟩,right⟩,source⟩,ne⟩,live⟩ := bad
    have decl := of_decide_eq_true decl
    obtain ⟨typed,v,hv⟩ := Separation.live h live
    obtain ⟨x,hx⟩ := h.basis.model.nonempty l left
    obtain ⟨y,hy⟩ := h.basis.model.nonempty r right
    have total {op} (hd : Declared ctx.sig d op) : M.Total op := by
      rcases Bool.or_eq_true_iff.mp bound with full|funct
      · obtain ⟨fn,tot⟩ := Bool.and_eq_true_iff.mp full
        exact attrs.totalBound _ _ hd tot (.inl (.inl fn))
      obtain ⟨attr,sel⟩ := Bool.and_eq_true_iff.mp funct
      exact (attrs.functional _ _ hd attr (ext.of_selected (eq_of_beq sel))).1
    obtain ⟨z,hz⟩ := total (op := ⟨_,[b,l,r],_⟩) decl [v,x,y] ⟨typed _ hv,hx,hy,trivial⟩
    have rule := laws (enabled.1.imp ext.of_selected ext.of_selected) enabled.2 d _ b l r _ decl hook dom out
    rw [Model.denotes,Model.denote,KSort.subst_id] at hv
    exact (bne_iff_ne.mp ne) (rule _ _ _ _ _ source hv hx hy hz)
  next => contradiction

end KoreLean.Rulings.Conditional
