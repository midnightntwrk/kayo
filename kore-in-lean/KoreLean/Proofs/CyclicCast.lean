import KoreLean.Rulings.CyclicCast
import KoreLean.Proofs.Structural.Collapse
import KoreLean.Proofs.Contribution.Trap

namespace KoreLean.Rulings.CyclicCast
open Exec
variable {ctx : Context} {M : Model} {ρ : Valuation M} {a b s : KSort}

theorem full_sound (f : Collapse.Facts ctx M ρ) (good : ctx.sig.sortOK [] s = true)
    (ok : full ctx s a b = true) (i) (hi : M.carrier a i) :
    ∃ v, M.carrier b v ∧ M.rel (injection a b).head [i] v := by
  obtain ⟨_,_,hit⟩ := List.any_eq_true.mp ok
  split at hit
  next _ v _ _ _ _ x _ =>
    obtain ⟨ne,ev,ex,tv,tx,law⟩ := of_decide_eq_true hit
    obtain ⟨y,hy⟩ := f.b.model.nonempty _ good
    have sorted := f.sorted.put (x := x) (by rw [KSort.subst_id,tx]; exact hi)
    obtain ⟨z,hz,_,eq⟩ := f.b.stated _ _ law _ sorted y hy
    rw [KSort.subst_id,tv] at hz
    have rel := (eq z).mp ((Model.elem_iff ev).mpr (by simp [Valuation.put]))
    exact ⟨z,hz,by simpa [Model.app_unary,Model.elem_iff ex,Valuation.put,Ne.symm ne,
      Head.subst_id] using rel⟩
  next => contradiction

theorem erase_sound (f : Collapse.Facts ctx M ρ) (laws : Laws ctx.sig M)
    {fs} (ok : erase ctx fs = true) (z) : M.unionOf ρ [] z ↔ M.unionOf ρ fs z := by
  unfold erase at ok
  split at ok
  next _ _ s _ x p =>
    obtain ⟨rfl,elem,good,up,down,uniq,one,two⟩ := of_decide_eq_true ok
    have e := Contribution.edgeAt good up
    have d := Contribution.edgeAt good down
    have back := Below.trans e d
    have loop (v) (hv : M.carrier s v) :
        ∃ w, M.carrier x.ty w ∧ M.rel (injection s x.ty).head [v] w ∧
          ∃ y, M.carrier s y ∧ M.rel (injection x.ty s).head [w] y := by
      obtain ⟨w,hw,r⟩ := full_sound f good one v hv
      exact ⟨w,hw,r,full_sound f good two w hw⟩
    simp only [Model.unionOf,List.mem_singleton,List.not_mem_nil,false_and,exists_false,
      exists_eq_left,false_iff]
    rintro ⟨_,hz,no⟩
    rw [KSort.subst_id] at hz
    obtain ⟨w,hw,r,y,hy,l⟩ := loop z hz
    obtain ⟨v,_,r',b,_,l'⟩ := loop y hy
    have first := (laws _ _ e d uniq z y hz).mpr ⟨w,r,l⟩
    have second := (laws _ _ e d uniq y b hy).mpr ⟨v,r',l'⟩
    have both := (laws _ _ back back uniq z b hz).mpr ⟨y,first,second⟩
    have eq := (List.cons.inj (f.b.casts.mono _ _ back uniq [z] [y] ⟨hz,trivial⟩
      ⟨hy,trivial⟩ b both second)).1
    subst y
    exact no ⟨w,by rwa [KSort.subst_id],Model.app_unary.mpr
      ⟨w,(Model.elem_iff elem).mpr (by simp [Valuation.put]),by rwa [Head.subst_id]⟩⟩
  next => contradiction

end KoreLean.Rulings.CyclicCast
