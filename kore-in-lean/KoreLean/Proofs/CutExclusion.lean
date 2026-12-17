import KoreLean.Rulings.Exclusion
import KoreLean.Proofs.Structural.Collapse

namespace KoreLean.Rulings.Exclusion
open Exec Exec.Guards

variable {ctx : Context} {M : Model} {ρ : Valuation M} {s : KSort} {a b c p q : Pat} {z : M.Val}

theorem denied_sound (f : Collapse.Facts ctx M ρ) (sep : Normalize.Separates ctx M)
    (ok : denied ctx s p = true) (hz : M.carrier s z) : ¬ M.denotes ρ p z := by
  obtain ⟨_,_,hit⟩ := List.any_eq_true.mp ok
  split at hit
  next =>
    obtain ⟨_,_,test⟩ := List.any_eq_true.mp hit
    split at test
    next =>
      obtain ⟨first,second,left,right,dis⟩ := of_decide_eq_true test
      intro hp
      have eq := ((f.b.stated _ _ first ρ f.sorted z hz).2
        (by simpa only [Model.denote,KSort.subst_id] using hz)).2
      have other := ((f.b.stated _ _ second ρ f.sorted z hz).2 hp).2
      obtain ⟨⟨i,hi⟩,ty⟩ := Collapse.vertex_sound f left
      have same := (other i).mp ((eq i).mpr
        ⟨hi,by simpa only [Model.denote,KSort.subst_id] using ty i hi⟩)
      exact sep _ _ _ (Refute.checkedAt_sound right)
        (Refute.checkedAt_sound (Bool.and_eq_true_iff.mp left).1) ρ f.sorted dis i same.1 hi
    next => contradiction
  next => contradiction

theorem third_sound (f : Collapse.Facts ctx M ρ) (sep : Normalize.Separates ctx M)
    (ok : third ctx s a c = true) (hz : M.carrier s z) :
    ∃ i, M.carrier s i ∧ ¬ M.denotes ρ a i ∧ ¬ M.denotes ρ c i := by
  have fit : M.carrier (s.subst KSort.var) z := by rwa [KSort.subst_id]
  obtain ⟨_,_,test⟩ := List.any_eq_true.mp ok
  split at test
  next _ _ _ x _ _ _ =>
    obtain ⟨tx,elem,ca,cc,ka,kc,neg⟩ := of_decide_eq_true test
    have live : M.denotes ρ (outside s x a c) z :=
      Classical.byContradiction fun no => denied_sound f sep neg hz ⟨fit,no⟩
    obtain ⟨i,ci,_,la,lc⟩ := live
    rw [KSort.subst_id,tx] at ci
    have hx : M.denotes (ρ.put x i) (.var x) i :=
      (Model.elem_iff elem).mpr (by simp [Valuation.put])
    refine ⟨i,ci,fun ha => la.2 ⟨fit,i,hx,?_⟩,fun hc => lc.2 ⟨fit,i,hx,?_⟩⟩
    · rw [Model.denote_closed _ _ ρ ka ca]; exact ha
    · rw [Model.denote_closed _ _ ρ kc cc]; exact hc
  next _ _ _ _ p _ _ =>
    obtain ⟨typed,neg,left,right⟩ := of_decide_eq_true test
    have live : Inhabits (M.denotes ρ p) :=
      Classical.byContradiction fun no => denied_sound f sep neg hz ⟨fit,fun d => no d.2⟩
    obtain ⟨i,hi⟩ := live
    have car := (f.b.sorted f.sorted (Refute.checkedAt_sound typed)).inside i hi
    rw [KSort.subst_id] at car
    exact ⟨i,car,fun ha => denied_sound f sep left hz ⟨fit,i,hi,ha⟩,
      fun hc => denied_sound f sep right hz ⟨fit,i,hi,hc⟩⟩
  next => contradiction

theorem reduce_sound (f : Collapse.Facts ctx M ρ) (sep : Normalize.Separates ctx M)
    (ok : reduce ctx p q = some a) :
    M.denotes ρ a z ↔ M.denotes ρ p z ∨ M.denotes ρ q z := by
  unfold reduce at ok
  split at ok
  next _ l s b _ c test =>
    split at ok
    next good =>
      obtain ⟨rfl,left,right,single,law,yes⟩ := good
      cases Option.some.inj ok
      obtain ⟨⟨j,hj⟩,ty⟩ := Collapse.vertex_sound f left
      obtain ⟨i,ci,no,other⟩ := third_sound f sep yes (ty j hj)
      have member : M.denotes ρ b i := by
        rcases f.b.stated _ _ law ρ f.sorted i ci with h|h|h|h
        · exact False.elim (no h)
        · exact h
        · exact False.elim (other h)
        · contradiction
      obtain ⟨k,one⟩ := f.b.single ρ f.sorted _
        (Refute.checkedAt_sound (Bool.and_eq_true_iff.mp right).1).2 single
      have apart (y) (hl : M.denotes ρ a y) (hr : M.denotes ρ b y) : False :=
        no (((one y).mp hr).trans ((one i).mp member).symm ▸ hl)
      constructor
      · intro h
        exact .inl ⟨h,by rw [KSort.subst_id]; exact ty z h,apart z h⟩
      · rintro (h|⟨_,_,y,hl,hr⟩)
        · exact h.1
        · exact False.elim (apart y hl hr)
    next => contradiction
  next => contradiction

end KoreLean.Rulings.Exclusion
