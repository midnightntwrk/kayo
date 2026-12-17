import KoreLean.Rulings.AliasGuard
import KoreLean.Proofs.Structural.Collapse

namespace KoreLean.Rulings.AliasGuard
open Exec

variable {ctx : Context} {M : Model} {ρ : Valuation M} {p q : Pat} {s : KSort} {h : Head}

theorem diagonal_sound (f : Collapse.Facts ctx M ρ) (ok : diagonal ctx s h = true)
    {i j z} (hi : M.carrier s i) (hj : M.carrier s j) (hit : M.rel h [i,j] z) : i = j := by
  obtain ⟨_,mem,test⟩ := List.any_eq_true.mp ok
  split at test
  next d g a b t v body =>
    obtain ⟨ty,head,ta,tb,ea,eb,ab,av,bv,_,shape⟩ := of_decide_eq_true test
    rw [shape] at mem
    obtain ⟨_,_,_,text⟩ := f.text
    obtain ⟨ν,hν⟩ := valuation_exists text.sorted (fun _ => s) i
    let η := (ν.put a i).put b j
    have sorted : η.Sorted ctx.sig (fun _ => s) :=
      (hν.put (by rwa [ta])).put (by rwa [tb])
    have result := text.aliases _ _ _ mem (fun _ => s) (fun _ _ => ty) η sorted z
    obtain ⟨k,_,⟨_,y,hy,hk⟩,_,same⟩ := result.mp (Model.app_binary.mpr
      ⟨i,j,(Model.elem_iff ea).mpr (by simp [η,Valuation.put,ab]),
        (Model.elem_iff eb).mpr (by simp [η,Valuation.put]),by rwa [head]⟩)
    have yi : y = i := by simpa [η,Valuation.put,av,ab] using (Model.elem_iff ea).mp hy
    have yj : y = j := by simpa [η,Valuation.put,bv] using (Model.elem_iff eb).mp ((same y).mp hk)
    exact yi.symm.trans yj
  next => contradiction

theorem reduce_sound (f : Collapse.Facts ctx M ρ) (ok : reduce ctx p = some q) :
    M.denotes ρ p = M.denotes ρ q := by
  unfold reduce at ok
  split at ok
  next h l r =>
    obtain ⟨_,_,hit⟩ := List.exists_of_findSome?_eq_some ok
    split at hit
    next _ _ g x y s _ _ _ _ _ _ =>
      dsimp only at hit
      split at hit
      next yes =>
        cases Option.some.inj hit
        obtain ⟨ex,ey,ne,tx,ty,closed,kind,v,left,right,apart,diag,law⟩ := yes
        obtain ⟨⟨a,ha⟩,tl⟩ := Collapse.vertex_sound f left
        obtain ⟨⟨b,hb⟩,tr⟩ := Collapse.vertex_sound f right
        have point (i j) (hi : M.denotes ρ l i) (hj : M.denotes ρ r j) (z) :
            M.rel h [i,j] z ↔ M.denotes ρ q z := by
          let η := (ρ.put x i).put y j
          have sorted : η.Sorted ctx.sig KSort.var :=
            (f.sorted.put (by rw [KSort.subst_id,tx]; exact tl i hi)).put
              (by rw [KSort.subst_id,ty]; exact tr j hj)
          have step := (f.b.stated _ _ law η sorted i (tl i hi)).2
          have no : ¬ M.rel (g.subst fun _ => s) [i,j] i := by
            intro rel
            have eq := diagonal_sound f diag (tl i hi) (tr j hj) rel
            subst j
            exact (f.b.stated _ _ apart _ f.sorted i (tl i hi)).2 ⟨hi,hj⟩
          have result := (step ⟨by rw [KSort.subst_id]; exact tl i hi, by
            simpa [Model.app_binary,Head.subst_id,Model.elem_iff ex,Model.elem_iff ey,η,
              Valuation.put,ne] using no⟩).2 z
          have fixed : M.denote KSort.var η q = M.denotes ρ q :=
            Model.denote_closed _ _ _ kind closed
          have car : M.denotes ρ q z → M.denote KSort.var η (.top s) z := by
            rw [Model.denote,KSort.subst_id]
            exact (Collapse.vertex_sound f v).2 z
          change _ ↔ M.denote KSort.var η q z ∧ M.denote KSort.var η (.top s) z at result
          rw [fixed,and_iff_left_of_imp car] at result
          simpa [Model.app_binary,Head.subst_id,Model.elem_iff ex,Model.elem_iff ey,η,
            Valuation.put,ne] using result
        funext z
        apply propext
        rw [Model.denotes,Model.app_binary,Head.subst_id]
        exact ⟨fun ⟨i,j,hi,hj,hz⟩ => (point i j hi hj z).mp hz,
          fun hz => ⟨a,b,ha,hb,(point a b ha hb z).mpr hz⟩⟩
      next => contradiction
    next => contradiction
  next => contradiction

end KoreLean.Rulings.AliasGuard
