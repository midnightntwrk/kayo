import KoreLean.Rulings.Cut
import KoreLean.Proofs.Structural.Collapse

namespace KoreLean.Rulings.Cut
open Exec Exec.Guards Builtin

variable {ctx : Context} {M : Model} {ρ : Valuation M} {s t : KSort} {p q out : Pat}
  {z : M.Val}

theorem allEqual_sound (f : Collapse.Facts ctx M ρ) (ok : allEqual ctx s = true) :
    ∀ i j, M.carrier s i → M.carrier s j → i = j := by
  obtain ⟨_,_,test⟩ := List.any_eq_true.mp ok
  split at test
  next =>
    obtain ⟨tx,ty,ne,ex,ey,law⟩ := of_decide_eq_true test
    intro i j hi hj
    have one := (f.b.stated _ _ law _ f.sorted i hi).2 i (by rwa [KSort.subst_id,tx])
    have two := one.2 j (by rwa [KSort.subst_id,ty])
    rcases two with eq|no
    · simpa [Model.denote,ey,Valuation.put] using
        (eq.2 i).mp (by simp [Model.denote,ex,Valuation.put,ne])
    · contradiction
  next => contradiction

theorem thin_sound (f : Collapse.Facts ctx M ρ) (ok : thin ctx s = true) :
    ∀ i j, M.carrier s i → M.carrier s j → i = j := by
  obtain ⟨⟨h,t⟩,_,test⟩ := List.any_eq_true.mp ok
  obtain ⟨profile,total,inj,one⟩ := of_decide_eq_true test
  have hp := Collapse.profiled profile
  have typed := f.b.model.symbols _ _ _ hp.1 hp.2
  intro i j hi hj
  obtain ⟨a,ha⟩ := f.total _ hp total [i] ⟨hi,trivial⟩
  obtain ⟨b,hb⟩ := f.total _ hp total [j] ⟨hj,trivial⟩
  obtain rfl := allEqual_sound f one a b
    (typed [i] ⟨hi,trivial⟩ a ha) (typed [j] ⟨hj,trivial⟩ b hb)
  exact (List.cons.inj (f.b.injective _ hp inj [i] [j] ⟨hi,trivial⟩ ⟨hj,trivial⟩ a ha hb)).1

theorem included_sound (f : Collapse.Facts ctx M ρ) (test : included ctx s p q = true)
    (hz : M.carrier s z) (hp : M.denotes ρ p z) : M.denotes ρ q z := by
  unfold included at test
  split at test
  next h a g b =>
    split at test
    next t _ =>
      obtain ⟨rfl,liveA,liveB,mode⟩ := of_decide_eq_true test
      obtain ⟨i,left,rel⟩ := Model.app_unary.mp hp
      have ci := (Collapse.vertex_sound f liveA).2 i left
      rcases mode with thin|premise
      · obtain ⟨⟨j,hj⟩,ty⟩ := Collapse.vertex_sound f liveB
        obtain rfl := thin_sound f thin i j ci (ty j hj)
        exact Model.app_unary.mpr ⟨i,hj,rel⟩
      obtain ⟨_,_,hit⟩ := List.any_eq_true.mp premise
      split at hit
      next _ x _ _ _ _ v _ _ =>
        obtain ⟨elem,ty,cv,kv,cb,kb,single,law,prior⟩ := of_decide_eq_true hit
        obtain ⟨_,_,witness⟩ := List.any_eq_true.mp prior
        split at witness
        next =>
          have eq := ((f.b.stated _ _ witness ρ f.sorted z hz).2
            ⟨by rwa [KSort.subst_id],fun _ _ => by simpa only [Model.denote,KSort.subst_id] using hz⟩).2
          obtain ⟨j,unique⟩ := f.b.single _ f.sorted _
            (Checked.of_patternOK (beq_iff_eq.mp (Bool.and_eq_true_iff.mp
              (Bool.and_eq_true_iff.mp liveA).1).1) (Bool.and_eq_true_iff.mp
              (Bool.and_eq_true_iff.mp liveA).1).2).2 single
          obtain rfl := (unique i).mp left
          have step := (f.b.stated _ _ law ρ f.sorted z hz).2 i (by rwa [KSort.subst_id,ty])
          have cond : SameRegion (M.denotes (ρ.put x i) (.var x)) (M.denotes (ρ.put x i) v) := by
            intro k
            unfold Model.denotes
            rw [Model.denote_closed _ _ ρ kv cv,← eq k]
            simpa [Model.denotes,Model.denote,elem,Valuation.put] using (unique k).symm
          have rhs := ((step.2 ⟨by rwa [KSort.subst_id],cond⟩).2 z).mp
            (Model.app_unary.mpr ⟨i,(Model.elem_iff elem).mpr (by simp [Valuation.put]),rel⟩)
          obtain ⟨j,hj,h⟩ := Model.app_unary.mp rhs
          rw [Model.denote_closed _ _ ρ kb cb] at hj
          exact Model.app_unary.mpr ⟨j,hj,h⟩
        next => contradiction
      next => contradiction
    next => contradiction
  next => contradiction

theorem transfer_sound (f : Collapse.Facts ctx M ρ) (ok : transfer ctx p q = some out) :
    M.denotes ρ out z ↔ M.denotes ρ p z ∨ M.denotes ρ q z := by
  unfold transfer at ok
  split at ok
  next =>
    split at ok
    next good =>
      obtain ⟨rfl,rfl,rfl,rfl,alive,test⟩ := good
      cases Option.some.inj ok
      obtain ⟨⟨i,hi⟩,ty⟩ := Collapse.vertex_sound f alive
      constructor
      · exact fun h => .inr ⟨h.1,h.2,h.2.1,i,hi,included_sound f test (ty i hi) hi⟩
      · rintro (h|h)
        · exact False.elim (h.2.2 (included_sound f test (ty z h.1) h.1))
        · exact ⟨h.1,h.2.1⟩
    next => contradiction
  next => contradiction

theorem range_sound (f : Collapse.Facts ctx M ρ) (ok : range ctx p = some out) :
    M.denotes ρ p = M.denotes ρ out := by
  unfold range at ok
  split at ok
  next h a =>
    obtain ⟨_,_,hit⟩ := List.exists_of_findSome?_eq_some ok
    split at hit
    next =>
      split at hit
      next good =>
        cases Option.some.inj hit
        obtain ⟨prof,total,inp,outp,single,law⟩ := good
        obtain ⟨⟨i,hi⟩,typed⟩ := Collapse.vertex_sound f inp
        obtain ⟨⟨j,hj⟩,fit⟩ := Collapse.vertex_sound f outp
        have eq := ((f.b.stated _ _ law _ f.sorted j (fit j hj)).2
          (by simpa only [Model.denote,KSort.subst_id] using fit j hj)).2
        obtain ⟨v,unique⟩ := f.b.single _ f.sorted _
          (Checked.of_patternOK (beq_iff_eq.mp (Bool.and_eq_true_iff.mp
            (Bool.and_eq_true_iff.mp outp).1).1) (Bool.and_eq_true_iff.mp
            (Bool.and_eq_true_iff.mp outp).1).2).2 single
        funext z
        apply propext
        constructor
        · intro hz
          obtain ⟨k,hk,r⟩ := Model.app_unary.mp hz
          exact (eq z).mp (Model.app_unary.mpr ⟨k,by rw [Model.denote,KSort.subst_id]; exact typed k hk,r⟩)
        · intro hz
          obtain ⟨y,hy⟩ := f.total _ (Collapse.profiled prof) total [i] ⟨typed i hi,trivial⟩
          rw [Model.denotes,Model.app_unary,Head.subst_id]
          have mem := (eq y).mp (Model.app_unary.mpr
            ⟨i,by rw [Model.denote,KSort.subst_id]; exact typed i hi,by rwa [Head.subst_id]⟩)
          have same := ((unique z).mp hz).trans ((unique y).mp mem).symm
          exact ⟨i,hi,same.symm ▸ hy⟩
      next => contradiction
    next => contradiction
  next => contradiction

theorem partition_sound {a b c u : Pat}
    (live : Inhabits (M.denotes ρ a)) (inside : Included (M.denotes ρ u) (M.carrier s))
    (exhaustive : ∀ y, M.denotes ρ a y → M.denotes ρ b y ∨ M.denotes ρ c y) :
    M.denotes ρ u z ↔ M.unionOf ρ (partition s a b c u) z := by
  simp only [partition,Model.unionOf,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,
    exists_eq_left]
  constructor
  · intro hu
    have hz : M.carrier (s.subst KSort.var) z := by rw [KSort.subst_id]; exact inside z hu
    obtain ⟨y,hy⟩ := live
    by_cases left : M.denotes ρ (overlap s a b) z
    · by_cases right : M.denotes ρ (overlap s a c) z
      · exact .inr (.inl ⟨hu,left,right⟩)
      · exact .inr (.inr (.inl ⟨hu,⟨hz,right⟩,left⟩))
    · have hc := (exhaustive y hy).resolve_left fun hb => left ⟨hz,y,hy,hb⟩
      exact .inr (.inr (.inr (.inr ⟨hu,⟨hz,left⟩,hz,y,hy,hc⟩)))
  · rintro (h|h|h|h|h)
    · exact False.elim ((exhaustive z h.1).elim h.2.1.2 h.2.2.2)
    all_goals exact h.1

theorem cover_sound (f : Collapse.Facts ctx M ρ) {fs : List Pat} (ok : cover ctx fs = some out) :
    M.denotes ρ out z ↔ M.unionOf ρ fs z := by
  unfold cover at ok
  split at ok
  next =>
    obtain ⟨t,_,ok⟩ := CheckedCall.bind_some ok
    obtain ⟨pass,eq⟩ := CheckedCall.guard_some ok
    obtain ⟨rfl,rfl,typed,live,inside,law,shape⟩ := of_decide_eq_true pass
    rw [shape]
    cases Option.some.inj eq
    refine partition_sound (Collapse.vertex_sound f live).1 (Collapse.vertex_sound f inside).2 ?_
    intro y hy
    obtain ⟨i,hi,rel⟩ := Model.app_unary.mp hy
    rcases f.b.stated _ _ law _ f.sorted i ((Collapse.vertex_sound f typed).2 i hi) with l|r|no
    · exact .inl (Model.app_unary.mpr ⟨i,l,rel⟩)
    · exact .inr (Model.app_unary.mpr ⟨i,r,rel⟩)
    · contradiction
  next => contradiction

end KoreLean.Rulings.Cut
