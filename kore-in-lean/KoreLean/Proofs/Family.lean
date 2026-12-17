import KoreLean.Proofs.Structural.Collapse
import KoreLean.Rulings.Family

namespace KoreLean.Rulings.Family
open Exec

variable {x : Request} {host : Builtin.Host} {M : Model} {c : Choice} {ρ : Valuation M}
  {a s : KSort} {p g : Head} {ts us : List KSort} {z : M.Val}

private theorem applied (valid : P1.Answerable x) (ext : ExtendsReadings c x.readings)
    (laws : Laws x.signature c M) (ok : enabled (Context.make x host) a s = true)
    (siteOk : site x.signature a s p g ts us = true) :
    M.Disjoint (injection a s) ⟨p,ts,s⟩ ∧
    (ts = [a] → us = [s] → ∀ i j z, M.carrier a i → M.carrier s j →
      M.rel p [i] z → M.rel g [j] z → ∃ k, M.carrier a k ∧ M.rel (injection a s).head [k] j) := by
  simp only [enabled,Separation.edge,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨_,lt⟩,no⟩,_⟩,_⟩,mode⟩,choice⟩ := ok
  have fixed : Context.GroundEdges (Context.make x host) := (Bool.and_eq_true_iff.mp lt).1
  exact laws a s (Context.strictlyBelow_sound valid lt)
    (fun le => Bool.false_ne_true (no.symm.trans (List.contains_iff_mem.mpr
      ((Context.lower_iff valid fixed).mpr le))))
    (ext.of_selected mode) (choice.imp ext.of_selected ext.of_selected) _ _ _ _ siteOk

private theorem apart (valid : P1.Answerable x) (ext : ExtendsReadings c x.readings)
    (laws : Laws x.signature c M) (ok : member (Context.make x host) a s p ts us = true) :
    M.Disjoint (injection a s) ⟨p,ts,s⟩ := by
  obtain ⟨yes,someSite⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,_,test⟩ := List.any_eq_true.mp someSite
  exact (applied valid ext laws yes test).1

private theorem typed {ctx : Context} (f : Collapse.Facts ctx M ρ)
    (ok : Collapse.profile ctx p [a] s = true) {i}
    (hi : M.carrier a i) (rel : M.rel p [i] z) : M.carrier s z := by
  have h := Collapse.profiled ok
  exact f.b.model.symbols _ _ _ h.1 h.2 [i] ⟨hi,trivial⟩ _ rel

private theorem outside_sound (valid : P1.Answerable x) (ext : ExtendsReadings c x.readings)
    (laws : Laws x.signature c M) (f : Collapse.Facts (Context.make x host) M ρ)
    {u v} (ok : outside (Context.make x host) s u v = true)
    (left : M.denotes ρ u z) (right : M.denotes ρ v z) : False := by
  unfold outside at ok
  split at ok
  · obtain ⟨rfl,live,mem⟩ := of_decide_eq_true ok
    obtain ⟨i,hi,cast⟩ := Model.app_unary.mp right
    rw [Head.subst_id] at cast
    have rel := Model.app_nullary.mp left
    rw [Head.subst_id] at rel
    exact apart valid ext laws mem z ⟨[i],⟨(Collapse.vertex_sound f live).2 _ hi,trivial⟩,cast⟩
      ⟨[],trivial,rel⟩
  · obtain ⟨rfl,rfl,rfl,elem,live,mem⟩ := of_decide_eq_true ok
    obtain ⟨i,hi,cast⟩ := Model.app_unary.mp left
    rw [Head.subst_id] at cast
    obtain ⟨j,hj,r⟩ := right
    rw [KSort.subst_id] at hj
    obtain ⟨k,hk,rel⟩ := Model.app_unary.mp r
    rw [Head.subst_id] at rel
    simp [Model.denote,elem,Valuation.put] at hk
    subst k
    exact apart valid ext laws mem z ⟨[i],⟨(Collapse.vertex_sound f live).2 _ hi,trivial⟩,cast⟩
      ⟨[j],⟨hj,trivial⟩,rel⟩
  · obtain ⟨rfl,elem,rfl,prof,mono,live,inner,gp,pp,jp,ap,sep,on,siteOk⟩ := of_decide_eq_true ok
    obtain ⟨v,hv,l⟩ := Model.app_unary.mp left
    obtain ⟨j,hj,wide⟩ := Model.app_unary.mp hv
    obtain ⟨k,hk,cast⟩ := Model.app_unary.mp hj
    obtain ⟨i,hi,r⟩ := right
    rw [KSort.subst_id] at hi
    obtain ⟨u,hu,r⟩ := Model.app_unary.mp r
    obtain ⟨w,hw,narrow⟩ := Model.app_unary.mp hu
    simp [Model.denote,elem,Valuation.put] at hw
    subst w
    rw [Head.subst_id] at cast narrow wide l r
    have cj := (Collapse.vertex_sound f inner).2 _ hj
    have eq := f.b.injective _ (Collapse.profiled prof) mono [v] [u]
      ⟨typed f gp cj wide,trivial⟩ ⟨typed f pp hi narrow,trivial⟩ z l r
    cases (List.cons.inj eq).1
    obtain ⟨m,cm,other⟩ := (applied valid ext laws on siteOk).2 rfl rfl _ _ _ hi cj narrow wide
    exact f.disjoint _ _ (Collapse.profiled jp) (Collapse.profiled ap) rfl sep j
      ⟨[k],⟨(Collapse.vertex_sound f live).2 _ hk,trivial⟩,cast⟩ ⟨[m],⟨cm,trivial⟩,other⟩
  · contradiction

theorem sound (valid : P1.Answerable x) (ext : ExtendsReadings c x.readings)
    (laws : Laws x.signature c M) (f : Collapse.Facts (Context.make x host) M ρ)
    {fs out} (ok : reduce (Context.make x host) fs = some out) (z) :
    M.unionOf ρ [out] z ↔ M.unionOf ρ fs z := by
  unfold reduce at ok
  split at ok <;> try contradiction
  all_goals
    try dsimp only at ok
    split at ok <;> try contradiction
    cases Option.some.inj ok
    simp [Model.unionOf]
  · rename_i test
    simp only [Bool.and_eq_true,beq_iff_eq] at test
    obtain ⟨⟨rfl,live⟩,apart⟩ := test
    exact ⟨fun l => ⟨l,by rw [KSort.subst_id]; exact (Collapse.vertex_sound f live).2 _ l,
      outside_sound valid ext laws f apart l⟩,fun h => h.1⟩
  · rename_i test
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at test
    obtain ⟨⟨⟨rfl,live⟩,apart⟩,shape⟩ := test
    constructor
    · intro l
      exact .inl ⟨l,by rw [KSort.subst_id]; exact (Collapse.vertex_sound f live).2 _ l,
        outside_sound valid ext laws f apart l⟩
    · rintro (h|⟨_,h⟩)
      · exact h.1
      rcases shape with rfl|rfl
      · obtain ⟨_,y,l,r⟩ := h
        exact False.elim (outside_sound valid ext laws f apart l r)
      · obtain ⟨_,_,y,l,r⟩ := h
        exact False.elim (outside_sound valid ext laws f apart l r)

end KoreLean.Rulings.Family
