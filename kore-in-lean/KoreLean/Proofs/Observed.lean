import KoreLean.Rulings.Observed
import KoreLean.Proofs.Structural.Collapse

namespace KoreLean.Rulings.Observed
open Exec

variable {ctx : Context} {M : Model} {ρ : Valuation M} {a out : Pat} {s : KSort} {h : Head}

theorem cancel_sound (f : Collapse.Facts ctx M ρ) (ok : cancel ctx a = some out) :
    M.denotes ρ a = M.denotes ρ out := by
  unfold cancel at ok
  split at ok
  next =>
    split at ok
    next good =>
      obtain ⟨elem,ty,profile,inj,left,one,cp,cq,kq,live,law,shape⟩ := good
      cases Option.some.inj ok
      rw [shape]
      have l := Refute.checkedAt_sound (Bool.and_eq_true_iff.mp left).1
      obtain ⟨i,hi⟩ := f.b.single ρ f.sorted _ l.2 one
      have hit := (hi i).mpr rfl
      have ci := (Collapse.vertex_sound f left).2 i hit
      have mono := f.b.injective _ (Collapse.profiled profile) inj
      funext z
      apply propext
      refine ⟨fun hz => hz.1,fun hz => ?_⟩
      have cz := (Collapse.vertex_sound f live).2 z hz
      have eq := (f.b.stated _ _ law ρ f.sorted z cz).2
      refine ⟨hz,⟨by rwa [KSort.subst_id],?_⟩,by rwa [KSort.subst_id],i,
        (eq i).mp ⟨by rwa [Model.denote,KSort.subst_id],hit⟩⟩
      rintro ⟨_,u,j,cj,first,second,cu,no⟩
      rw [KSort.subst_id,ty] at cj
      obtain ⟨m,hm,r⟩ := Model.app_unary.mp first
      obtain ⟨n,hn,r'⟩ := Model.app_unary.mp second
      rw [Head.subst_id] at r r'
      rw [Model.denote_closed _ _ ρ kq cq] at hn
      have nj := (hi n).mp ((eq n).mpr hn).2
      have mj := (Model.elem_iff elem).mp hm
      simp only [Valuation.put,beq_self_eq_true,ite_true] at mj
      subst m n
      have ji := (List.cons.inj (mono [j] [i] ⟨cj,trivial⟩ ⟨ci,trivial⟩ u r r')).1
      subst j
      refine no ⟨cu,fun y => ?_⟩
      rw [Model.denote_closed _ _ ρ (P1.binderKinds_of_nodes l.2) cp,Model.elem_iff elem]
      simpa only [Model.denotes,Valuation.put,beq_self_eq_true,ite_true] using hi y
    next => contradiction
  next => contradiction

theorem identity_sound (f : Collapse.Facts ctx M ρ) (ok : identity ctx s h = true)
    (i) (hi : M.carrier s i) (z) : M.rel h [i] z ↔ z = i := by
  obtain ⟨_,_,hit⟩ := List.any_eq_true.mp ok
  split at hit
  next _ _ _ y _ =>
    obtain ⟨elem,ty,law⟩ := of_decide_eq_true hit
    have step := f.b.stated _ _ law
    simpa only [Model.app_unary,Head.subst_id,Model.elem_iff elem,Valuation.put,beq_self_eq_true,ite_true,exists_eq_left] using
      (step _ (f.sorted.put (x := y) (by rw [KSort.subst_id,ty]; exact hi)) i hi).2 z
  next => contradiction

theorem erase_sound (f : Collapse.Facts ctx M ρ) {fs : List Pat} (ok : erase ctx fs = true)
    (z) : M.unionOf ρ [] z ↔ M.unionOf ρ fs z := by
  unfold erase at ok
  split at ok
  next s p _ _ x q =>
    obtain ⟨_,_,hit⟩ := List.any_eq_true.mp ok
    split at hit
    next =>
      obtain ⟨_,good,left,cp,right,ident,l,r⟩ := of_decide_eq_true hit
      simp only [Model.unionOf,List.mem_singleton,List.not_mem_nil,false_and,exists_false,
        exists_eq_left,false_iff]
      rintro ⟨hz,_,no⟩
      have cz := (Collapse.vertex_sound f left).2 z hz
      have typed := (f.sorted x (by rwa [KSort.subst_id])).1
      have sorted := f.sorted.put (x := x) typed
      have same := ((f.b.stated _ _ r _ sorted z cz).2 z).mpr
        (((f.b.stated _ _ l _ sorted z cz).2 z).mp (Model.app_unary.mpr
          ⟨z,by rw [Model.denote_closed _ _ ρ (P1.binderKinds_of_nodes
            (Refute.checkedAt_sound (Bool.and_eq_true_iff.mp left).1).2) cp]; exact hz,
            by rw [Head.subst_id]; exact (identity_sound f ident z cz z).mpr rfl⟩))
      obtain ⟨y,hy,rel⟩ := Model.app_unary.mp same
      rw [Head.subst_id] at rel
      have cy := f.b.model.of_patternOK (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp right).1).2
        (beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp right).1).1) sorted _ hy
      have eq := (identity_sound f ident y cy z).mp rel
      exact no ⟨_,typed,eq.symm ▸ hy⟩
    next => contradiction
  next => contradiction

end KoreLean.Rulings.Observed
