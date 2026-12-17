import KoreLean.Rulings.Peers
import KoreLean.Proofs.Structural.Collapse

namespace KoreLean.Rulings.Peers
open Exec Exec.Guards

variable {ctx : Context} {M : Model} {ρ : Valuation M} {s : KSort} {h : Head}
  {p q : Pat} {avoid : Option Pat}

/-- At least one equation in a nonempty family survives ordering. This
    uses the actual ranks in the model, including its unstated ranks. -/
theorem pick (f : Collapse.Facts ctx M ρ) (name : String)
    (nonempty : ctx.sig.axioms.filter (Refute.sameFamily name) ≠ []) :
    ∃ g ∈ ctx.sig.axioms.filter (Refute.sameFamily name),
      asserted g = true → CellErratum.kept ctx.sig g = true → M.Satisfies ctx.sig g := by
  obtain ⟨std,c,u,text⟩ := f.text
  let group := ctx.sig.axioms.filter (Refute.sameFamily name)
  let rank := EquationOrder.rank (std.unresolvedPriority c) u c
  cases hit : (group.map rank).min? with
  | none => exact False.elim (nonempty (List.map_eq_nil_iff.mp (List.min?_eq_none_iff.mp hit)))
  | some n =>
    obtain ⟨picked,minimal⟩ := List.min?_eq_some_iff.mp hit
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp picked
    obtain ⟨seen,same⟩ := List.mem_filter.mp hg
    refine ⟨g,hg,fun active kept => (text.sentences _ seen active kept).satisfies ?_⟩
    rintro _ _ _ ⟨lhs,⟨found,_⟩,other,listed,sibling,⟨key,_⟩,lt,_,_,eq,_⟩
    have lhsName : lhs.head.name = name := by simpa [Refute.sameFamily,found] using same
    have peer : sibling.head.name = name :=
      (show sibling.head.name = lhs.head.name from by simpa [Head.subst] using congrArg Head.name eq).trans lhsName
    have competitor : other ∈ group :=
      List.mem_filter.mpr ⟨listed,by simp [Refute.sameFamily,key,peer]⟩
    exact (Int.not_lt_of_ge (minimal _ (List.mem_map_of_mem competitor))) lt

theorem check_sound (f : Collapse.Facts ctx M ρ) (sep : Normalize.Separates ctx M)
    (ok : check ctx s h p avoid = true) :
    Inhabits (M.denotes ρ (.app h [p])) ∧
    Included (M.denotes ρ (.app h [p])) (M.carrier s) ∧
    ∀ q, avoid = some q → ∀ y, M.denotes ρ (.app h [p]) y → M.denotes ρ q y → False := by
  unfold check at ok
  obtain ⟨ty,live,closed,tc,ta,nonempty,all⟩ := of_decide_eq_true ok
  obtain ⟨g,hg,sat⟩ := pick f h.name nonempty
  have good := List.all_eq_true.mp all g hg
  unfold member at good
  dsimp only at good
  split at good
  next _ _ _ _ _ _ x _ v _ _ =>
    obtain ⟨active,kept,valid,result,elem,tx,shape,cv,vv,apart⟩ := of_decide_eq_true good
    obtain ⟨t,out,ts⟩ := (Option.any_eq_true _ _).mp result
    have eqSort := eq_of_beq ts
    obtain ⟨⟨i,hi⟩,input⟩ := Collapse.vertex_sound f live
    have ci := input i hi
    obtain ⟨⟨j,hj⟩,output⟩ := Collapse.vertex_sound f vv
    have inCall := Model.Sorted.of_patternOK f.b.model
      (Bool.and_eq_true_iff.mp tc).2 (eq_of_beq (Bool.and_eq_true_iff.mp tc).1) f.sorted
    have atArg (k) (hk : M.denotes ρ p k) (y) :
        M.rel h [k] y ↔ M.denotes ρ v y ∧ M.carrier s y := by
      have ck := input k hk
      have hx : M.carrier (x.ty.subst KSort.var) k := by rwa [KSort.subst_id,tx]
      have fact := (sat active kept).instantiate valid out (σ := fun _ => s) (fun _ _ => ty) (f.sorted.put hx) i (by rwa [eqSort])
      rw [shape] at fact
      have hci : M.carrier (s.subst KSort.var) i := by rwa [KSort.subst_id]
      have left : M.denotes (ρ.put x k) (.var x) k :=
        (Model.elem_iff elem).mpr (by simp [Valuation.put])
      have right : M.denotes (ρ.put x k) p k := by
        rw [Model.denotes,Model.denote_closed _ _ ρ
          (P1.binderKinds_of_patternOK (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp live).1).2) closed]
        exact hk
      have eq := ((fact.2 ⟨hci,⟨hci,k,left,right⟩,hci⟩).2 y)
      change M.denote KSort.var _ (.app h [.var x]) y ↔
        M.denote KSort.var _ v y ∧ M.carrier (s.subst KSort.var) y at eq
      rw [Model.app_unary,Head.subst_id,Model.denote_closed _ _ ρ
        (P1.binderKinds_of_patternOK (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp vv).1).2) cv,
        KSort.subst_id] at eq
      simpa only [Model.elem_iff elem,Valuation.put,beq_self_eq_true,ite_true,exists_eq_left,Model.denotes] using eq
    refine ⟨⟨j,Model.app_unary.mpr ⟨i,hi,by rw [Head.subst_id]; exact (atArg i hi j).mpr ⟨hj,output j hj⟩⟩⟩,
      inCall,?_⟩
    rintro q rfl y app arg
    obtain ⟨k,hk,rel⟩ := Model.app_unary.mp app
    rw [Head.subst_id] at rel
    exact sep _ _ _ (Refute.checkedAt_sound (Bool.and_eq_true_iff.mp vv).1)
      (Refute.checkedAt_sound ta) ρ f.sorted apart y ((atArg k hk y).mp rel).1 arg
  next => contradiction

theorem reduce_sound (f : Collapse.Facts ctx M ρ) (sep : Normalize.Separates ctx M)
    (ok : reduce ctx p = some q) : M.denotes ρ p = M.denotes ρ q := by
  unfold reduce at ok
  split at ok
  next =>
    split at ok
    next pass =>
      cases Option.some.inj ok
      obtain ⟨_,inside,no⟩ := check_sound f sep pass
      funext y
      exact propext ⟨fun h => h.1,fun h =>
        ⟨h,by rw [KSort.subst_id]; exact inside _ h,no _ rfl y h⟩⟩
    next => contradiction
  next =>
    split at ok
    next pass =>
      cases Option.some.inj ok
      obtain ⟨rfl,typed,pass⟩ := pass
      have live := (check_sound f sep pass).1
      funext y
      exact propext ⟨fun h => h.1,fun h =>
        ⟨h,(f.b.sorted f.sorted (Refute.checkedAt_sound typed)).inside y h,live⟩⟩
    next => contradiction
  next => contradiction

end KoreLean.Rulings.Peers
