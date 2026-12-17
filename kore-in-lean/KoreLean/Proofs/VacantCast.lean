import KoreLean.Rulings.VacantCast
import KoreLean.Proofs.Structural.Collapse

namespace KoreLean.Rulings.VacantCast
open Exec Builtin

theorem impossible {ctx : Context} {M : Model} {ρ : Valuation M} {a c : KSort}
    {d : SymbolDecl} (f : Collapse.Facts ctx M ρ) (test : blocks ctx a c d = true)
    {x z} (hx : M.carrier a x) (rel : M.rel (injection a c).head [x] z) : False := by
  obtain ⟨ab,bc,ac,uniq,first,second,ps,ph,total,apart,mark,ty,ok⟩ := of_decide_eq_true test
  have cast := Collapse.profiled ps
  have head := Collapse.profiled ph
  obtain ⟨y,left,_⟩ := (f.b.casts.triangle _ _ _ (f.b.below _ _ first)
    (f.b.below _ _ second) uniq ab bc ac x z hx).mp rel
  have hy := f.b.model.symbols _ _ _ cast.1 cast.2 [x] ⟨hx,trivial⟩ y left
  let v := variableAt d.result
  let η := ρ.put v y
  have sorted : η.Sorted ctx.sig KSort.var :=
    f.sorted.put (by rw [KSort.subst_id]; exact hy)
  have value (u) : M.denotes η (.var v) u ↔ u = y := by
    simp [Model.denotes,Model.denote,η,v,variableAt,Valuation.put]
  obtain ⟨t,ht⟩ := f.total _ head total [y,y] ⟨hy,hy,trivial⟩
  have hit : M.denotes η (Algebra.cell ⟨d.name,[]⟩ (.var v) (.var v)) t :=
    Model.app_binary.mpr ⟨y,y,(value _).mpr rfl,(value _).mpr rfl,ht⟩
  rw [f.b.algebraic.idem _ _ mark η sorted _ ⟨ty,ok⟩ ⟨_,value⟩ ⟨_,hit⟩] at hit
  have eq := (value _).mp hit
  rw [eq] at ht
  exact f.disjoint _ _ cast head rfl apart y ⟨[x],⟨hx,trivial⟩,left⟩
    ⟨[y,y],⟨hy,hy,trivial⟩,ht⟩

theorem sound {x : Request} {std : Standard} (support : Backend.runtime.Supports std)
    (valid : P1.Answerable x) (ok : check (Context.make x (Backend.runtime.host x)) x.start = true) :
    P2 std x [] := by
  intro w hw s _ ρ sorted z
  have f := Collapse.facts support valid hw sorted
  simp only [Model.unionOf,List.not_mem_nil,false_and,exists_false, false_iff]
  rintro ⟨⟨y,hy,_⟩,_⟩
  unfold check at ok
  split at ok
  next a c p eq =>
    simp only [Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at ok
    obtain ⟨⟨ty,nodes⟩,d,_,_,test⟩ := ok
    rw [eq,Model.denotes,Model.app_unary,Head.subst_id] at hy
    obtain ⟨v,hv,rel⟩ := hy
    have typed := (f.b.sorted f.sorted (s := a) (p := p) ⟨ty,nodes⟩).inside v hv
    rw [KSort.subst_id] at typed
    exact impossible f test typed rel
  next => contradiction

end KoreLean.Rulings.VacantCast
