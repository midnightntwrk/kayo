import KoreLean.Rulings.ProjectionDomain
import KoreLean.Proofs.Alternatives
import KoreLean.Proofs.Generated.PlainRuntime

namespace KoreLean.Rulings.ProjectionDomain
open Exec Exec.Refute Exec.Normalize Exec.Guards

theorem witness {ctx : Context} {es} (ok : citations ctx = some es) :
    ∃ i, check ctx i = true ∧ es = provenance ctx i := by
  unfold citations at ok
  obtain ⟨_,ok⟩ := Builtin.CheckedCall.guard_some ok
  obtain ⟨i,found,result⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨i,List.find?_some found,(Option.some.inj result).symm⟩

theorem contradiction_of_check {std : Standard} (laws : Backend.runtime.Supports std)
    {x : Request} (valid : P1.Answerable x) {i : Instance}
    (checked : check (Context.make x (Backend.runtime.host x)) i = true) : ¬ P3 std x := by
  unfold check at checked
  split at checked
  next s t d r a u call t2 v k t3 p q shape =>
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',Separation.grounded] at checked
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,_⟩,_⟩,⟨src,ok⟩⟩,cc⟩,live⟩,vp⟩,cq⟩,apart⟩ := checked
    obtain ⟨_,mem,same⟩ := List.any_eq_true.mp src
    rintro ⟨M,c,u,ext,lawful⟩
    let w : Frame := ⟨std,x.signature,c,M,u⟩
    have hw : w.Realizes std x := ⟨rfl,rfl,ext,lawful⟩
    have b := Backend.runtime_sound.basis laws valid w hw
    obtain ⟨_,_,known⟩ := valid.start_sort
    obtain ⟨z,_⟩ := b.model.nonempty _ known
    obtain ⟨ρ,sorted⟩ := valuation_exists b.model KSort.var z
    obtain ⟨y,hy⟩ := instance_holds b lawful.text sorted (of_decide_eq_true same ▸ mem) ok
    rw [shape] at hy
    have eq := (hy.2 hy.1).2 y
    have sep := separates valid hw b.tokens
    have norm := Normalize.normalize b sep (indexes valid hw) _ _ (checkedAt_sound cc)
    have hit := b.inhabited ρ sorted _ norm.checked.2 live
    rw [← norm.meaning ρ sorted] at hit
    obtain ⟨j,hj,h⟩ := eq.mp ⟨hy.1,hit⟩
    have η := sorted.put (x := v) hj
    have cp := checkedAt_sound (Bool.and_eq_true_iff.mp vp).1
    obtain ⟨i,hi⟩ := b.inhabited _ η p cp.2 (Bool.and_eq_true_iff.mp vp).2
    exact sep k p q cp (checkedAt_sound cq) _ η apart i hi ((h.2 i).mp hi)
  next => contradiction

end KoreLean.Rulings.ProjectionDomain
