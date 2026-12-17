import KoreLean.Rulings.SinglePoint
import KoreLean.Rulings.SeparationProof

namespace KoreLean.Rulings.SinglePoint
open Exec Exec.Refute Exec.Normalize Exec.Guards OneElement

variable {ctx : Context} {M : Model} {r k out : KSort} {c : Choice} {ρ : Valuation M}
  {std : Standard} {u : Formula → Nat} {z : M.Val}

/-- The function's values at the arm's element are the arm's term's. -/
theorem arm_sound (b : Basis ctx M) (text : ModelsText std ctx.sig c u M)
    (ext : ExtendsReadings c ctx.readings) (sorted : ρ.Sorted ctx.sig KSort.var)
    {f : Head} {a : Arm} (ok : a.check ctx r k out f = true) :
    ∃ n, M.carrier k n ∧ ∀ t, M.rel f [n] t ↔ M.denotes ρ a.value t := by
  simp only [Arm.check,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨law,shape⟩,elem⟩,ty⟩,place⟩,closed⟩,alive⟩,live⟩,fixed⟩ := ok
  obtain ⟨z,hz⟩ := b.model.nonempty _ (read_known law)
  have hc := checkedAt_sound place
  obtain ⟨n,hn⟩ := b.inhabited ρ sorted _ hc.2 alive
  have cn : M.carrier k n := Model.Sorted.of_patternOK b.model (Bool.and_eq_true_iff.mp place).2
    (eq_of_beq (Bool.and_eq_true_iff.mp place).1) sorted n hn
  refine ⟨n,cn,?_⟩
  have hη : (ρ.put a.point n).Sorted ctx.sig KSort.var :=
    sorted.put (by rw [KSort.subst_id,ty]; exact cn)
  have holds := read_sound text ext law hη hz
  rw [shape] at holds
  have top : M.carrier (r.subst KSort.var) z := by rwa [KSort.subst_id]
  have here : M.denote KSort.var (ρ.put a.point n) (.var a.point) n := by
    simp [Model.denote,elem,Valuation.put]
  have inside : M.denote KSort.var (ρ.put a.point n) a.place n := by
    rw [Model.denote_closed KSort.var _ ρ
      (P1.binderKinds_of_patternOK (Bool.and_eq_true_iff.mp place).2) closed]
    exact hn
  obtain ⟨_,same⟩ := holds.2 ⟨top,⟨top,n,here,inside⟩,top⟩
  simp only [vertex,Bool.and_eq_true,beq_iff_eq] at live
  have moved : M.denote KSort.var (ρ.put a.point n) a.value = M.denotes ρ a.value :=
    Model.denote_closed KSort.var _ ρ (P1.binderKinds_of_patternOK live.1.2) fixed
  intro t
  constructor
  · intro rel
    have hit := (same t).mp (Model.app_unary.mpr ⟨n,here,by rwa [Head.subst_id]⟩)
    rw [← moved]
    exact hit.1
  · intro value
    have inside := Model.Sorted.of_patternOK b.model live.1.2 live.1.1 sorted t value
    rw [← moved] at value
    obtain ⟨j,hj,rel⟩ := Model.app_unary.mp ((same t).mpr ⟨value,by
      simpa [Model.denote,KSort.subst_id] using inside⟩)
    rw [Head.subst_id] at rel
    have at_n : j = n := by simpa [Model.denote,elem,Valuation.put] using hj
    exact at_n ▸ rel

theorem impossible (b : Basis ctx M) (sep : Separates ctx M)
    (text : ModelsText std ctx.sig c u M) (ext : ExtendsReadings c ctx.readings)
    (sorted : ρ.Sorted ctx.sig KSort.var) {w : Found} (ok : w.check ctx = true) : False := by
  simp only [Found.check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨bound,first⟩,second⟩,dis⟩ := ok
  have one := limited b text sorted bound
  obtain ⟨n,cn,left⟩ := arm_sound b text ext sorted first
  obtain ⟨m,cm,right⟩ := arm_sound b text ext sorted second
  obtain rfl := one n m cn cm
  have checked {a : Arm} (good : a.check ctx w.sort w.first.point.ty w.out w.function = true) :
      Checked ctx.sig [] w.out a.value ∧ ctx.inhabited a.value = true := by
    simp only [Arm.check,vertex,Bool.and_eq_true,beq_iff_eq] at good
    exact ⟨Checked.of_patternOK good.1.2.1.1 good.1.2.1.2,good.1.2.2⟩
  obtain ⟨l,hl⟩ := b.inhabited ρ sorted _ (checked first).1.2 (checked first).2
  have other := (right l).mp ((left l).mpr hl)
  rcases Bool.or_eq_true_iff.mp (Apartness.sound dis) with lt|gt
  · exact sep _ _ _ (checked first).1 (checked second).1 ρ sorted lt _ hl other
  · exact sep _ _ _ (checked second).1 (checked first).1 ρ sorted gt _ other hl

theorem found {host : Builtin.Host} {x : Request} {es : List Entry}
    (ok : citations host x = some es) : ∃ w : Found, w.check (Context.make x host) = true := by
  unfold citations at ok
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨w,hit,_⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨w,List.find?_some hit⟩

end KoreLean.Rulings.SinglePoint
