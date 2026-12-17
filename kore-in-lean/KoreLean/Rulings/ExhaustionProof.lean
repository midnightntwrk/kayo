import KoreLean.Rulings.Exhaustion
import KoreLean.Rulings.SeparationProof

namespace KoreLean.Rulings.Exhaustion
open Exec Exec.Refute Exec.Normalize Exec.Guards OneElement

variable {ctx : Context} {M : Model} {s : KSort} {c : Choice} {ρ : Valuation M}
  {std : Standard} {u : Formula → Nat} {z : M.Val}

theorem case_sound (b : Basis ctx M) (text : ModelsText std ctx.sig c u M)
    (ext : ExtendsReadings c ctx.readings) (sorted : ρ.Sorted ctx.sig KSort.var)
    {a out : KSort} {f g : Head} {denied : Pat} {k : Case}
    (ok : k.check ctx s a out f denied g = true) (hz : M.carrier s z) {y : M.Val}
    (hy : M.carrier a y) {xs : List M.Val} (typed : M.TypedArgs (k.args.map Var.ty) xs)
    (made : M.rel g xs y) :
    ∀ t, M.denotes ρ k.value t → M.rel f [y] t := by
  simp only [Case.check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.not_eq_true',
    List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨law,shape⟩,nodup⟩,elem⟩,ty⟩,elems⟩,live⟩,closed⟩,_⟩ := ok
  obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nodup
  have typed' : M.TypedArgs (Written.argumentSorts KSort.var k.args) xs := by
    have same : Written.argumentSorts KSort.var k.args = k.args.map Var.ty := by
      simp only [Written.argumentSorts,KSort.subst_id]
    rw [same]
    exact typed
  obtain ⟨η,hη,vals,_⟩ := Written.assign (σ := KSort.var) sorted distinct typed'
  have hν : (η.put k.point y).Sorted ctx.sig KSort.var :=
    hη.put (by rw [KSort.subst_id,ty]; exact hy)
  have holds := read_sound text ext law hν hz
  rw [shape] at holds
  have top : M.carrier (s.subst KSort.var) z := by rwa [KSort.subst_id]
  have app : M.denote KSort.var (η.put k.point y) (.app g (k.args.map Pat.var)) y := by
    refine (Written.app_iff (σ := KSort.var) (fun v hv => elems v hv)).mpr ?_
    rw [Head.subst_id,Written.map_put η fresh,vals]
    exact made
  have here : M.denote KSort.var (η.put k.point y) (.var k.point) y := by
    simp [Model.denote,elem,Valuation.put]
  obtain ⟨_,same⟩ := holds.2 ⟨top,⟨top,y,here,app⟩,top⟩
  intro t value
  simp only [vertex,Bool.and_eq_true,beq_iff_eq] at live
  have inside := Model.Sorted.of_patternOK b.model live.1.2 live.1.1 sorted t value
  rw [Model.denotes,Model.denote_closed KSort.var ρ (η.put k.point y)
    (P1.binderKinds_of_patternOK live.1.2) closed] at value
  obtain ⟨j,hj,rel⟩ := Model.app_unary.mp ((same t).mpr ⟨value,by
    simpa [Model.denote,KSort.subst_id] using inside⟩)
  rw [Head.subst_id] at rel
  have at_y : j = y := by simpa [Model.denote,elem,Valuation.put] using hj
  exact at_y ▸ rel

theorem impossible (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (text : ModelsText std ctx.sig c u M) (ext : ExtendsReadings c ctx.readings)
    (sorted : ρ.Sorted ctx.sig KSort.var) {w : Found} (ok : w.check ctx = true) : False := by
  simp only [Found.check,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨law,shape⟩,elem⟩,cover⟩,denied⟩,closed⟩,cases⟩,tail⟩ := ok
  obtain ⟨z,hz⟩ := b.model.nonempty _ (read_known law)
  have holds := read_sound text ext law sorted hz
  rw [shape] at holds
  have top : M.carrier (w.sort.subst KSort.var) z := by rwa [KSort.subst_id]
  have deny {p : Pat} (check : Quantified.empty ctx w.sort p = true) : ¬ M.denotes ρ p z := by
    simp only [Quantified.empty,Bool.and_eq_true,beq_iff_eq] at check
    obtain ⟨⟨cp,tp⟩,void⟩ := check
    rw [(Normalize.normalize b sep eqs _ _ (Checked.of_patternOK tp cp)).meaning ρ sorted]
    exact voidPattern_sound _ void M KSort.var ρ z
  have none : ¬ M.denotes ρ w.body z := by
    rintro ⟨y,hy,_,same⟩
    rw [KSort.subst_id] at hy
    rcases eqs.covers _ _ (List.contains_iff_mem.mp cover) y hy with bad|⟨op,⟨member,profile⟩,_,made⟩
    · exact bad
    obtain ⟨k,_,test⟩ := List.any_eq_true.mp (List.all_eq_true.mp cases _ member)
    obtain ⟨args,test⟩ := Bool.and_eq_true_iff.mp test
    rw [profile.1] at args
    simp only [Option.any_some,beq_iff_eq] at args
    obtain ⟨xs,typed,rel⟩ := made
    have value := case_sound b text ext sorted test hz hy (args ▸ typed) rel
    simp only [Case.check,Bool.and_eq_true] at test
    obtain ⟨⟨⟨_,live⟩,_⟩,dis⟩ := test
    have left := checkedAt_sound (ctx := ctx) (s := w.out) (p := k.value) (by
      simp only [vertex,Bool.and_eq_true] at live
      simp only [checkedAt,Bool.and_eq_true]
      exact live.1)
    have right := checkedAt_sound denied
    simp only [vertex,Bool.and_eq_true,beq_iff_eq] at live
    obtain ⟨l,hl⟩ := b.inhabited ρ sorted _ left.2 live.2
    have here : M.denote KSort.var (ρ.put w.binder y) (.var w.binder) y := by
      simp [Model.denote,elem,Valuation.put]
    have other : M.denotes ρ w.denied l := by
      rw [Model.denotes,Model.denote_closed KSort.var ρ (ρ.put w.binder y)
        (P1.binderKinds_of_patternOK (Bool.and_eq_true_iff.mp denied).2) closed]
      exact (same l).mp (Model.app_unary.mpr ⟨y,here,by rw [Head.subst_id]; exact value l hl⟩)
    rcases Bool.or_eq_true_iff.mp dis with lt|gt
    · exact sep _ _ _ left right ρ sorted lt _ hl other
    · exact sep _ _ _ right left ρ sorted gt _ other hl
  unfold Found.shape at holds
  cases h : w.consequence with
  | none =>
    rw [h] at holds
    exact none (holds.2 top)
  | some d =>
    rw [h] at holds tail
    exact deny (p := d) tail (holds.2 ⟨top,none⟩)

theorem found {host : Builtin.Host} {x : Request} {es : List Entry}
    (ok : citations host x = some es) : ∃ w : Found, w.check (Context.make x host) = true := by
  unfold citations at ok
  obtain ⟨s,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨w,hit,_⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨w,(List.find?_some hit)⟩

end KoreLean.Rulings.Exhaustion
