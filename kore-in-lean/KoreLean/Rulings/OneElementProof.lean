import KoreLean.Rulings.OneElement
import KoreLean.Proofs.Alternatives

namespace KoreLean.Rulings.OneElement
open Exec Exec.Refute Exec.Normalize Exec.Guards

variable {ctx : Context} {M : Model} {s : KSort} {c : Choice} {ρ : Valuation M}
  {std : Standard} {u : Formula → Nat} {z : M.Val}

theorem read_sound (text : ModelsText std ctx.sig c u M)
    (ext : ExtendsReadings c ctx.readings) {f : Formula} (ok : read ctx s f = true)
    {η : Valuation M} (sorted : η.Sorted ctx.sig KSort.var) (hz : M.carrier s z) :
    M.denotes η (f.body.instantiate fun _ => s) z := by
  simp only [read,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨mem,active⟩,ret⟩,direct⟩,good⟩,ty⟩,out⟩ := ok
  obtain ⟨g,hg,eq⟩ := List.any_eq_true.mp mem
  have sat := (text.sentences f (of_decide_eq_true eq ▸ hg) active
    (CellErratum.kept_of_retained ret)).direct ext direct
  cases result : ctx.sig.result? f.body with
  | none => simp [result] at out
  | some t =>
    have same : t.subst (fun _ => s) = s := by simpa [result] using out
    exact sat.instantiate good result (fun _ _ => ty) sorted _ (same.symm ▸ hz)

theorem read_known {f : Formula} (ok : read ctx s f = true) : ctx.sig.sortOK [] s = true := by
  simp only [read,Bool.and_eq_true] at ok
  exact ok.1.2

/-- The law's conclusion at a valuation whose point is in the premise's term. -/
theorem law_sound {η : Valuation M} {t : KSort} {x key : Var} {place side : Pat}
    (holds : M.denotes η (law s t x place side key) z) (hz : M.carrier s z)
    (elem : x.isSet = false) (free : key.isSet = false)
    (inside : M.denote KSort.var η place (η.elem x)) :
    ∀ v, M.denote KSort.var η side v ↔ v = η.elem key ∧ M.carrier t v := by
  have top : M.carrier (s.subst KSort.var) z := by rwa [KSort.subst_id]
  have here : M.denote KSort.var η (.var x) (η.elem x) := by simp [Model.denote,elem]
  obtain ⟨_,same⟩ := holds.2 ⟨top,⟨top,_,here,inside⟩,top⟩
  intro v
  rw [same v]
  simp [Model.denote,Model.binary,free,KSort.subst_id]

theorem unanchored_sound (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (text : ModelsText std ctx.sig c u M) (ext : ExtendsReadings c ctx.readings)
    (sorted : ρ.Sorted ctx.sig KSort.var) {f : Formula} (ok : unanchored ctx s f = true) :
    Unique M s := by
  unfold unanchored at ok
  split at ok
  next _ _ _ _ _ _ _ x place _ _ _ side _ key _ _ =>
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',bne_iff_ne,elemVar] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨shape,written⟩,ty,free⟩,elem⟩,ne⟩,checked⟩,closed⟩,live⟩,absent⟩,good⟩ := ok
    obtain ⟨z,hz⟩ := b.model.nonempty _ (read_known written)
    simp only [vertex,Bool.and_eq_true,beq_iff_eq] at live
    obtain ⟨⟨out,valid⟩,alive⟩ := live
    obtain ⟨e,he⟩ := b.inhabited ρ sorted _ (Checked.of_patternOK out valid).2 alive
    have ce := Model.Sorted.of_patternOK b.model valid out sorted e he
    have at_key (y : M.Val) (hy : M.carrier s y) :
        ∀ v, M.denote KSort.var ((ρ.put key y).put x e) side v ↔ v = y ∧ M.carrier s v := by
      have hν : ((ρ.put key y).put x e).Sorted ctx.sig KSort.var :=
        (sorted.put (by rw [KSort.subst_id,ty]; exact hy)).put (by rw [KSort.subst_id]; exact ce)
      have holds := read_sound text ext written hν hz
      rw [shape] at holds
      have value : ((ρ.put key y).put x e).elem key = y := by
        simp [Valuation.put,Ne.symm ne]
      have point : ((ρ.put key y).put x e).elem x = e := by simp [Valuation.put]
      have inside : M.denote KSort.var ((ρ.put key y).put x e) place
          (((ρ.put key y).put x e).elem x) := by
        rw [point]
        have moved := (Normalize.normalize b sep eqs _ _ (checkedAt_sound checked)).meaning _ hν
        rw [Model.denotes,Model.denotes] at moved
        rw [moved,Model.denote_closed KSort.var _ ρ (P1.binderKinds_of_patternOK valid) closed]
        exact he
      have all := law_sound holds hz elem free inside
      rwa [value] at all
    intro a d ha hd
    have left := (at_key a ha a).mpr ⟨rfl,ha⟩
    rw [Model.coincidence KSort.var _ ((ρ.put key d).put x e) side
      (P1.binderKinds_of_patternOK good) (by
        intro v hv
        have other : v ≠ key := fun same => by
          rw [same] at hv
          exact Bool.false_ne_true (absent.symm.trans (List.contains_iff_mem.mpr hv))
        unfold Valuation.SameAt
        split
        · rfl
        · simp [Valuation.put,other])] at left
    exact ((at_key d hd a).mp left).1
  next => contradiction

theorem keyed_sound (b : Basis ctx M)
    (mono : ∀ f : Operation, Written.Profiled ctx.sig f → ctx.injective f.head = true → M.Injective f)
    (text : ModelsText std ctx.sig c u M) (ext : ExtendsReadings c ctx.readings)
    (sorted : ρ.Sorted ctx.sig KSort.var) {f : Formula} (ok : keyed ctx s f = true) :
    Unique M s := by
  unfold keyed at ok
  split at ok
  next _ _ _ _ _ _ _ z g y _ _ _ side _ _ _ _ =>
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',bne_iff_ne,elemVar] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨shape,written⟩,ty,free⟩,elem⟩,ne⟩,profile⟩,sorts⟩,inj⟩,_⟩,checked⟩,alive⟩,closed⟩,good⟩ := ok
    obtain ⟨w,hw⟩ := b.model.nonempty _ (read_known written)
    have hc := checkedAt_sound checked
    have one := mono ⟨g,[s],z.ty⟩ ⟨profile,sorts⟩ inj
    have at_key (a : M.Val) (ha : M.carrier s a) :
        ∃ k, M.carrier z.ty k ∧ M.rel g [a] k ∧ ∀ v, M.denotes ρ side v ↔ v = k ∧ M.carrier z.ty v := by
      have hη : (ρ.put y a).Sorted ctx.sig KSort.var :=
        sorted.put (by rw [KSort.subst_id,ty]; exact ha)
      obtain ⟨k,hk⟩ := b.inhabited _ hη _ hc.2 alive
      have ck := Model.Sorted.of_patternOK b.model (Bool.and_eq_true_iff.mp checked).2
        (eq_of_beq (Bool.and_eq_true_iff.mp checked).1) hη k hk
      have hν : ((ρ.put y a).put z k).Sorted ctx.sig KSort.var :=
        hη.put (by rw [KSort.subst_id]; exact ck)
      have holds := read_sound text ext written hν hw
      rw [shape] at holds
      have point : ((ρ.put y a).put z k).elem z = k := by simp [Valuation.put]
      have arg : ((ρ.put y a).put z k).elem y = a := by simp [Valuation.put,Ne.symm ne]
      obtain ⟨j,hj,rel⟩ := Model.app_unary.mp hk
      rw [Head.subst_id] at rel
      have at_a : j = a := by simpa [Model.denote,free,Valuation.put] using hj
      have inside : M.denote KSort.var ((ρ.put y a).put z k) (.app g [.var y])
          (((ρ.put y a).put z k).elem z) := by
        rw [point]
        refine Model.app_unary.mpr ⟨a,by simp [Model.denote,free,arg],?_⟩
        rw [Head.subst_id]
        exact at_a ▸ rel
      have all := law_sound holds hw elem elem inside
      rw [point,Model.denote_closed KSort.var _ ρ (P1.binderKinds_of_patternOK good) closed] at all
      exact ⟨k,ck,at_a ▸ rel,all⟩
    intro a d ha hd
    obtain ⟨k,ck,relA,sideA⟩ := at_key a ha
    obtain ⟨l,_,relD,sideD⟩ := at_key d hd
    have same : k = l := ((sideD k).mp ((sideA k).mpr ⟨rfl,ck⟩)).1
    have args := one [a] [d] ⟨ha,trivial⟩ ⟨hd,trivial⟩ k relA (same ▸ relD)
    exact List.head_eq_of_cons_eq args
  next => contradiction

theorem collapses_sound (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (mono : ∀ f : Operation, Written.Profiled ctx.sig f → ctx.injective f.head = true → M.Injective f)
    (text : ModelsText std ctx.sig c u M) (ext : ExtendsReadings c ctx.readings)
    (sorted : ρ.Sorted ctx.sig KSort.var) (ok : collapses ctx s = true) : Unique M s := by
  obtain ⟨f,_,test⟩ := List.any_eq_true.mp ok
  rcases Bool.or_eq_true_iff.mp test with loose|key
  · exact unanchored_sound b sep eqs text ext sorted loose
  · exact keyed_sound b mono text ext sorted key

end KoreLean.Rulings.OneElement
