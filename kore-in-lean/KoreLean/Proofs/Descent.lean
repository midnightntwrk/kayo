import KoreLean.Rulings.Descent
import KoreLean.Proofs.Structural.Collapse

namespace KoreLean.Rulings.Descent
open Exec Builtin Collections

variable {ctx : Context} {M : Model} {ρ : Valuation M}
  {t u a b : KSort} {d e h pos p q : Head}

theorem onto (f : Collapse.Facts ctx M ρ) (ok : cover ctx a b h = true)
    (i) (ci : M.carrier a i) : ∃ j, M.carrier b j ∧ M.rel h [j] i := by
  obtain ⟨_,_,hit⟩ := List.any_eq_true.mp ok
  split at hit
  next _ _ x _ _ =>
    obtain ⟨tx,ex,law⟩ := of_decide_eq_true hit
    rcases f.b.stated _ _ law _ f.sorted i ci with ⟨j,cj,hj⟩|bad
    · rw [KSort.subst_id,tx] at cj
      exact ⟨j,cj,by simpa [Model.app_unary,Head.subst_id,Model.elem_iff ex,Valuation.put] using hj⟩
    · contradiction
  next => contradiction

theorem predecessor (f : Collapse.Facts ctx M ρ)
    (ri : Representation integers M t) (dom : domainName? ctx.sig t = some integers.hook)
    (ok : step ctx t a b d e = true) (i) (ci : M.carrier a i) (n : Int)
    (measured : M.rel d [i] (ri.encode n)) :
    ∃ j, M.carrier b j ∧ M.rel e [j] (ri.encode (n-1)) := by
  obtain ⟨_,_,hit⟩ := List.any_eq_true.mp ok
  split at hit
  next _ _ _ _ _ _ x h y _ _ _ _ _ op _ _ _ =>
    obtain ⟨tx,ty,ne,ex,ey,prof,key,all,law⟩ := of_decide_eq_true hit
    obtain ⟨j,cj,rel⟩ := onto f all i ci
    let η := (ρ.put y j).put x i
    have sorted : η.Sorted ctx.sig KSort.var :=
      (f.sorted.put (by rwa [KSort.subst_id,ty])).put (by rwa [KSort.subst_id,tx])
    have hx (v) : M.denote KSort.var η (.var x) v ↔ v = i := by
      simp [Model.elem_iff ex,η,Valuation.put]
    have hy (v) : M.denote KSort.var η (.var y) v ↔ v = j := by
      simp [Model.elem_iff ey,η,Valuation.put,Ne.symm ne]
    have cn := (ri.carrier _).mpr ⟨n,rfl⟩
    have fit : M.carrier (t.subst KSort.var) (ri.encode n) := by rwa [KSort.subst_id]
    have eq := ((f.b.stated _ _ law η sorted _ cn).2
      ⟨fit,⟨fit,i,(hx _).mpr rfl,Model.app_unary.mpr
        ⟨j,(hy _).mpr rfl,by rwa [Head.subst_id]⟩⟩,fit⟩).2
    have rhs := (eq _).mp (Model.app_unary.mpr ⟨i,(hx _).mpr rfl,by rwa [Head.subst_id]⟩)
    obtain ⟨r,w,hr,hw,add⟩ := Model.app_binary.mp rhs.1
    obtain ⟨j',hj',sub⟩ := Model.app_unary.mp hr
    rw [Head.subst_id] at sub add
    obtain rfl := (hy _).mp hj'
    have typed := Collapse.profiled prof
    have cr := f.b.model.symbols _ _ _ typed.1 typed.2 [j'] ⟨cj,trivial⟩ r sub
    obtain ⟨m,rfl⟩ := (ri.carrier _).mp cr
    obtain rfl := ((Scalar.Spells.printInt 1).denotes ri η w).mp hw
    have same := ri.injective _ _ ((IntegerName.sum f.b.scalars dom (named_sound key) ri m 1 _).mp add)
    change Int at m
    change m + 1 = n at same
    have le : n - 1 = m := by omega
    exact ⟨j',cj,by rw [le]; exact sub⟩
  next => contradiction

def ge : BinarySpec integers integers booleans := ⟨"INT.ge",fun x y z => z = true ↔ x ≥ y⟩

theorem negative (f : Collapse.Facts ctx M ρ)
    (ri : Representation integers M t) (rb : Representation booleans M u)
    (di : domainName? ctx.sig t = some integers.hook) (db : domainName? ctx.sig u = some booleans.hook)
    (ok : positive ctx t u pos = true) (n : Int) (lt : n < 0) :
    M.rel pos [ri.encode n] (rb.encode false) := by
  obtain ⟨_,_,hit⟩ := List.any_eq_true.mp ok
  split at hit
  next _ _ _ _ _ _ x y _ _ _ _ _ op _ _ _ =>
    obtain ⟨tx,ty,ex,ey,key,law⟩ := of_decide_eq_true hit
    have cn := (ri.carrier _).mpr ⟨n,rfl⟩
    let η := (ρ.put y (ri.encode n)).put x (ri.encode n)
    have sorted : η.Sorted ctx.sig KSort.var :=
      (f.sorted.put (by rwa [KSort.subst_id,ty])).put (by rwa [KSort.subst_id,tx])
    have hx (v) : M.denote KSort.var η (.var x) v ↔ v = ri.encode n := by
      simp [Model.elem_iff ex,η,Valuation.put]
    have hy (v) : M.denote KSort.var η (.var y) v ↔ v = ri.encode n := by
      rw [Model.elem_iff ey]
      by_cases same : y = x <;> simp [η,Valuation.put,same]
    have cf := (rb.carrier _).mpr ⟨false,rfl⟩
    have fit : M.carrier (u.subst KSort.var) (rb.encode false) := by rwa [KSort.subst_id]
    have eq := ((f.b.stated _ _ law η sorted _ cf).2
      ⟨fit,⟨fit,_,(hx _).mpr rfl,(hy _).mpr rfl⟩,fit⟩).2
    obtain ⟨d,decl,attr⟩ := named_sound key
    have cmp := f.b.scalars.comparisons ge (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
      d _ decl attr t t rfl di di db ri ri rb
    have rel : M.rel op [ri.encode n,ri.encode 0] (rb.encode false) :=
      (cmp _ _ _).mpr ⟨false,show false = true ↔ n ≥ 0 by simp [Int.not_le.mpr lt],rfl⟩
    have dv := ((Scalar.Spells.printInt 0).denotes ri η _).mpr rfl
    have lhs := (eq _).mpr ⟨Model.app_binary.mpr ⟨_,_,(hy _).mpr rfl,dv,by rwa [Head.subst_id]⟩,fit⟩
    simpa only [Model.app_unary,hx,Head.subst_id,exists_eq_left] using lhs
  next => contradiction

/-- Alternating the two covers lowers the first measure by two each
    time. A nonnegative lower bound is therefore impossible. -/
theorem descend (f : Collapse.Facts ctx M ρ)
    (ri : Representation integers M t) (dom : domainName? ctx.sig t = some integers.hook)
    (forward : step ctx t a b d e = true) (back : step ctx t b a e d = true)
    (bound : ∀ i, M.carrier a i → ∀ n : Int, M.rel d [i] (ri.encode n) → 0 ≤ n)
    (i) (ci : M.carrier a i) (n : Int) (measured : M.rel d [i] (ri.encode n)) : False := by
  suffices high : ∀ k : Nat, ∀ x, M.carrier a x → ∀ m : Int, M.rel d [x] (ri.encode m) → (k:Int) ≤ m by
    have h := high (n.toNat+1) i ci n measured
    omega
  intro k
  induction k with
  | zero => exact bound
  | succ k ih =>
    intro x cx m hm
    obtain ⟨j,cj,sub⟩ := predecessor f ri dom forward x cx m hm
    obtain ⟨y,cy,lower⟩ := predecessor f ri dom back j cj _ sub
    have h := ih y cy _ lower
    omega

theorem forces_sound (f : Collapse.Facts ctx M ρ) (ok : forces ctx p q = true) :
    SameRegion (M.rel p []) (M.rel q []) := by
  obtain ⟨_,_,hit⟩ := List.any_eq_true.mp ok
  split at hit
  next _ _ _ _ _ _ u _ pos d v _ _ =>
    obtain ⟨elem,good,ub,db,law,someStep⟩ := of_decide_eq_true hit
    obtain ⟨e,_,test⟩ := List.any_eq_true.mp someStep
    split at test
    next =>
      obtain ⟨ti,di,cmp,forward,back⟩ := of_decide_eq_true test
      obtain ⟨ri⟩ := f.ints _ ti di
      obtain ⟨rb⟩ := f.bools _ ub db
      apply Classical.byContradiction
      intro ne
      have trueAt (i) (ci : M.carrier v.ty i) (z) :
          (∃ y, M.rel d [i] y ∧ M.rel pos [y] z) ↔ rb.encode true = z := by
        have sorted := f.sorted.put (x := v) (by rwa [KSort.subst_id])
        have ct := (rb.carrier _).mpr ⟨true,rfl⟩
        have eq := ((f.b.stated _ _ law _ sorted _ ct).2
          ⟨by rw [KSort.subst_id]; exact ct,fun h => ne (fun y => by
            simpa only [Model.app_nullary,Head.subst_id] using h.2 y)⟩).2 z
        rw [← (Scalar.Spells.printBool true).denotes rb (ρ.put v i) z]
        simpa only [Model.app_unary,Model.elem_iff elem,Head.subst_id,Valuation.put,
          beq_self_eq_true,ite_true,exists_eq_left] using! eq
      have bound (i) (ci : M.carrier v.ty i) (n : Int) (h : M.rel d [i] (ri.encode n)) :
          0 ≤ n := by
        apply Int.le_of_not_gt
        intro lt
        have bad := (trueAt i ci _).mp ⟨_,h,negative f ri rb di db cmp n lt⟩
        exact Bool.noConfusion (rb.injective _ _ bad)
      obtain ⟨i,ci⟩ := f.b.model.nonempty _ good
      obtain ⟨y,hy,_⟩ := (trueAt i ci _).mpr rfl
      have typed : Collapse.profile ctx d [v.ty] e.result = true := by
        obtain ⟨_,_,hit⟩ := List.any_eq_true.mp back
        split at hit
        · exact (of_decide_eq_true hit).2.2.2.2.2.1
        · contradiction
      have pr := Collapse.profiled typed
      have cy := f.b.model.symbols _ _ _ pr.1 pr.2 [i] ⟨ci,trivial⟩ _ hy
      obtain ⟨n,rfl⟩ := (ri.carrier _).mp cy
      exact False.elim (descend f ri di forward back bound i ci n hy)
    next => contradiction
  next => contradiction

theorem sound (f : Collapse.Facts ctx M ρ) {l r out}
    (ok : reduce ctx l r = some out) (z) :
    M.denotes ρ out z ↔ M.denotes ρ l z ∨ M.denotes ρ r z := by
  unfold reduce at ok
  split at ok
  next s h p _ _ q _ _ _ =>
    split at ok
    next good =>
      obtain ⟨rfl,rfl,live,start,forced⟩ := good
      cases Option.some.inj ok
      have eq (w) : M.denotes ρ (.app h [.app p []]) w ↔ M.denotes ρ (.app h [.app q []]) w := by
        simp only [Model.denotes,Model.app_unary,Model.app_nullary,Head.subst_id,
          show ∀ y, M.rel p [] y ↔ M.rel q [] y from forces_sound f forced]
      constructor
      · intro hz
        obtain ⟨⟨w,hw⟩,_⟩ := Collapse.vertex_sound f start
        exact .inr ⟨hz,by rw [KSort.subst_id]; exact (Collapse.vertex_sound f live).2 _ hz,
          w,hw,(eq w).mp hw⟩
      · rintro (⟨l,_,no⟩|⟨hz,_⟩)
        · exact False.elim (no ((eq z).mp l))
        · exact hz
    next => contradiction
  next => contradiction

end KoreLean.Rulings.Descent
