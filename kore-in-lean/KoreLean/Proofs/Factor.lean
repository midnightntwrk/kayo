import KoreLean.Rulings.Factor
import KoreLean.Proofs.Structural.Collapse

namespace KoreLean.Rulings.Factor
open Exec Builtin Builtin.Collections

variable {ctx : Context} {M : Model} {ρ : Valuation M} {s t u : KSort}
  {g h j : Head} {k : Int} {p q a b : Pat}

def MapAt (M : Model) (t : KSort) (h j g : Head) :=
  ∀ v z, M.carrier t v → ((∃ a, M.rel j [v] a ∧ M.rel h [a] z) ↔
    (∃ b, M.rel g [v] b ∧ M.rel j [b] z))

theorem lift_sound (f : Collapse.Facts ctx M ρ) (ok : lift ctx s t h j g = true) :
    MapAt M t h j g ∧ Written.Profiled ctx.sig ⟨j,[t],s⟩ ∧ Written.Profiled ctx.sig ⟨g,[t],t⟩ := by
  obtain ⟨_,_,hit⟩ := List.any_eq_true.mp ok
  split at hit
  next _ _ _ _ x _ _ =>
    obtain ⟨ty,elem,ij,ig,good,law⟩ := of_decide_eq_true hit
    refine ⟨?_,Collapse.profiled ij,Collapse.profiled ig⟩
    intro v z hv
    obtain ⟨y,hy⟩ := f.b.model.nonempty s good
    have sorted := f.sorted.put (x := x) (by rw [KSort.subst_id,ty]; exact hv)
    simpa [Model.app_unary,Head.subst_id,Model.elem_iff elem,Valuation.put] using
      (f.b.stated _ _ law _ sorted y hy).2 z
  next => contradiction

theorem scales_sound (f : Collapse.Facts ctx M ρ) (r : Representation integers M t)
    (dom : domainName? ctx.sig t = some integers.hook) (ok : scales ctx t g k = true)
    (i : Int) (z : M.Val) : M.rel g [r.encode i] z ↔ r.encode (k*i) = z := by
  obtain ⟨_,_,hit⟩ := List.any_eq_true.mp ok
  split at hit
  next u v _ _ _ _ x _ m _ a y _ _ =>
    obtain ⟨tx,ty,ex,ey,literal,name,law⟩ := of_decide_eq_true hit
    obtain ⟨d,decl,key⟩ := named_sound name
    have mul := f.b.scalars.arithmetic Guard.mul (.tail _ (.tail _ (.head _))) d _ decl key
      t t rfl dom dom dom r r r
    have ci := (r.carrier _).mpr ⟨i,rfl⟩
    let η := (ρ.put x (r.encode i)).put y (r.encode i)
    have sorted : η.Sorted ctx.sig KSort.var :=
      (f.sorted.put (by rwa [KSort.subst_id,tx])).put (by rwa [KSort.subst_id,ty])
    have hx (b) : M.denote KSort.var η (.var x) b ↔ b = r.encode i := by
      rw [Model.elem_iff ex]
      by_cases eq : x = y <;> simp [η,Valuation.put,eq]
    have hy (b) : M.denote KSort.var η (.var y) b ↔ b = r.encode i := by
      simp [Model.elem_iff ey,η,Valuation.put]
    have fit : M.carrier (t.subst KSort.var) (r.encode i) := by rwa [KSort.subst_id]
    have step := (f.b.stated _ _ law η sorted (r.encode i) ci).2
    have graph := (step ⟨fit,?_,fit⟩).2 z
    case refine_1 =>
      split
      · exact ⟨fit,_,(hy _).mpr rfl,(hx _).mpr rfl⟩
      · exact ⟨fit,_,(hx _).mpr rfl,(hy _).mpr rfl⟩
    have dv (b) : M.denote KSort.var η (.dv t a) b ↔ r.encode k = b :=
      (Scalar.Spells.int literal).denotes r η b
    have eq : M.rel m [r.encode k,r.encode i] z ↔ r.encode (k*i) = z := by
      rw [mul]
      change (∃ n : Int, n = k*i ∧ r.encode n = z) ↔ _
      simp
    change _ ↔ M.denote KSort.var η (.app m [.dv t a,.var y]) z ∧
      M.carrier (t.subst KSort.var) z at graph
    simp only [Model.app_unary,Model.app_binary,hx,hy,dv,Head.subst_id,exists_eq_left,
      KSort.subst_id] at graph
    rw [graph]
    constructor
    · rintro ⟨⟨_,_,rfl,rfl,rel⟩,_⟩
      exact eq.mp rel
    · exact fun e => ⟨⟨_,_,rfl,rfl,eq.mpr e⟩,(r.carrier _).mpr ⟨_,e⟩⟩
  next => contradiction

def Range (M : Model) (t : KSort) (j : Head) (z : M.Val) :=
  ∃ i, M.carrier t i ∧ M.rel j [i] z

theorem covered (f : Collapse.Facts ctx M ρ) (extra : Collapse.Extra ctx.sig ctx.readings M)
    (it : iterate ctx s t h = true) (ok : lift ctx s t h (injection t s).head g = true) :
    Included (M.carrier s) (Range M t (injection t s).head) := by
  obtain ⟨_,c,law⟩ := extra.terms
  obtain ⟨sub,dom,mode,finite,ctor,site⟩ := of_decide_eq_true it
  obtain ⟨eq,_,profile⟩ := lift_sound f ok
  apply law _ _ (f.b.below _ _ sub) dom (c _ _ mode) (c _ _ finite) (c _ _ ctor) _ site
  · exact fun i _ hi r => ⟨i,hi,r⟩
  · rintro a z _ ⟨i,hi,r⟩ step
    obtain ⟨b,hb,hj⟩ := (eq i z hi).mp ⟨a,r,step⟩
    exact ⟨b,f.b.model.symbols _ _ _ profile.1 profile.2 [i] ⟨hi,trivial⟩ b hb,hj⟩

theorem misses_sound (f : Collapse.Facts ctx M ρ) (extra : Collapse.Extra ctx.sig ctx.readings M)
    (ok : misses ctx s h p = true) {z a} (hz : M.denotes ρ p z) (ha : M.carrier s a)
    (step : M.rel h [a] z) : False := by
  unfold misses at ok
  split at ok
  next j t n =>
    obtain ⟨_,_,test⟩ := List.any_eq_true.mp ok
    split at test
    next =>
      split at test
      next k l _ hn =>
        obtain ⟨no,rfl,good,mono,it,found⟩ := of_decide_eq_true test
        obtain ⟨d,_,hit⟩ := List.any_eq_true.mp found
        obtain ⟨lk,sk⟩ := Bool.and_eq_true_iff.mp hit
        obtain ⟨v,cv,jv⟩ := covered f extra it lk a ha
        obtain ⟨eq,profile,_⟩ := lift_sound f lk
        obtain ⟨b,hb,jb⟩ := (eq v z cv).mp ⟨a,jv,step⟩
        have dom := (of_decide_eq_true it).2.1
        obtain ⟨r⟩ := f.ints t good dom
        obtain ⟨i,rfl⟩ := (r.carrier _).mp cv
        obtain rfl := (scales_sound f r dom sk i b).mp hb
        obtain ⟨y,hy,jy⟩ := Model.app_unary.mp hz
        rw [Head.subst_id] at jy
        obtain rfl := ((Scalar.Spells.int hn).denotes r ρ y).mp hy
        have same := f.b.injective _ profile mono [r.encode l] [r.encode (k*i)]
          ⟨(r.carrier _).mpr ⟨_,rfl⟩,trivial⟩ ⟨(r.carrier _).mpr ⟨_,rfl⟩,trivial⟩ z jy jb
        exact no ⟨i,r.injective _ _ (List.cons.inj same).1⟩
      next => contradiction
    next => contradiction
  next => contradiction

theorem preimage (f : Collapse.Facts ctx M ρ) (r : Representation integers M t)
    (dom : domainName? ctx.sig t = some integers.hook) (lk : lifted ctx s t h j k = true)
    (i : Int) (z) (hz : M.rel j [r.encode (k*i)] z) : Range M s h z := by
  obtain ⟨_,_,hit⟩ := List.any_eq_true.mp lk
  obtain ⟨l,scale⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨eq,profile,_⟩ := lift_sound f l
  have ci := (r.carrier _).mpr ⟨i,rfl⟩
  obtain ⟨a,ha,rel⟩ := (eq _ z ci).mpr ⟨_,(scales_sound f r dom scale i _).mpr rfl,hz⟩
  exact ⟨a,f.b.model.symbols _ _ _ profile.1 profile.2 [r.encode i] ⟨ci,trivial⟩ a ha,rel⟩

theorem positive_sound (f : Collapse.Facts ctx M ρ) (extra : Collapse.Extra ctx.sig ctx.readings M)
    {x : Var} (test : positive ctx s x h p = true) (z) (cz : M.carrier s z) (hz : M.denotes ρ p z) :
    Range M x.ty h z := by
  rcases Bool.or_eq_true_iff.mp test with yes|other
  · obtain ⟨_,_,hit⟩ := List.any_eq_true.mp yes
    simp only [Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at hit
    obtain ⟨⟨rfl,it⟩,_,_,lk⟩ := hit
    exact covered f extra it lk z cz
  obtain ⟨ty,ok⟩ := Bool.and_eq_true_iff.mp other
  rw [beq_iff_eq.mp ty]
  rcases Bool.or_eq_true_iff.mp ok with un|fix
  · unfold unit at un
    split at un
    next j a =>
      split at un
      next t _ =>
        obtain ⟨live,dom,good,lk⟩ := of_decide_eq_true un
        obtain ⟨v,hv,rel⟩ := Model.app_unary.mp hz
        rw [Head.subst_id] at rel
        obtain ⟨r⟩ := f.ints _ good dom
        obtain ⟨i,rfl⟩ := (r.carrier _).mp ((Collapse.vertex_sound f live).2 v hv)
        exact preimage f r dom lk i z (by rwa [Int.one_mul])
      next => contradiction
    next => contradiction
  · obtain ⟨_,_,hit⟩ := List.any_eq_true.mp fix
    split at hit
    next =>
      obtain ⟨_,stated,dom,good,lk⟩ := of_decide_eq_true hit
      have eq := ((f.b.stated _ _ stated _ f.sorted z cz).2 (by rwa [Model.denote,KSort.subst_id])).2
      obtain ⟨v,hv,rel⟩ := Model.app_unary.mp ((eq z).mpr hz)
      rw [Head.subst_id] at rel
      obtain ⟨r⟩ := f.ints _ good dom
      obtain rfl := ((Scalar.Spells.printInt 0).denotes r ρ v).mp hv
      obtain ⟨_,_,factor⟩ := List.any_eq_true.mp lk
      split at factor
      next =>
        obtain ⟨_,_,liftedAt⟩ := (Option.any_eq_true _ _).mp factor
        exact preimage f r dom liftedAt 0 z (by rwa [Int.mul_zero])
      next => contradiction
    next => contradiction

def Meets (M : Model) (ρ : Valuation M) (a b : Pat) :=
  ∃ z, M.denotes ρ a z ∧ M.denotes ρ b z

theorem test_sound (f : Collapse.Facts ctx M ρ) (extra : Collapse.Extra ctx.sig ctx.readings M)
    {result : Bool} (ok : test ctx u a b = some result) :
    Meets M ρ a b ↔ result = true := by
  unfold test at ok
  split at ok
  next r p _ x _ h _ =>
    obtain ⟨s,_,ok⟩ := CheckedCall.bind_some ok
    obtain ⟨pass,ok⟩ := CheckedCall.guard_some ok
    obtain ⟨shape,elem,live,typed⟩ := of_decide_eq_true pass
    rw [shape]
    split at ok
    next yes =>
      cases Option.some.inj ok
      obtain ⟨z,hz⟩ := (Collapse.vertex_sound f live).1
      obtain ⟨i,hi,rel⟩ := Model.app_unary.mp hz
      obtain ⟨j,cj,hj⟩ := positive_sound f extra yes _ ((Collapse.vertex_sound f typed).2 i hi) hi
      exact iff_of_true ⟨z,hz,j,by rwa [KSort.subst_id],Model.app_unary.mpr
        ⟨i,Model.app_unary.mpr ⟨j,(Model.elem_iff elem).mpr (by simp [Valuation.put]),
          by rwa [Head.subst_id]⟩,rel⟩⟩ rfl
    next =>
      obtain ⟨check,eq⟩ := CheckedCall.guard_some ok
      cases Option.some.inj eq
      obtain ⟨ty,pr,mono,ph,no⟩ := of_decide_eq_true check
      refine iff_of_false ?_ (by decide)
      rintro ⟨z,hz,j,cj,matchAt⟩
      obtain ⟨i,hi,l⟩ := Model.app_unary.mp hz
      obtain ⟨v,hv,k⟩ := Model.app_unary.mp matchAt
      obtain ⟨m,hm,hj⟩ := Model.app_unary.mp hv
      rw [Head.subst_id] at l k hj
      rw [KSort.subst_id,ty] at cj
      have mj : m = j := by simpa [Valuation.put] using (Model.elem_iff elem).mp hm
      subst m
      have prof := Collapse.profiled ph
      have cv := f.b.model.symbols _ _ _ prof.1 prof.2 [j] ⟨cj,trivial⟩ v hj
      have iv := (List.cons.inj (f.b.injective _ (Collapse.profiled pr) mono [i] [v]
        ⟨(Collapse.vertex_sound f typed).2 i hi,trivial⟩ ⟨cv,trivial⟩ z l k)).1
      subst v
      exact misses_sound f extra no hi cj hj
  next r p q _ x _ h _ v =>
    obtain ⟨pass,eq⟩ := CheckedCall.guard_some ok
    cases Option.some.inj eq
    obtain ⟨shape,elem,rfl,live,one,typed,pr,mono,ph,no⟩ := of_decide_eq_true pass
    rw [shape]
    refine iff_of_false ?_ (by decide)
    rintro ⟨z,hz,j,cj,matchAt⟩
    obtain ⟨i,l,hi,hl,r₁⟩ := Model.app_binary.mp hz
    obtain ⟨w,k,hw,hk,r₂⟩ := Model.app_binary.mp matchAt
    obtain ⟨m,hm,hj⟩ := Model.app_unary.mp hw
    rw [Head.subst_id] at r₁ r₂ hj
    rw [KSort.subst_id] at cj
    have mj : m = j := by simpa [Valuation.put] using (Model.elem_iff elem).mp hm
    subst m
    have prof := Collapse.profiled ph
    have cw := f.b.model.symbols _ _ _ prof.1 prof.2 [j] ⟨cj,trivial⟩ w hj
    have f' : Collapse.Facts ctx M (ρ.put x j) :=
      {f with sorted := f.sorted.put (x := x) (v := j) (by rwa [KSort.subst_id])}
    have fit := (Collapse.vertex_sound f live).2
    have eqs := f.b.injective _ (Collapse.profiled pr) mono [i,l] [w,k]
      ⟨fit _ hi,fit _ hl,trivial⟩ ⟨cw,(Collapse.vertex_sound f' typed).2 k hk,trivial⟩ z r₁ r₂
    obtain ⟨a,ha⟩ := f.b.single _ f.sorted _ (Refute.checkedAt_sound (Bool.and_eq_true_iff.mp live).1).2 one
    have wk := (List.cons.inj eqs).1.symm.trans (((ha i).mp hi).trans
      (((ha l).mp hl).symm.trans (List.cons.inj (List.cons.inj eqs).2).1))
    subst w
    exact misses_sound f' extra no hk cj hj
  next => contradiction

theorem reduce_sound (f : Collapse.Facts ctx M ρ) (extra : Collapse.Extra ctx.sig ctx.readings M)
    {out : Pat} (ok : reduce ctx p q = some out) (z) :
    M.denotes ρ out z ↔ M.denotes ρ p z ∨ M.denotes ρ q z := by
  unfold reduce at ok
  split at ok
  next =>
    split at ok
    next =>
      obtain ⟨pass,ok⟩ := CheckedCall.guard_some ok
      obtain ⟨b,hit,eq⟩ := CheckedCall.bind_some ok
      obtain ⟨l,r,left,right⟩ := of_decide_eq_true pass
      rw [l,r]
      have iff := test_sound f extra hit
      cases b
      · cases Option.some.inj eq
        exact ⟨fun h => .inr ⟨h,by rw [KSort.subst_id]; exact (Collapse.vertex_sound f right).2 _ h,
            fun v => Bool.false_ne_true (iff.mp v.2)⟩,
          fun h => h.elim (fun v => False.elim (Bool.false_ne_true (iff.mp v.2.2))) And.left⟩
      · cases Option.some.inj eq
        have yes := iff.mpr rfl
        exact ⟨fun h => .inl ⟨h,by rw [KSort.subst_id]; exact (Collapse.vertex_sound f left).2 _ h,yes⟩,
          fun h => h.elim And.left (fun v => False.elim (v.2.2 ⟨v.2.1,yes⟩))⟩
    next => contradiction
  next => contradiction

end KoreLean.Rulings.Factor
