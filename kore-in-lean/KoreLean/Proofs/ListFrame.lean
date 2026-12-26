import KoreLean.Rulings.ListImages
import KoreLean.Proofs.Generated.PlainRuntime
import KoreLean.Rulings.ListFrame
import KoreLean.Proofs.Structural.Collapse

namespace KoreLean.Rulings.ListImages
open CollectionClash

open Exec Builtin Collections
open Exec.Normalize Exec.Guards

variable {ctx : Context} {M : Model} {ρ : Valuation M}
  {r : Roles} {s : KSort} {p : Pat}

private theorem commute (A : Algebra M .list r) (one : Refute.Unique M item)
    (z : M.Val) (hz : M.carrier item z) {u v w : M.Val}
    (hu : M.carrier r.sort u) (hv : M.carrier r.sort v) :
    M.rel r.concat [u,v] w ↔ M.rel r.concat [v,u] w := by
  obtain ⟨xs,tx,vx,rfl⟩ := A.generated _ hu
  obtain ⟨ys,ty,vy,rfl⟩ := A.generated _ hv
  have repeated (as bs : Rows M.Val) (ta : Ready .list (M.carrier item) as)
      (tb : Ready .list (M.carrier item) bs) :
      as ++ bs = List.replicate (as.length + bs.length) (z,z) := by
    refine List.eq_replicate_iff.mpr ⟨List.length_append,fun x hx => ?_⟩
    obtain ⟨l,r,_⟩ := (List.mem_append.mp hx).elim (ta x) (tb x)
    exact Prod.ext (one _ _ l hz) (one _ _ r hz)
  rw [A.join _ _ tx ty vx vy, A.join _ _ ty tx vy vx, repeated xs ys tx ty,
    repeated ys xs ty tx, Nat.add_comm]

private theorem atom (b : Basis ctx M) (sorted : ρ.Sorted ctx.sig KSort.var)
    {g : Head} (ok : Refute.vertex ctx s (.app g []) = true) :
    ∃ z, M.carrier s z ∧ ∀ η, M.denotes η (.app g []) z := by
  simp only [Refute.vertex,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨ty,pat⟩,live⟩ := ok
  obtain ⟨z,hz⟩ := b.inhabited ρ sorted _ (Checked.of_patternOK ty pat).2 live
  exact ⟨z,Model.Sorted.of_patternOK b.model pat ty sorted _ hz,
    fun _ => Model.app_nullary.mpr (Model.app_nullary.mp hz)⟩

private theorem chunk_live {std : Standard} {c : Choice} {u : Formula → Nat} (b : Basis ctx M) (text : ModelsText std ctx.sig c u M)
    (sorted : ρ.Sorted ctx.sig KSort.var) (ok : chunk ctx s p = true) :
    ∃ z, ∀ η, M.denotes η p z := by
  unfold chunk at ok
  split at ok
  · obtain ⟨z,_,hit⟩ := atom b sorted ok
    exact ⟨z,hit⟩
  · obtain ⟨_,_,test⟩ := List.any_eq_true.mp ok
    split at test
    next v _ =>
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at test
      obtain ⟨⟨el,live⟩,law⟩ := test
      obtain ⟨a,ha,hit⟩ := atom b sorted live
      have typed : M.carrier (v.ty.subst KSort.var) a := by simpa [KSort.subst_id] using ha
      have eq := (Refute.forced text (sorted.put typed) law ha).2
      obtain ⟨z,hz,_⟩ := Model.app_unary.mp ((eq a).mpr (by simp [Model.denote,el,Valuation.put]))
      obtain ⟨i,hi,rel⟩ := Model.app_unary.mp hz
      simp [Model.denote,el,Valuation.put] at hi
      subst i
      exact ⟨z,fun η => Model.app_unary.mpr ⟨a,hit η,rel⟩⟩
    next => contradiction
  · contradiction

private theorem prof {h ts} (ok : profile ctx h ts s = true) (b : Basis ctx M) :
    M.HasProfile h ts s := by
  simp only [profile,Bool.and_eq_true,beq_iff_eq] at ok
  exact b.model.symbols _ _ _ ok.1 ok.2

theorem tail_inside (A : Algebra M .list r)
    (unit : M.HasProfile r.unit [] r.sort)
    (elem : M.HasProfile r.elem [item] r.sort)
    (cat : M.HasProfile r.concat [r.sort,r.sort] r.sort)
    (xs : Rows M.Val) (ready : Ready .list (M.carrier item) xs) :
    M.carrier r.sort (A.pack xs) := by
  induction xs with
  | nil => exact unit [] trivial _ ((A.unit _).mpr rfl)
  | cons pair xs ih =>
    obtain ⟨a,b⟩ := pair
    obtain ⟨ha,_,eq⟩ := ready (a,b) (.head _)
    obtain rfl : a = b := eq (by decide)
    have rest : Ready .list (M.carrier item) xs := fun x m => ready x (.tail _ m)
    have first : Ready .list (M.carrier item) [(a,a)] := by simp [Ready,ha]
    have one := elem [a] ⟨ha,trivial⟩ _ ((A.single (by decide) a ha _).mpr rfl)
    exact cat [A.pack [(a,a)], A.pack xs] ⟨one,ih rest,trivial⟩ _ ((A.join _ _ first rest (.inl rfl) (.inl rfl) _).mpr
      ⟨.inl rfl,rfl⟩)

private theorem impossible {std : Standard} {c : Choice} {u : Formula → Nat} (b : Basis ctx M) (text : ModelsText std ctx.sig c u M)
    (sorted : ρ.Sorted ctx.sig KSort.var) (A : Algebra M .list r)
    (one : Refute.Unique M item) (z : M.Val) (hz : M.carrier item z)
    {o : Observation} {i : Input} (ok : check ctx o r i = true) : False := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨el,ty⟩,live⟩,dis⟩,test⟩ := ok
  obtain ⟨t,ct,hit⟩ := atom b sorted live
  have top : M.carrier (o.out.subst KSort.var) t := by simpa [KSort.subst_id] using ct
  have apart : ¬ M.rel (o.right.subst KSort.var) [] t :=
    fun bad => (Refute.forced text sorted dis ct).2 ⟨hit _,Model.app_nullary.mpr bad⟩
  have call {η : Valuation M} (hη : η.Sorted ctx.sig KSort.var) {w : M.Val}
      (cw : M.carrier r.sort w) {p : Pat} (hp : M.denotes (η.put o.v w) p w)
      {g} (eq : ctx.statedAt o.out (image o p g) = true) :
      M.rel (o.op.subst KSort.var) [w] t ↔ M.rel (g.subst KSort.var) [] t := by
    have car : M.carrier (o.v.ty.subst KSort.var) w := by rw [ty,KSort.subst_id]; exact cw
    have self : M.denotes (η.put o.v w) (.var o.v) w := by simp [Model.denotes,Model.denote,el,Valuation.put]
    have h := (b.stated _ _ eq _ (hη.put car) t ct).2 ⟨top,⟨top,⟨w,self,hp⟩⟩,top⟩
    constructor
    · intro rel
      exact Model.app_nullary.mp ((h.2 t).mp (Model.app_unary.mpr ⟨_,self,rel⟩)).1
    · intro rel
      obtain ⟨a,ha,op⟩ := Model.app_unary.mp ((h.2 t).mpr ⟨Model.app_nullary.mpr rel,top⟩)
      simp [Model.denote,Valuation.put,el] at ha
      exact ha ▸ op
  cases i with
  | swap x y =>
    simp only [typed,Bool.and_eq_true,beq_iff_eq] at test
    obtain ⟨⟨⟨⟨⟨⟨⟨cx,tx⟩,⟨cy,ty'⟩⟩,lx⟩,ly⟩,cat⟩,l⟩,h⟩ := test
    obtain ⟨a,ha⟩ := chunk_live b text sorted lx
    obtain ⟨j,hj⟩ := chunk_live b text sorted ly
    have ca := Model.Sorted.of_patternOK b.model cx tx sorted _ (ha ρ)
    have cj := Model.Sorted.of_patternOK b.model cy ty' sorted _ (hj ρ)
    obtain ⟨xs,ux,vx,ax⟩ := A.generated _ ca
    obtain ⟨ys,uy,vy,ay⟩ := A.generated _ cj
    let w := A.pack (xs ++ ys)
    have rel : M.rel r.concat [a,j] w := by
      rw [← ax,← ay,A.join _ _ ux uy vx vy]
      exact ⟨.inl rfl,rfl⟩
    have rev := (commute A one z hz ca cj).mp rel
    have car := prof cat b [a,j] ⟨ca,cj,trivial⟩ w rel
    have hl := call sorted car (p := .app r.concat [x,y])
      (Model.app_binary.mpr ⟨a,j,ha _,hj _,by rw [Head.subst_id]; exact rel⟩) l
    have hr := call sorted car (p := .app r.concat [y,x])
      (Model.app_binary.mpr ⟨j,a,hj _,ha _,by rw [Head.subst_id]; exact rev⟩) h
    exact apart (hr.mp (hl.mpr (Model.app_nullary.mp (hit ρ))))
  | cover a y w =>
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Bool.not_eq_true'] at test
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ey,ne⟩,ty'⟩,ew⟩,tw⟩,va⟩,unit⟩,elem⟩,cat⟩,base⟩,step⟩,witness⟩ := test
    obtain ⟨v,cv,eq⟩ := Refute.forced text sorted witness ct
    rw [tw,KSort.subst_id] at cv
    have no : ¬ M.rel (o.op.subst KSort.var) [v] t := by
      intro h
      apply apart
      exact Model.app_nullary.mp ((eq.2 t).mp (Model.app_unary.mpr
        ⟨v,by simp [Model.denote,Valuation.put,ew],h⟩))
    apply no
    obtain ⟨xs,ready,_,rfl⟩ := A.generated _ cv
    cases xs with
    | nil =>
      apply (call sorted cv _ base).mpr (Model.app_nullary.mp (hit ρ))
      exact Model.app_nullary.mpr (by rw [Head.subst_id]; exact (A.unit _).mpr rfl)
    | cons pair xs =>
      obtain ⟨i,j⟩ := pair
      obtain ⟨hi,hj,_⟩ := ready (i,j) (.head _)
      obtain ⟨k,hk,atK⟩ := atom b sorted va
      obtain rfl := one i k hi hk
      obtain rfl := one i j hi hj
      have rest : Ready .list (M.carrier item) xs := fun x m => ready x (.tail _ m)
      have first : Ready .list (M.carrier item) [(i,i)] := by simp [Ready,hi]
      have tail := tail_inside A (prof unit b) (prof elem b) (prof cat b) xs rest
      have cy : M.carrier (y.ty.subst KSort.var) (A.pack xs) := by rw [ty',KSort.subst_id]; exact tail
      apply (call (sorted.put cy) cv _ step).mpr (Model.app_nullary.mp (hit ρ))
      apply Model.app_binary.mpr
      refine ⟨A.pack [(i,i)],A.pack xs,Model.app_unary.mpr ⟨i,atK _,?_⟩,?_,?_⟩
      · rw [Head.subst_id]; exact (A.single (by decide) i hi _).mpr rfl
      · simp [Model.denote,Valuation.put,ne,ey]
      · rw [Head.subst_id]; exact (A.join _ _ first rest (.inl rfl) (.inl rfl) _).mpr ⟨.inl rfl,rfl⟩

theorem cited {std : Standard} (laws : Backend.runtime.Supports std)
    {x : Request} (valid : P1.Answerable x) {es}
    (ok : citations (Context.make x (Backend.runtime.host x)) = some es) : ¬ P3 std x := by
  unfold citations at ok
  split at ok
  next yes =>
    rintro ⟨M,c,u,ext,lawful⟩
    let w : Frame := ⟨std,x.signature,c,M,u⟩
    have hw : w.Realizes std x := ⟨rfl,rfl,ext,lawful⟩
    have b := Backend.runtime_sound.basis laws valid w hw
    obtain ⟨s,_,known⟩ := valid.start_sort
    obtain ⟨z,_⟩ := b.model.nonempty s known
    obtain ⟨ρ,sorted⟩ := valuation_exists b.model KSort.var z
    have hooks : Backend.conversions.hooks x.signature w.choice w.M := laws.laws hw
    obtain ⟨d,_,test⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp yes).2
    obtain ⟨bound,rest⟩ := Bool.and_eq_true_iff.mp test
    have one := Refute.limited b lawful.text sorted bound
    have good : x.signature.sortOK [] item = true := by
      cases e : d <;> simp only [e,Refute.Limit.check,Refute.stated,Bool.and_eq_true] at bound <;>
        exact bound.2.1
    obtain ⟨v,hv⟩ := b.model.nonempty item good
    obtain ⟨_,_,rest⟩ := List.any_eq_true.mp rest
    obtain ⟨_,_,rest⟩ := List.any_eq_true.mp rest
    obtain ⟨⟨o,i⟩,_,rest⟩ := (Option.any_eq_true _ _).mp rest
    obtain ⟨_,hr,test⟩ := (Option.any_eq_true _ _).mp rest
    obtain ⟨A⟩ := hooks.1.1.1.1.1.1.2.1.basic.ops hr
    exact impossible (ctx := Context.make x (Backend.runtime.host x)) b lawful.text sorted A.toAlgebra one v hv test
  next => contradiction

end KoreLean.Rulings.ListImages

namespace KoreLean.Rulings.ListFrame
open Builtin Collections Exec

variable {ctx : Context} {M : Model} {ρ : Valuation M} {v : View}

/-- Pointwise graph of the observation surrounding a list. -/
def observes (v : View) (M : Model) (l z : M.Val) :=
  ∃ i, M.rel v.h [l] i ∧ M.rel v.k [i] z

def prefixAt (v : View) (M : Model) (i t l : M.Val) :=
  ∃ u, M.rel v.r.elem [i] u ∧ M.rel v.r.concat [u,t] l

def fits (v : View) (ρ : Valuation M) (t : M.Val) :=
  ∃ i l z, M.carrier item i ∧ prefixAt v M i t l ∧ observes v M l z ∧ M.denotes ρ v.start z

theorem middle (ok : v.check ctx = true) (z) :
    M.denotes ρ v.middle z ↔ M.carrier v.s z ∧
      ∃ t, M.carrier v.r.sort t ∧ M.rel v.e [t] z ∧ fits v ρ t := by
  obtain ⟨tt,_,tx,_,ex,_,et,_,ne,_,_,_,_,_,_,_,closed,live,_⟩ := of_decide_eq_true ok
  have fixed (η) : M.denote KSort.var η v.start = M.denotes ρ v.start :=
    M.denote_closed _ _ _ (P1.binderKinds_of_patternOK (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp live).1).2) closed
  change (∃ t, M.carrier (v.tail.ty.subst KSort.var) t ∧
    M.denotes (ρ.put v.tail t) (v.wrap (.var v.tail)) z ∧ M.carrier (v.s.subst KSort.var) z ∧
    ∃ w i, M.carrier (v.x.ty.subst KSort.var) i ∧
      M.denotes ((ρ.put v.tail t).put v.x i) (v.see (v.cons (.var v.x) (.var v.tail))) w ∧
      M.denote KSort.var ((ρ.put v.tail t).put v.x i) v.start w) ↔ _
  simp only [fixed]
  simp only [KSort.subst_id,tt,tx,View.wrap,View.see,View.cons,View.cell,Model.denotes,
    Model.app_unary,Model.app_binary,Head.subst_id,Model.elem_iff ex,Model.elem_iff et,
    Valuation.put,beq_self_eq_true,ite_true,beq_eq_false_iff_ne.mpr (Ne.symm ne),Bool.false_eq_true,
    ite_false,exists_eq_left]
  constructor
  · rintro ⟨t,ct,rel,cz,w,i,ci,⟨j,⟨l,⟨u,_,el,rfl,cat⟩,h⟩,k⟩,st⟩
    exact ⟨cz,_,ct,rel,i,l,w,ci,⟨u,el,cat⟩,⟨j,h,k⟩,st⟩
  · rintro ⟨cz,t,ct,rel,i,l,w,ci,⟨u,el,cat⟩,⟨j,h,k⟩,st⟩
    exact ⟨t,ct,rel,cz,w,i,ci,⟨j,⟨l,⟨u,t,el,rfl,cat⟩,h⟩,k⟩,st⟩

theorem more (ok : v.check ctx = true) (z) :
    M.denotes ρ v.more z ↔ ∃ i t l, M.carrier item i ∧ M.carrier v.r.sort t ∧
      prefixAt v M i t l ∧ M.rel v.e [l] z := by
  obtain ⟨_,tr,_,ty,_,ey,_,er,_,ne,_⟩ := of_decide_eq_true ok
  change (∃ i, M.carrier (v.y.ty.subst KSort.var) i ∧
    ∃ t, M.carrier (v.rest.ty.subst KSort.var) t ∧
      M.denotes ((ρ.put v.y i).put v.rest t) (v.wrap (v.cons (.var v.y) (.var v.rest))) z) ↔ _
  simp only [KSort.subst_id,tr,ty,View.wrap,View.cons,View.cell,Model.denotes,
    Model.app_unary,Model.app_binary,Head.subst_id,Model.elem_iff ey,Model.elem_iff er,
    Valuation.put,beq_self_eq_true,ite_true,beq_eq_false_iff_ne.mpr ne,Bool.false_eq_true,
    ite_false,exists_eq_left]
  constructor
  · rintro ⟨i,ci,t,ct,l,⟨u,_,el,rfl,cat⟩,rel⟩
    exact ⟨i,_,l,ci,ct,⟨u,el,cat⟩,rel⟩
  · rintro ⟨i,t,l,ci,ct,⟨u,el,cat⟩,rel⟩
    exact ⟨i,ci,t,ct,l,⟨u,t,el,rfl,cat⟩,rel⟩

theorem emptyFit (A : Collections.Algebra M .list v.r) (ok : v.check ctx = true) :
    fits v ρ (A.pack []) ↔ ∃ w, M.denotes ρ v.start w ∧
      M.denotes ρ (v.existsAt v.x (v.see (v.cell (.var v.x)))) w := by
  obtain ⟨_,_,tx,_,ex,_⟩ := of_decide_eq_true ok
  change _ ↔ ∃ w, M.denotes ρ v.start w ∧ ∃ i, M.carrier (v.x.ty.subst KSort.var) i ∧
    M.denotes (ρ.put v.x i) (v.see (v.cell (.var v.x))) w
  simp only [KSort.subst_id,tx,View.see,View.cell,Model.denotes,Model.app_unary,Head.subst_id,
    Model.elem_iff ex,Valuation.put,beq_self_eq_true,ite_true,exists_eq_left]
  have unit (i) (ci : M.carrier item i) (l) : prefixAt v M i (A.pack []) l ↔ M.rel v.r.elem [i] l := by
    have first : Ready .list (M.carrier item) [(i,i)] := by simp [Ready,ci]
    have nil : Ready .list (M.carrier item) [] := by simp [Ready]
    simp only [prefixAt,A.single (by decide) i ci,exists_eq_left',
      A.join _ _ first nil (.inl rfl) (.inl rfl),List.append_nil]
    exact ⟨And.right,fun h => ⟨.inl rfl,h⟩⟩
  constructor
  · rintro ⟨i,l,w,ci,pre,⟨j,h,k⟩,st⟩
    exact ⟨w,st,i,ci,j,⟨l,(unit i ci l).mp pre,h⟩,k⟩
  · rintro ⟨w,st,i,ci,j,⟨l,el,h⟩,k⟩
    exact ⟨i,l,w,ci,(unit i ci l).mpr el,⟨j,h,k⟩,st⟩

private theorem prof (f : Collapse.Facts ctx M ρ) {h ts s} (ok : Collapse.profile ctx h ts s = true) :
    M.HasProfile h ts s :=
  f.b.model.symbols _ _ _ (Collapse.profiled ok).1 (Collapse.profiled ok).2

private theorem inside (f : Collapse.Facts ctx M ρ) (A : Collections.Algebra M .list v.r)
    (ok : v.check ctx = true) (xs : Rows M.Val) (ready : Ready .list (M.carrier item) xs) :
    M.carrier v.r.sort (A.pack xs) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,u,e,c,_⟩ := of_decide_eq_true ok
  exact ListImages.tail_inside A (prof f u) (prof f e) (prof f c) xs ready

private theorem cons (A : Collections.Algebra M .list v.r) (i) (ci : M.carrier item i)
    (xs : Rows M.Val) (ready : Ready .list (M.carrier item) xs) (z) :
    prefixAt v M i (A.pack xs) z ↔ A.pack ((i,i)::xs) = z := by
  have first : Ready .list (M.carrier item) [(i,i)] := by simp [Ready,ci]
  simp only [prefixAt,A.single (by decide) i ci,exists_eq_left',
    A.join _ _ first ready (.inl rfl) (.inl rfl)]
  exact ⟨And.right,fun h => ⟨.inl rfl,h⟩⟩

private theorem nonempty (f : Collapse.Facts ctx M ρ) (A : Collections.Algebra M .list v.r)
    (ok : v.check ctx = true) {l z} (cl : M.carrier v.r.sort l) (rel : M.rel v.e [l] z) :
    M.denotes ρ v.more z ↔ A.pack [] ≠ l := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,pr,mono,_⟩ := of_decide_eq_true ok
  rw [more ok]
  constructor
  · rintro ⟨i,t,w,ci,ct,pre,other⟩
    obtain ⟨xs,ready,_,rfl⟩ := A.generated t ct
    obtain rfl := (cons A i ci xs ready w).mp pre
    have good : Ready .list (M.carrier item) ((i,i)::xs) := by
      intro pair mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact ⟨ci,ci,fun _ => rfl⟩
      · exact ready _ m
    have eq := f.b.injective _ (Collapse.profiled pr) mono [l] [_] ⟨cl,trivial⟩
      ⟨inside f A ok _ good,trivial⟩ z rel other
    intro h
    have bad := (A.faithful [] _ (by simp [Ready]) (.inl rfl) good (.inl rfl)
      (h.trans (List.cons.inj eq).1)).2 rfl
    contradiction
  · intro ne
    obtain ⟨xs,ready,_,rfl⟩ := A.generated l cl
    match xs with
    | [] => contradiction
    | (i,j)::xs =>
      obtain ⟨ci,_,same⟩ := ready _ (.head _)
      obtain rfl : i = j := same (by decide)
      have rest : Ready .list (M.carrier item) xs := fun p hp => ready p (.tail _ hp)
      exact ⟨i,_,_,ci,inside f A ok _ rest,(cons A i ci xs rest _).mpr rfl,rel⟩

/-- The written pair supplies one actual match with a nonempty tail.
    No cancellation at either head of the observation is used. -/
private theorem overlap (f : Collapse.Facts ctx M ρ) (A : Collections.Algebra M .list v.r)
    (ok : v.check ctx = true) : ∃ z, M.denotes ρ v.middle z ∧ M.denotes ρ v.more z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,pr,_,total,_,live,first,second,_⟩ := of_decide_eq_true ok
  obtain ⟨w,hw⟩ := (Collapse.vertex_sound f live).1
  have st := hw
  simp only [View.start,View.see,View.cons,View.cell,Model.denotes,Model.app_unary,
    Model.app_binary,Head.subst_id] at hw
  obtain ⟨j,⟨l,⟨u,t,⟨i,hi,el⟩,⟨k,hk,tail⟩,cat⟩,obs⟩,outer⟩ := hw
  have ci := (Collapse.vertex_sound f first).2 _ hi
  have ck := (Collapse.vertex_sound f second).2 _ hk
  have ready : Ready .list (M.carrier item) [(k,k)] := by simp [Ready,ck]
  have fit : fits v ρ t := ⟨i,l,w,ci,⟨u,el,cat⟩,⟨j,obs,outer⟩,st⟩
  obtain rfl := (A.single (by decide) _ ck _).mp tail
  have ct := inside f A ok _ ready
  obtain ⟨z,rel⟩ := f.total _ (Collapse.profiled pr) total [A.pack [(k,k)]] ⟨ct,trivial⟩
  have cz := prof f pr [_] ⟨ct,trivial⟩ z rel
  refine ⟨z,(middle ok z).mpr ⟨cz,_,ct,rel,fit⟩,(nonempty f A ok ct rel).mpr ?_⟩
  intro h
  have bad := (A.faithful [] _ (by simp [Ready]) (.inl rfl) ready (.inl rfl) h).2 rfl
  contradiction

theorem exactImage (f : Collapse.Facts ctx M ρ) (A : Collections.Algebra M .list v.r)
    (ok : v.check ctx = true) (z) :
    M.unionOf ρ v.after z ↔ M.unionOf ρ v.before z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,done⟩ := of_decide_eq_true ok
  simp only [View.after,View.before,Model.unionOf,List.mem_cons,List.not_mem_nil,or_false,
    or_and_right,exists_or,exists_eq_left]
  constructor
  · rintro (hz|⟨wrap,cz,hit⟩)
    · exact .inr ⟨hz,by rw [KSort.subst_id]; exact (Collapse.vertex_sound f done).2 _ hz,
        overlap f A ok⟩
    · obtain ⟨l,unit,rel⟩ := Model.app_unary.mp wrap
      have ur := Model.app_nullary.mp unit
      rw [Head.subst_id] at ur rel
      obtain rfl := (A.unit _).mp ur
      rw [KSort.subst_id] at cz
      have ct := inside f A ok [] (by simp [Ready])
      exact .inl ⟨⟨by rwa [KSort.subst_id],fun h => (nonempty f A ok ct rel).mp h rfl⟩,
        (middle ok z).mpr ⟨cz,_,ct,rel,(emptyFit A ok).mpr hit⟩⟩
  · rintro (⟨⟨cz,no⟩,mid⟩|⟨hz,_⟩)
    · obtain ⟨_,l,cl,rel,fit⟩ := (middle ok z).mp mid
      have eq : A.pack [] = l := Classical.byContradiction fun ne =>
        no ((nonempty f A ok cl rel).mpr ne)
      subst l
      have unit : M.denotes ρ (.app v.r.unit []) (A.pack []) :=
        Model.app_nullary.mpr (by rw [Head.subst_id]; exact (A.unit _).mpr rfl)
      exact .inr ⟨Model.app_unary.mpr ⟨_,unit,by rwa [Head.subst_id]⟩,cz,(emptyFit A ok).mp fit⟩
    · exact .inl hz

theorem sound {std : Standard} {x : Request} {w : Frame} {η : Valuation w.M}
    (support : Backend.runtime.Supports std) (valid : P1.Answerable x)
    (hw : w.Realizes std x) (sorted : η.Sorted w.sig KSort.var)
    {fs out} (hit : reduce (Context.make x (Backend.runtime.host x)) fs = some out) (z) :
    w.M.unionOf η out z ↔ w.M.unionOf η fs z := by
  unfold reduce at hit
  obtain ⟨⟨ty,mk⟩,shape,hit⟩ := CheckedCall.bind_some hit
  obtain ⟨r,role,hit⟩ := CheckedCall.bind_some hit
  obtain ⟨check,eq⟩ := CheckedCall.guard_some hit
  obtain ⟨ok,same⟩ := Bool.and_eq_true_iff.mp check
  have hooks : Backend.conversions.hooks x.signature w.choice w.M := support.laws hw
  obtain ⟨A⟩ := hooks.1.1.1.1.1.1.2.1.basic.ops role
  have roles : (mk r).r = r := by
    unfold read at shape
    split at shape
    · cases Option.some.inj shape; rfl
    · contradiction
  have alg : Collections.Algebra w.M .list (mk r).r := by rw [roles]; exact A.toAlgebra
  rw [eq_of_beq same,← Option.some.inj eq]
  exact exactImage (Collapse.facts support valid hw sorted) alg ok z

end KoreLean.Rulings.ListFrame
