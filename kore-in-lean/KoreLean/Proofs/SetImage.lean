import KoreLean.Rulings.SetImage
import KoreLean.Proofs.Structural.Collapse

namespace KoreLean.Rulings.SetImage
open Exec Builtin

variable {w : Frame} {x : Request} {std : Standard} {q : Pair}
  {M : Model} {ρ : Valuation M} {ctx : Context} {s : KSort}

def Two (M : Model) (s : KSort) :=
  ∀ a b z, M.carrier s a → M.carrier s b → M.carrier s z → a ≠ z → b ≠ z → a = b

theorem two (f : Collapse.Facts ctx M ρ) (ok : small ctx s = true) : Two M s := by
  simp only [small,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨r⟩ := f.bools _ ok.1 ok.2
  intro a b z ha hb hz
  obtain ⟨i,rfl⟩ := (r.carrier _).mp ha
  obtain ⟨j,rfl⟩ := (r.carrier _).mp hb
  obtain ⟨k,rfl⟩ := (r.carrier _).mp hz
  cases i <;> cases j <;> cases k <;> simp

theorem one (f : Collapse.Facts ctx M ρ) (ok : packed ctx s = true) :
    ∀ a b, M.carrier s a → M.carrier s b → a = b := by
  obtain ⟨d,_,hit⟩ := List.any_eq_true.mp ok
  simp only [Bool.and_eq_true] at hit
  obtain ⟨⟨⟨tiny,prof⟩,full⟩,inject⟩ := hit
  have typed := Collapse.profiled prof
  have total := f.total _ typed full
  have inj := f.b.injective _ typed inject
  have out := f.b.model.symbols _ _ _ typed.1 typed.2
  intro a b ha hb
  apply Classical.byContradiction
  intro ne
  obtain ⟨u,hu⟩ := total [a,a] ⟨ha,ha,trivial⟩
  obtain ⟨v,hv⟩ := total [a,b] ⟨ha,hb,trivial⟩
  obtain ⟨y,hy⟩ := total [b,b] ⟨hb,hb,trivial⟩
  have same := two f tiny u v y (out [a,a] ⟨ha,ha,trivial⟩ u hu)
    (out [a,b] ⟨ha,hb,trivial⟩ v hv) (out [b,b] ⟨hb,hb,trivial⟩ y hy)
    (fun e => ne (List.cons.inj (inj [a,a] [b,b] ⟨ha,ha,trivial⟩ ⟨hb,hb,trivial⟩ y (e ▸ hu) hy)).1)
    (fun e => ne (List.cons.inj (inj [a,b] [b,b] ⟨ha,hb,trivial⟩ ⟨hb,hb,trivial⟩ y (e ▸ hv) hy)).1)
  exact ne (List.cons.inj (List.cons.inj
    (inj [a,a] [a,b] ⟨ha,ha,trivial⟩ ⟨ha,hb,trivial⟩ v (same ▸ hu) hv)).2).1

theorem covered_one (valid : P1.Answerable x) (hw : w.Realizes std x)
    {host : Host} (b : Normalize.Basis (Context.make x host) w.M)
    (ok : covered (Context.make x host) s = true) :
    ∀ a b, w.M.carrier s a → w.M.carrier s b → a = b := by
  obtain ⟨⟨t,hs⟩,mem,test⟩ := List.any_eq_true.mp ok
  cases hs with
  | nil => contradiction
  | cons h rest => cases rest with
   | cons => contradiction
   | nil =>
    simp only [Bool.and_eq_true,beq_iff_eq] at test
    obtain ⟨⟨eqSort,pr⟩,func⟩ := test
    subst s
    have profile := Collapse.profiled pr
    have total := Context.functional_sound (host := host) valid hw
      (op := ⟨h,[],t⟩) (by rw [hw.2.1]; exact profile) func
    have hit (a) (ha : w.M.carrier t a) : w.M.rel h [] a := by
      rcases Normalize.coversAt b (Normalize.indexes valid hw) mem a ha with bad|gen
      · contradiction
      obtain ⟨⟨g,ts,u⟩,⟨head,lookup,_⟩,_,vs,typed,rel⟩ := gen
      have eq : g = h := List.mem_singleton.mp head
      subst g
      have empty : ts = [] := (Prod.mk.inj (Option.some.inj (lookup.symm.trans profile.1))).1
      subst ts
      cases vs with
      | nil => exact rel
      | cons => contradiction
    exact fun a b ha hb => total.2 [] trivial a b (hit a ha) (hit b hb)

def imageOf (M : Model) (t : KSort) (n : String) (z : M.Val) :=
  ∃ a, M.carrier t a ∧ M.rel ⟨n,[]⟩ [a] z

theorem result (q : Pair) (ρ : Valuation M) (z : M.Val) :
    M.denotes ρ q.result z ↔ imageOf M q.v.ty q.right z ∧
      M.carrier q.s z ∧ ¬ imageOf M q.v.ty q.left z := by
  simp [Pair.result,call,Model.denotes,Model.denote,Model.quantify,Model.binary,Model.unary,
    Model.denoteArgs,Valuation.put,Head.subst,KSort.subst_id,imageOf]
  constructor
  · rintro ⟨a,ha,hb,hc,hd⟩
    exact ⟨⟨a,ha,hb⟩,hc,hd⟩
  · rintro ⟨⟨a,ha,hb⟩,hc,hd⟩
    exact ⟨a,ha,hb,hc,hd⟩

theorem last {α : Type} {R : α → α → Prop} {a z : α} (path : Path R a z) :
    a = z ∨ ∃ b, R b z := by
  induction path with
  | refl => exact .inl rfl
  | cons step _ ih =>
    rcases ih with rfl|hit
    · exact .inr ⟨_,step⟩
    · exact .inr hit

private theorem relay {α : Type} {p : α → Prop} {r : List α → Prop} :
    (∃ xs x, (xs = [x] ∧ p x) ∧ r xs) ↔ ∃ x, p x ∧ r [x] := by
  constructor
  · rintro ⟨_,x,⟨rfl,h⟩,g⟩
    exact ⟨x,h,g⟩
  · rintro ⟨x,h,g⟩
    exact ⟨[x],x,⟨rfl,h⟩,g⟩

theorem solve_sound (laws : Backend.runtime.Supports std) (valid : P1.Answerable x)
    {fs : List Pat} (ok : solve (Context.make x (Backend.runtime.host x)) x q = some fs) :
    P2 std x fs := by
  unfold solve at ok
  obtain ⟨check,ok⟩ := CheckedCall.guard_some ok
  unfold Pair.check at check
  obtain ⟨kind,ground,input,start,rules,ty,good,_,blocking,ps,seed,pl,full,pr,funR⟩ :=
    of_decide_eq_true check
  intro w hw s hs η sorted z
  have f := Collapse.facts laws valid hw sorted
  have shape := Collapse.profiled pl
  have shapeR := Collapse.profiled pr
  have rhs := Context.functional_sound (host := Backend.runtime.host x) valid hw
    (op := ⟨⟨q.right,[]⟩,[q.v.ty],q.s⟩) (by rw [hw.2.1]; exact shapeR) funR
  have out := f.b.model.symbols _ _ _ shape.1 shape.2
  have outR := f.b.model.symbols _ _ _ shapeR.1 shapeR.2
  have only : w.sig.rules = [q.rule] := hw.2.1.symm ▸ rules
  have lt : s = q.s := Option.some.inj (hs.symm.trans ty)
  subst s
  have fits (σ : SortEnv) (ν : Valuation w.M) (hν : ν.Sorted w.sig σ) :
      Included (ν.sets q.v) (w.M.carrier q.v.ty) := by
    have fixed := KSort.subst_ground σ _ input
    simpa only [fixed] using (hν q.v (by rw [fixed,hw.2.1]; exact good)).2
  have left (σ : SortEnv) (ν : Valuation w.M) (a : w.M.Val) :
      w.M.denote σ ν q.rule.lhs a ↔ (q.guarded = true → w.M.carrier q.s a) ∧
        (∃ i, ν.sets q.v i ∧ w.M.rel ⟨q.left,[]⟩ [i] a) := by
    cases g : q.guarded <;> simp [Pair.rule,g,Rule.lhs,call,Model.denote,
      Model.denoteArgs,← exists_and_right,Model.binary,kind,Head.subst,KSort.subst_ground σ _ ground]
    all_goals first | exact relay | intro _; exact relay
  have right (σ : SortEnv) (ν : Valuation w.M) (a : w.M.Val) :
      w.M.denote σ ν q.rule.rhs a ↔ ∃ i, ν.sets q.v i ∧ w.M.rel ⟨q.right,[]⟩ [i] a := by
    simp [Pair.rule,call,Model.denote,Model.denoteArgs,← exists_and_right,kind,Head.subst]
    exact relay
  have matchAt (i a : w.M.Val) (hi : w.M.carrier q.v.ty i)
      (hit : w.M.rel ⟨q.left,[]⟩ [i] a) :
      w.MatchAt q.s q.rule KSort.var (η.putSet q.v (fun y => y = i)) a := by
    refine ⟨by simp [only],fun _ h => False.elim (List.not_mem_nil h),
      KSort.subst_id _,Normalize.Sorted.putSet sorted (fun _ e => e.symm ▸ hi),
      (left _ _ _).mpr ⟨fun _ => out [i] ⟨hi,trivial⟩ a hit,i,?_,hit⟩⟩
    simp [Valuation.putSet]
  have applies (a) (img : imageOf w.M q.v.ty q.left a) : w.Applies q.s q.rule a := by
    obtain ⟨i,hi,h⟩ := img
    exact ⟨_,_,matchAt i a hi h,.inl (hw.2.2.1 _ _ blocking)⟩
  have final (a) (no : ¬ imageOf w.M q.v.ty q.left a) : w.Final q.s a := by
    rintro r ⟨σ,ν,⟨mem,_,_,hν,l⟩,_⟩
    rw [only,List.mem_singleton] at mem
    subst r
    obtain ⟨i,hi,h⟩ := ((left _ _ _).mp l).2
    exact no ⟨i,fits σ ν hν i hi,h⟩
  have dest (a) (step : w.M.step q.s a z) : imageOf w.M q.v.ty q.right z := by
    obtain ⟨r,σ,ν,_,⟨mem,_,_,hν,_⟩,hit⟩ := hw.2.2.2.closure _ _ _ step
    rw [only,List.mem_singleton] at mem
    subst r
    obtain ⟨i,hi,h⟩ := (right _ _ _).mp hit
    exact ⟨i,fits σ ν hν i hi,h⟩
  have startAt (a) : w.M.denotes η x.start a ↔
      ∃ i, w.M.rel ⟨q.seed,[]⟩ [] i ∧ w.M.rel ⟨q.left,[]⟩ [i] a := by
    rw [start]
    simp [Pair.start,call,Model.denotes,Model.denote,Model.denoteArgs,← exists_and_right,Head.subst]
    exact relay
  have shapeS := Collapse.profiled ps
  have seedIn := f.b.model.symbols _ _ _ shapeS.1 shapeS.2 [] trivial
  have bound (endAt : w.Fin q.s (w.M.denotes η x.start) z) :
      imageOf w.M q.v.ty q.right z ∧ w.M.carrier q.s z ∧ ¬ imageOf w.M q.v.ty q.left z := by
    obtain ⟨⟨a,ha,path⟩,done⟩ := endAt
    have no : ¬ imageOf w.M q.v.ty q.left z := fun h => done _ (applies z h)
    rcases last path with rfl | ⟨b,step⟩
    · obtain ⟨i,hi,h⟩ := (startAt a).mp ha
      exact False.elim (no ⟨i,seedIn i hi,h⟩)
    · exact ⟨dest b step,(hw.2.2.2.text.sorted.steps _ _ _ step).2,no⟩
  obtain ⟨i,hi⟩ := f.total _ shapeS seed [] trivial
  obtain ⟨a,ha⟩ := f.total _ shape full [i] ⟨seedIn i hi,trivial⟩
  have ha' := out [i] ⟨seedIn i hi,trivial⟩ a ha
  have img : imageOf w.M q.v.ty q.left a := ⟨i,seedIn i hi,ha⟩
  split at ok
  next tiny =>
    have eq : [q.result] = fs := Option.some.inj ok
    subst fs
    simp only [Model.unionOf,List.mem_singleton,exists_eq_left,result]
    refine ⟨?_,bound⟩
    rintro ⟨⟨j,hj,hz⟩,hz',no⟩
    obtain ⟨b,hb⟩ := f.total _ shape full [j] ⟨hj,trivial⟩
    have same := two f tiny a b z ha' (out [j] ⟨hj,trivial⟩ b hb) hz'
      (fun e => no (e ▸ img)) (fun e => no ⟨j,hj,e ▸ hb⟩)
    subst b
    have enabled := Frame.enabled_single only (applies a img)
    have step := Frame.step_of_unique hw.2.2.2 enabled (matchAt j a hj hb)
      ((right _ _ z).mpr ⟨j,by simp [Valuation.putSet],hz⟩) (by
        intro y hy
        obtain ⟨u,hu,h⟩ := (right _ _ y).mp hy
        simp [Valuation.putSet] at hu
        subst u
        exact rhs.2 [j] ⟨hj,trivial⟩ y z h hz)
    exact ⟨⟨a,(startAt a).mpr ⟨i,hi,ha⟩,.cons step (.refl _)⟩,final z no⟩
  next =>
    obtain ⟨pairBound,eq⟩ := CheckedCall.guard_some ok
    have nil : [] = fs := Option.some.inj eq
    subst fs
    simp only [Model.unionOf,List.not_mem_nil,false_and,exists_false, false_iff]
    intro h
    obtain ⟨_,hz,no⟩ := bound h
    have same : a = z := by
      rcases Bool.or_eq_true_iff.mp pairBound with pack|cover
      · exact one f pack a z ha' hz
      · exact covered_one valid hw f.b cover a z ha' hz
    exact no (same ▸ img)

theorem sound (laws : Backend.runtime.Supports std) (valid : P1.Answerable x)
    {e : End} (hit : detect (Backend.runtime.host x) x = some e) :
    ∃ fs, e = .finals fs ∧ Writable x fs ∧ P2 std x fs := by
  unfold detect at hit
  obtain ⟨_,_,hit⟩ := CheckedCall.bind_some hit
  obtain ⟨fs,ok,hit⟩ := CheckedCall.bind_some hit
  obtain ⟨write,eq⟩ := CheckedCall.guard_some hit
  exact ⟨fs,(Option.some.inj eq).symm,(writable_iff _ _).mp write,solve_sound laws valid ok⟩

end KoreLean.Rulings.SetImage

namespace KoreLean.Rulings.SetImage
open Exec Builtin

theorem sliced_sound {std : Standard} {x : Request} (laws : Backend.runtime.Supports std)
    (valid : P1.Answerable x) {e : End} (hit : sliced (Backend.runtime.host x) x = some e) :
    ∃ fs, e = .finals fs ∧ Writable x fs ∧ P2 std x fs := by
  unfold sliced at hit
  obtain ⟨q,_,hit⟩ := CheckedCall.bind_some hit
  obtain ⟨pass,eq⟩ := CheckedCall.guard_some hit
  obtain ⟨test,write⟩ := Bool.and_eq_true_iff.mp pass
  refine ⟨_,(Option.some.inj eq).symm,(writable_iff _ _).mp write,?_⟩
  unfold Slice.check at test
  obtain ⟨ground,input,start,rules,ty,good,_,blocking,ps,total,pr,sep,mode⟩ := of_decide_eq_true test
  intro w hw s hs ρ sorted z
  have same := Option.some.inj (hs.symm.trans ty)
  subst s
  have f := Collapse.facts laws valid hw sorted
  have seed := Collapse.profiled ps
  have wrap := Collapse.profiled pr
  have apart := f.disjoint _ _ seed wrap rfl sep
  have only : w.sig.rules = [q.rule] := hw.2.1.symm ▸ rules
  let source := w.M.rel ⟨q.seed,[]⟩ []
  let target := fun y => ∃ i, w.M.token q.input q.text i ∧ w.M.rel ⟨q.wrap,[]⟩ [i] y
  have left (σ) (η : Valuation w.M) (a) : w.M.denote σ η q.rule.lhs a ↔ source a := by
    exact Model.app_nullary
  have result (σ) (η : Valuation w.M) (a) : w.M.denote σ η q.result a ↔ target a := by
    unfold Slice.result call
    rw [Model.app_unary]
    simp only [Model.denote,KSort.subst_ground σ _ input]
    exact Iff.rfl
  have right (σ) (η : Valuation w.M) (a) : w.M.denote σ η q.rule.rhs a ↔
      (q.varName.isSome = true → η.sets q.var a) ∧ target a := by
    cases h : q.varName.isSome
    · simp only [Slice.rule,h,Bool.false_eq_true,ite_false,false_implies,true_and]
      exact result σ η a
    · simp only [Slice.rule,h,ite_true,true_implies]
      exact and_congr_right fun _ => result σ η a
  have inside (a) (t : target a) : w.M.carrier q.s a ∧ ¬ source a := by
    obtain ⟨i,hi,r⟩ := t
    have carried := f.b.model.tokens _ _ good i hi
    exact ⟨f.b.model.symbols _ _ _ wrap.1 wrap.2 [i] ⟨carried,trivial⟩ a r,
      fun h => apart a ⟨[],trivial,h⟩ ⟨[i],⟨carried,trivial⟩,r⟩⟩
  have matched (η : Valuation w.M) (hη : η.Sorted w.sig KSort.var) (a) (ha : source a) :
      w.MatchAt q.s q.rule KSort.var η a :=
    ⟨by simp [only],fun _ h => False.elim (List.not_mem_nil h),KSort.subst_id _,hη,(left _ _ _).mpr ha⟩
  have enabled (a) (ha : source a) : w.Enabled q.s q.rule a :=
    Frame.enabled_single only ⟨_,_,matched ρ sorted a ha,.inl (hw.2.2.1 _ _ blocking)⟩
  simp only [Model.unionOf,List.mem_singleton,exists_eq_left,Model.denotes,start,result]
  constructor
  · intro hz
    obtain ⟨a,ha⟩ := f.total _ seed total [] trivial
    obtain ⟨carried,no⟩ := inside z hz
    let η := ρ.putSet q.var (fun y => y = z)
    have hη : η.Sorted w.sig KSort.var := Normalize.Sorted.putSet sorted (fun _ e => e.symm ▸ carried)
    have step := Frame.step_of_unique hw.2.2.2 (enabled a ha) (matched η hη a ha)
      ((right _ _ z).mpr ⟨fun _ => by simp [η,Valuation.putSet],hz⟩) (by
        intro y hy
        obtain ⟨chosen,t⟩ := (right _ _ y).mp hy
        rcases mode with active|tiny
        · simpa [η,Valuation.putSet] using chosen active
        · obtain ⟨cy,ny⟩ := inside y t
          exact two f tiny y z a cy carried (f.b.model.symbols _ _ _ seed.1 seed.2 [] trivial a ha)
            (fun e => ny (e.symm ▸ ha)) (fun e => no (e.symm ▸ ha)))
    refine ⟨⟨a,(left _ _ _).mpr ha,.cons step (.refl _)⟩,?_⟩
    rintro r ⟨σ,ν,⟨mem,_,_,_,l⟩,_⟩
    rw [only,List.mem_singleton] at mem
    subst r
    exact no ((left σ ν z).mp l)
  · rintro ⟨⟨a,ha,path⟩,done⟩
    rcases last path with rfl|⟨b,step⟩
    · exact False.elim (done _ (enabled a ((left _ _ a).mp ha)).1)
    · obtain ⟨r,σ,ν,_,⟨mem,_⟩,targetHit⟩ := hw.2.2.2.closure _ _ _ step
      rw [only,List.mem_singleton] at mem
      subst r
      exact ((right σ ν z).mp targetHit).2

end KoreLean.Rulings.SetImage
