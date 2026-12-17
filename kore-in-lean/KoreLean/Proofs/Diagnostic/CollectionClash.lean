import KoreLean.Rulings.CollectionClash
import KoreLean.Proofs.Generated.Runtime

namespace KoreLean.Rulings.CollectionClash

open Exec Builtin Collections
open Exec.Normalize Exec.Guards

variable {ctx : Context} {M : Model} {ρ : Valuation M} {accept : Pat → Bool}
  {cmp : Pat → Pat → Option Bool} {k : Kind} {r : Roles} {s : KSort} {p q : Pat}

private theorem unequal (A : Algebra M k r) (a : Items M ρ accept cmp)
    {xs ys : Rows Pat} (lx : Ready k (fun p => accept p = true) xs)
    (ly : Ready k (fun p => accept p = true) ys)
    (left : Represents A ρ p (liftRows a.value xs))
    (right : Represents A ρ q (liftRows a.value ys))
    (dis : different k cmp xs ys = true)
    (same : ∀ z, M.denotes ρ p z ↔ M.denotes ρ q z) : False := by
  simp only [different, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq, bne_iff_ne] at dis
  obtain ⟨valid, diff⟩ := dis
  have vy : Valid k (liftRows a.value ys) := by
    rcases valid with list | short
    · exact .inl list
    · right
      cases ys with
      | nil => simp [liftRows]
      | cons h t =>
        cases t
        · simp [liftRows]
        · simp at short
  obtain ⟨vx,eq⟩ := (left _).mp ((same _).mpr ((right _).mpr ⟨vy,rfl⟩))
  obtain ⟨perm,order⟩ := A.faithful _ _ (a.ready lx) vx (a.ready ly) vy eq
  rcases diff with len | ⟨list,diff⟩
  · exact len (by simpa [liftRows] using perm.length_eq)
  split at diff
  next x l y m =>
    have heads := (List.cons.inj (order list)).1
    have unequal := a.reflects _ _ (lx x (by simp)).1 (ly y (by simp)).1 false
      (beq_iff_eq.mp diff)
    exact Bool.false_ne_true (unequal.mpr (congrArg Prod.fst heads))
  next => contradiction

private theorem represents (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (sorted : ρ.Sorted ctx.sig KSort.var) (A : Algebra M k r) (a : Items M ρ accept cmp)
    (hp : Checked ctx.sig [] s p) {xs : Rows Pat}
    (seen : (read k r accept p <|> read k r accept (ctx.normalize p)) = some xs) :
    Ready k (fun q => accept q = true) xs ∧ Represents A ρ p (liftRows a.value xs) := by
  cases h : read k r accept p with
  | some rows =>
    rw [h] at seen
    cases Option.some.inj seen
    exact read_sound A a h
  | none =>
    rw [h] at seen
    obtain ⟨ready,rep⟩ := read_sound A a (p := ctx.normalize p) seen
    exact ⟨ready, fun z => by rw [(Normalize.normalize b sep eqs _ _ hp).meaning ρ sorted]; exact rep z⟩

private theorem any_some {α : Type} {v : Option α} {f : α → Bool} (ok : v.any f = true) :
    ∃ a, v = some a ∧ f a = true := by
  cases v with
  | none => contradiction
  | some a => exact ⟨a,rfl,ok⟩

private theorem impossible {std : Standard} (laws : Backend.runtime.Supports std)
    {x : Request} (valid : P1.Answerable x) {i : Refute.Instance}
    (ok : check (Context.make x (Backend.runtime.host x)) (Equality.reader (Backend.cache x)) i =
      true) : ¬ P3 std x := by
  rintro ⟨M,c,u,ext,lawful⟩
  let w : Frame := ⟨std,x.signature,c,M,u⟩
  have hw : w.Realizes std x := ⟨rfl,rfl,ext,lawful⟩
  have b := Backend.runtime_sound.basis laws valid w hw
  obtain ⟨s,_,known⟩ := valid.start_sort
  obtain ⟨z,_⟩ := b.model.nonempty s known
  obtain ⟨ρ,sorted⟩ := valuation_exists b.model KSort.var z
  have sep := separates valid hw b.tokens
  have eqs := indexes (host := Backend.runtime.host x) valid hw
  have hooks : Backend.conversions.hooks x.signature w.choice w.M := laws.laws hw
  have coll := hooks.1.1.1.1.1.1.2.1.basic
  obtain ⟨a⟩ := Equality.reader_sound (Backend.cache x) x.signature x.readings w.choice ext M
    lawful.text.sorted (Backend.reader_laws valid hw hooks.1.1.1.1.1.1.1) ρ sorted
  unfold check at ok
  split at ok
  next t v p q shape =>
    obtain ⟨both,good⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨failed,mem⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨f,hf,e⟩ := List.any_eq_true.mp mem
    obtain ⟨_,here⟩ := instance_holds b lawful.text sorted (i := i) (of_decide_eq_true e ▸ hf) good
    have typed := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).2
    rw [shape] at here typed
    have hp := (Checked.of_patternOK (s := v) rfl typed).comparison
    obtain ⟨k,_,role⟩ := List.any_eq_true.mp failed
    obtain ⟨r,hr,dis⟩ := any_some role
    obtain ⟨A⟩ := coll.ops hr
    obtain ⟨_,hx,rest⟩ := any_some dis
    obtain ⟨_,hy,diff⟩ := any_some rest
    obtain ⟨lx,rx⟩ := represents b sep eqs sorted A.toAlgebra a hp.1 hx
    obtain ⟨ly,ry⟩ := represents b sep eqs sorted A.toAlgebra a hp.2 hy
    exact unequal A.toAlgebra a lx ly rx ry diff here.2
  next => contradiction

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

private theorem calls (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (sorted : ρ.Sorted ctx.sig KSort.var) {f g : Head}
    (same : M.denotes ρ p = M.denotes ρ q)
    (dis : separatesCalls ctx s f g p q = true) : False := by
  simp only [separatesCalls, typed, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at dis
  obtain ⟨⟨⟨⟨ca,ta⟩,⟨cb,tb⟩⟩,⟨cc,tc⟩⟩,dis⟩ := dis
  have a := Checked.of_patternOK ta ca
  have e := Checked.of_patternOK tc cc
  have l := Normalize.normalize b sep eqs _ _ a
  have d := Normalize.normalize b sep eqs _ _ (Checked.of_patternOK tb cb)
  have eq : M.denotes ρ (.app g [p]) = M.denotes ρ (.app g [q]) := by
    funext z
    apply propext
    rw [Model.denotes,Model.denotes,Model.app_unary,Model.app_unary]
    exact exists_congr fun v => and_congr_left' (Iff.of_eq (congrFun same v))
  rcases dis with ⟨rfl,apart⟩ | ⟨⟨apart,norm⟩,live⟩
  · apply distinct b sep l.checked d.checked apart ρ sorted
    rw [← l.meaning ρ sorted,← d.meaning ρ sorted,eq]
    exact fun _ => Iff.rfl
  · obtain ⟨z,hz⟩ := b.inhabited ρ sorted _ l.checked.2 live
    have ha : M.denotes ρ (.app f [p]) z := by rw [l.meaning ρ sorted]; exact hz
    have he : M.denotes ρ (.app g [p]) z := by rw [eq,d.meaning ρ sorted,← norm]; exact hz
    rcases Bool.or_eq_true_iff.mp apart with lt|gt
    · exact sep _ _ _ a e ρ sorted lt z ha he
    · exact sep _ _ _ e a ρ sorted gt z he ha

variable {std : Standard} {c : Choice} {u : Formula → Nat}

private theorem atom (b : Basis ctx M) (sorted : ρ.Sorted ctx.sig KSort.var)
    {g : Head} (ok : Refute.vertex ctx s (.app g []) = true) :
    ∃ z, M.carrier s z ∧ ∀ η, M.denotes η (.app g []) z := by
  simp only [Refute.vertex,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨ty,pat⟩,live⟩ := ok
  obtain ⟨z,hz⟩ := b.inhabited ρ sorted _ (Checked.of_patternOK ty pat).2 live
  exact ⟨z,Model.Sorted.of_patternOK b.model pat ty sorted _ hz,
    fun _ => Model.app_nullary.mpr (Model.app_nullary.mp hz)⟩

private theorem chunk_live (b : Basis ctx M) (text : ModelsText std ctx.sig c u M)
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

private theorem common (b : Basis ctx M) (text : ModelsText std ctx.sig c u M)
    (sorted : ρ.Sorted ctx.sig KSort.var) (A : Algebra M .list r)
    (one : Refute.Unique M item) (z : M.Val) (hz : M.carrier item z)
    {d : Swap} (x : Checked ctx.sig [] r.sort d.x) (y : Checked ctx.sig [] r.sort d.y)
    (ok : shared ctx d r = true) : False := by
  obtain ⟨_,_,test⟩ := List.any_eq_true.mp ok
  split at test
  next v _ _ _ _ =>
    simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,typed] at test
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,el⟩,ty⟩,⟨pat,out⟩⟩,live⟩,dis⟩,l⟩,h⟩,left⟩,right⟩ := test
    obtain ⟨a,ha⟩ := chunk_live b text sorted left
    obtain ⟨j,hj⟩ := chunk_live b text sorted right
    have ca := (b.sorted sorted x).2 _ (ha ρ)
    have cj := (b.sorted sorted y).2 _ (hj ρ)
    rw [KSort.subst_id] at ca cj
    obtain ⟨xs,tx,vx,ax⟩ := A.generated _ ca
    obtain ⟨ys,ty',vy,ay⟩ := A.generated _ cj
    let w := A.pack (xs ++ ys)
    have rel : M.rel r.concat [a,j] w := by
      rw [← ax,← ay,A.join _ _ tx ty' vx vy]
      exact ⟨.inl rfl,rfl⟩
    have rev := (commute A one z hz ca cj).mp rel
    have p (η) : M.denotes η (.app r.concat [d.x,d.y]) w :=
      Model.app_binary.mpr ⟨a,j,ha η,hj η,by rw [Head.subst_id]; exact rel⟩
    have q (η) : M.denotes η (.app r.concat [d.y,d.x]) w :=
      Model.app_binary.mpr ⟨j,a,hj η,ha η,by rw [Head.subst_id]; exact rev⟩
    have car : M.carrier (v.ty.subst KSort.var) w := by
      rw [ty,KSort.subst_id]
      exact Model.Sorted.of_patternOK b.model pat out sorted _ (p ρ)
    obtain ⟨t,ct,hit⟩ := atom b sorted live
    have top : M.carrier (d.out.subst KSort.var) t := by simpa [KSort.subst_id] using ct
    have self : M.denotes (ρ.put v w) (.var v) w := by simp [Model.denotes,Model.denote,el,Valuation.put]
    have hl := (Refute.forced text (sorted.put car) l ct).2
      ⟨top,⟨top,⟨w,self,p _⟩⟩,top⟩
    have hr := (Refute.forced text (sorted.put car) h ct).2
      ⟨top,⟨top,⟨w,self,q _⟩⟩,top⟩
    exact (Refute.forced text (sorted.put car) dis ct).2
      ⟨(hl.2 t).mpr ⟨hit _,top⟩,(hr.2 t).mpr ⟨hit _,top⟩⟩
  next => contradiction

private theorem exchange {std : Standard} (laws : Backend.runtime.Supports std)
    {x : Request} (valid : P1.Answerable x) {d : Swap}
    (ok : d.check (Context.make x (Backend.runtime.host x)) = true) : ¬ P3 std x := by
  rintro ⟨M,c,u,ext,lawful⟩
  let w : Frame := ⟨std,x.signature,c,M,u⟩
  have hw : w.Realizes std x := ⟨rfl,rfl,ext,lawful⟩
  have b := Backend.runtime_sound.basis laws valid w hw
  obtain ⟨s,_,known⟩ := valid.start_sort
  obtain ⟨z,_⟩ := b.model.nonempty s known
  obtain ⟨ρ,sorted⟩ := valuation_exists b.model KSort.var z
  have hooks : Backend.conversions.hooks x.signature w.choice w.M := laws.laws hw
  obtain ⟨bound,role⟩ := Bool.and_eq_true_iff.mp ok
  have one := Refute.limited b lawful.text sorted bound
  have good : x.signature.sortOK [] item = true := by
    cases e : d.bound <;> simp only [e,Refute.Limit.check,Refute.stated,Bool.and_eq_true] at bound <;>
      exact bound.2.1
  obtain ⟨v,hv⟩ := b.model.nonempty item good
  obtain ⟨r,hr,ok⟩ := any_some role
  obtain ⟨A⟩ := hooks.1.1.1.1.1.1.2.1.basic.ops hr
  simp only [typed,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨cx,tx⟩,⟨cy,ty⟩⟩,dis⟩ := ok
  rcases Bool.or_eq_true_iff.mp dis with dis|share
  case inr =>
    exact common (d := d) b lawful.text sorted A.toAlgebra one v hv
      (Checked.of_patternOK tx cx) (Checked.of_patternOK ty cy) share
  apply calls b (separates valid hw b.tokens) (indexes valid hw) sorted _ dis
  funext y
  apply propext
  rw [Model.denotes,Model.denotes,Model.app_binary,Model.app_binary,Head.subst_id]
  constructor
  · rintro ⟨i,j,hi,hj,rel⟩
    exact ⟨j,i,hj,hi,(commute A.toAlgebra one v hv
      (Model.Sorted.of_patternOK b.model cx tx sorted _ hi)
      (Model.Sorted.of_patternOK b.model cy ty sorted _ hj)).mp rel⟩
  · rintro ⟨i,j,hi,hj,rel⟩
    exact ⟨j,i,hj,hi,(commute A.toAlgebra one v hv
      (Model.Sorted.of_patternOK b.model cy ty sorted _ hi)
      (Model.Sorted.of_patternOK b.model cx tx sorted _ hj)).mp rel⟩

private theorem missing_impossible (laws : Backend.runtime.Supports std)
    {x : Request} (valid : P1.Answerable x)
    (ok : missingItem (Context.make x (Backend.runtime.host x)) = true) : ¬ P3 std x := by
  rintro ⟨M,c,u,ext,lawful⟩
  let w : Frame := ⟨std,x.signature,c,M,u⟩
  have hw : w.Realizes std x := ⟨rfl,rfl,ext,lawful⟩
  have b := Backend.runtime_sound.basis laws valid w hw
  obtain ⟨s,_,known⟩ := valid.start_sort
  obtain ⟨z,_⟩ := b.model.nonempty s known
  obtain ⟨ρ,sorted⟩ := valuation_exists b.model KSort.var z
  have hooks : Backend.conversions.hooks x.signature w.choice w.M := laws.laws hw
  have coll := hooks.1.1.1.1.1.1.2.1.basic
  obtain ⟨_,_,test⟩ := List.any_eq_true.mp ok
  split at test
  next =>
    obtain ⟨_,_,sel⟩ := any_some test
    obtain ⟨r,role,hit⟩ := any_some sel
    obtain ⟨_,_,check⟩ := List.any_eq_true.mp hit
    simp only [absent,Bool.and_eq_true,beq_iff_eq] at check
    obtain ⟨⟨⟨⟨⟨⟨⟨bound,itemV⟩,listV⟩,ty⟩,dom⟩,op⟩,ne⟩,law⟩ := check
    have one := Refute.limited b lawful.text sorted bound
    obtain ⟨i,hi,ha⟩ := atom b sorted itemV
    obtain ⟨k,hk,hl⟩ := atom b sorted listV
    obtain ⟨A⟩ := coll.ops role
    obtain ⟨rep⟩ := coll.bools _ ty dom
    obtain ⟨xs,ready,good,rfl⟩ := A.generated k hk
    have occurs : i ∈ xs.map Prod.fst := by
      cases xs with
      | nil =>
        apply False.elim
        apply (Refute.forced lawful.text sorted ne hk).2
        exact ⟨hl ρ,Model.app_nullary.mpr (by rw [Head.subst_id]; exact (A.unit _).mpr rfl)⟩
      | cons a as =>
        exact List.mem_map.mpr ⟨a,.head _,one _ _ (ready a (.head _)).1 hi⟩
    have rule := A.member _ _ (named_sound op) dom rep _ ⟨ready,good⟩ i hi true
      (iff_of_true rfl occurs)
    let t := rep.encode true
    have ct := (rep.carrier t).mpr ⟨true,rfl⟩
    have bad := ((Refute.forced lawful.text sorted law ct).2 t).mp
      (Model.app_binary.mpr ⟨i,_,ha ρ,hl ρ,by rw [Head.subst_id]; exact (rule t).mpr rfl⟩)
    rw [Model.denote,KSort.subst_id] at bad
    obtain ⟨v,hv,eq⟩ := (rep.tokens "false" ⟨false,rfl⟩ t).mp bad
    cases rep.injective v true eq
    contradiction
  next => contradiction

private theorem cited {std : Standard} (laws : Backend.runtime.Supports std)
    {x : Request} (valid : P1.Answerable x) {es : List Entry}
    (ok : citations (Context.make x (Backend.runtime.host x)) (Backend.cache x) x = some es) :
    ¬ P3 std x := by
  unfold citations at ok
  split at ok
  next i found => exact impossible laws valid (i := i) (List.find?_some found)
  next =>
    split at ok
    next yes => exact missing_impossible laws valid yes
    obtain ⟨d,found,_⟩ := Option.map_eq_some_iff.mp ok
    unfold swap? at found
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,ok⟩ := List.exists_of_findSome?_eq_some rest
    split at ok
    next =>
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,_,rest⟩ := List.exists_of_findSome?_eq_some rest
      obtain ⟨_,_,rest⟩ := List.exists_of_findSome?_eq_some rest
      obtain ⟨test,result⟩ := CheckedCall.guard_some rest
      cases Option.some.inj result
      exact exchange laws valid test
    next => contradiction

def detector : Detector := fun x fs =>
  detect (Backend.cache x) (Backend.runtime.host x) x <|> Backend.detect x fs

theorem sound (priority : Choice → Formula → Option Nat) (rules : Judgments) :
    Detector.Sound (catalogueFor Backend.runtime (Structural.deployed priority) rules) detector := by
  intro x hx fs e held found
  unfold detector at found
  cases h : detect (Backend.cache x) (Backend.runtime.host x) x with
  | none =>
    rw [h] at found
    exact Backend.detect_sound priority rules x hx fs e held found
  | some answer =>
    rw [h] at found
    cases Option.some.inj found
    unfold detect at h
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨es,ok,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨ids,cited,result⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj result
    exact ⟨fun id mem => .inr (.inr (.inl (Refute.citing_bears cited id mem))),
      CollectionClash.cited (Backend.deployed_support priority) ((P1.Spec.answerable_iff x).mpr hx) ok⟩

end KoreLean.Rulings.CollectionClash
