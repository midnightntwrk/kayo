import KoreLean.Builtins.Equality
import KoreLean.Builtins.RangeMap.Support
import KoreLean.Builtins.Float
import KoreLean.Builtins.ListUnit

namespace KoreLean.Builtin.Equality.Observed

open BinaryFloat
open Collections (Value item named_for)

/-- t143. A NaN has a format and cannot also denote a number.
    Neither the sign nor the identity of an unnamed NaN is assumed. -/
def Classes (sig : Signature) (choice : Choice) (M : Model) : Prop :=
  ∀ h t, Collections.Named sig h [kSort,kSort] t "KEQUAL.eq" →
    domainName? sig t = some booleans.hook →
    ∀ s, domainName? sig s = some "FLOAT.Float" →
    ∃ r : Interpretation sig choice M, Realizes r ∧
      ∀ f x v, r.nans s f v → r.describes s x v → x.value = .nan ∧ formatOf x = f

structure Laws (cache : Cache) (sig : Signature) (choice : Choice) (M : Model) : Prop where
  basic : Equality.Laws cache sig choice M
  floats : BinaryFloat.Laws sig choice M
  lists : Rulings.ListLaw sig M
  classes : Classes sig choice M
  ranges : rangeMapPlugin.spec sig choice M

structure Facts (u : Runtime) (choice : Choice) (M : Model) (ρ : Valuation M) : Prop where
  basis : Basis u choice M ρ
  laws : Laws u.cache u.sig choice M

/-- Compare only after proving that both expressions have one value. -/
def Pair (u : Runtime) (p q : Pat) (same : Bool) : Prop :=
  ∀ {choice M} {ρ : Valuation M}, Facts u choice M ρ →
    ∃ x y, Value M ρ p x ∧ Value M ρ q y ∧ (same = true ↔ x = y)

def Tuple (u : Runtime) (ps qs : List Pat) (same : Bool) : Prop :=
  ∀ {choice M} {ρ : Valuation M}, Facts u choice M ρ →
    ∃ xs ys, (∀ vs, M.denoteArgs KSort.var ρ ps vs ↔ vs = xs) ∧
      (∀ vs, M.denoteArgs KSort.var ρ qs vs ↔ vs = ys) ∧ (same = true ↔ xs = ys)

variable {u : Runtime} {p q : Pat} {ps qs : List Pat} {h : Head} {a b : Bool}

theorem cons {M : Model} {ρ : Valuation M} {x : M.Val} {xs : List M.Val}
    (vp : Value M ρ p x) (vs : ∀ ys, M.denoteArgs KSort.var ρ ps ys ↔ ys = xs) :
    ∀ ys, M.denoteArgs KSort.var ρ (p :: ps) ys ↔ ys = x :: xs := by
  intro ys
  rw [Model.denoteArgs]
  constructor
  · rintro ⟨y,zs,rfl,hy,hzs⟩
    rw [← (vp y).mp hy,(vs zs).mp hzs]
  · rintro rfl
    exact ⟨x,xs,rfl,(vp _).mpr rfl,(vs _).mpr rfl⟩

theorem combine (first : Pair u p q a) (rest : Tuple u ps qs b) :
    Tuple u (p :: ps) (q :: qs) (a && b) := by
  intro c M ρ f
  obtain ⟨x,y,vp,vq,eq⟩ := first f
  obtain ⟨xs,ys,vs,ws,es⟩ := rest f
  exact ⟨_,_,cons vp vs,cons vq ws,by rw [Bool.and_eq_true,eq,es,List.cons.injEq]⟩

theorem wrap (sub : Tuple u ps qs a) (one : u.cache.one h = true)
    (inj : a = true ∨ u.cache.injectiveOn h ps qs = true ∧ u.scalar.unrestricted h = true)
    (left : (Pat.app h ps).every (P1.nodeOK u.sig []) = true)
    (right : (Pat.app h qs).every (P1.nodeOK u.sig []) = true) :
    Pair u (.app h ps) (.app h qs) a := by
  intro c M ρ f
  obtain ⟨xs,ys,vp,vq,eq⟩ := sub f
  obtain ⟨ts,s,prof,args,kids⟩ := Exec.Context.app_profile left
  obtain ⟨us,t,other,more,rest⟩ := Exec.Context.app_profile right
  have e : (ts,s) = (us,t) := Option.some.inj (prof.1.symm.trans other.1)
  cases e
  have tx := f.basis.sorted.args_of_every _ _ kids args ρ f.basis.typed xs ((vp _).mpr rfl)
  have ty := f.basis.sorted.args_of_every _ _ rest more ρ f.basis.typed ys ((vq _).mpr rfl)
  have law := f.laws.basic.heads.1 _ prof one
  obtain ⟨x,hx,ox⟩ := M.functional_unique law tx
  obtain ⟨y,hy,oy⟩ := M.functional_unique law ty
  refine ⟨x,y,fun z => (app_value vp z).trans ⟨fun r => (ox z r).symm,fun e => e ▸ hx⟩,
    fun z => (app_value vq z).trans ⟨fun r => (oy z r).symm,fun e => e ▸ hy⟩, ?_⟩
  constructor
  · intro same
    exact ox y ((eq.mp same).symm ▸ hy) |>.symm
  · intro same
    rcases inj with yes | test
    · exact yes
    exact eq.mpr (f.laws.basic.heads.2.2.2.1 _ prof ps qs test.1 KSort.var ρ ρ xs ys ((vp _).mpr rfl) ((vq _).mpr rfl) tx ty x hx (same.symm ▸ hy))

def tokens (u : Runtime) (s : KSort) (t v : String) :
    Option {a // Pair u (.dv s t) (.dv s v) a} := do
  -- Do not search the entire theory for Float literals at other domains.
  if active : domainName? u.sig s == some "FLOAT.Float" && u.sig.sortOK [] s &&
      observesLiterals u.sig then
    let x ← (parseWithScale? true u.rs t).attach
    let y ← (parseWithScale? true u.rs v).attach
    if fixed : identified u.rs x.val = true ∧ identified u.rs y.val = true then
      return ⟨decide (x.val = y.val),by
        intro c M ρ f
        simp only [Bool.and_eq_true, beq_iff_eq] at active
        obtain ⟨r,_⟩ := f.laws.floats.models
        have dx := parseWithScale_sound f.basis.selected x.property
        have dy := parseWithScale_sound f.basis.selected y.property
        obtain ⟨i,_,vi⟩ := r.token s active.1.2 active.1.1 t _ dx
        obtain ⟨j,_,vj⟩ := r.token s active.1.2 active.1.1 v _ dy
        refine ⟨i,j,?_,?_,?_⟩
        · intro z; rw [Model.denotes,Model.denote,KSort.subst_id]; exact vi z
        · intro z; rw [Model.denotes,Model.denote,KSort.subst_id]; exact vj z
        · rw [decide_eq_true_eq]
          exact (r.identity active.2 s active.1.1 dx dy (identified_sound f.basis.selected fixed.1)
            (identified_sound f.basis.selected fixed.2) i j ((vi _).mpr rfl) ((vj _).mpr rfl)).symm⟩
    else none
  else none

def nanApart (u : Runtime) (p : Pat) (s : KSort) (t : String) :
    Option {a // Pair u p (.dv s t) a} := do
  let [.spread (.anyNaN fmt)] ← (operand u.sig u.rs p) | none
  let x ← (parseWithScale? true u.rs t).attach
  if ok : u.sig.result? p = some s ∧ u.sig.sortOK [] s = true ∧
      domainName? u.sig s = some "FLOAT.Float" ∧
      operand u.sig u.rs p = some [.spread (.anyNaN fmt)] ∧
      ¬ (x.val.value = .nan ∧ formatOf x.val = fmt) then
    u.sig.declarations.findSome? fun d =>
      if hookName? d.attrs != some "KEQUAL.eq" then none else
      let h : Head := ⟨d.name,[]⟩
      if active : Collections.named u.sig h [kSort,kSort] d.result "KEQUAL.eq" = true ∧
          domainName? u.sig d.result = some booleans.hook then
        some ⟨false,by
          intro c M ρ a
          obtain ⟨sp,good,dom,op,apart⟩ := ok
          obtain ⟨r,real,separate⟩ := a.laws.classes _ _ (Collections.named_sound active.1) active.2 s dom
          obtain ⟨i,vi,k,hk,rep⟩ := operand_sound r real a.laws.floats.index a.basis.selected ρ sp good op
          obtain rfl := List.mem_singleton.mp hk
          obtain ⟨j,desc,vj⟩ := r.token _ good dom t _ (parseWithScale_sound a.basis.selected x.property)
          refine ⟨i,j,fun z => (vi z).trans eq_comm,?_,?_⟩
          · intro z; rw [Model.denotes,Model.denote,KSort.subst_id]; exact vj z
          · exact ⟨fun bad => by contradiction,fun eq =>
              False.elim (apart (separate fmt x.val i rep.2 (eq.symm ▸ desc)))⟩⟩
      else none
  else none

theorem swap (ok : Pair u p q a) : Pair u q p a := by
  intro c M ρ f
  obtain ⟨x,y,vp,vq,eq⟩ := ok f
  exact ⟨y,x,vq,vp,eq.trans eq_comm⟩

def listValue (u : Runtime) (h : Head) (ps : List Pat) :
    Option {a // Pair u (.app h ps) (.app h ps) a} := do
  let call ← (call? u.sig h ps).attach
  match hit : ListUnit.run u call.val with
  | .singleton _ =>
    return ⟨true,by
      intro c M ρ f
      have sound := ListUnit.run_sound f.laws.lists f.basis
        (CheckedCall.of_call f.laws.basic.scalar.index call.property)
      rw [hit] at sound
      obtain ⟨_,x,v⟩ := sound
      obtain ⟨head,args,_⟩ := call_shape call.property
      rw [head,args] at v
      have val : Value M ρ (.app h ps) x := fun z => (v z).trans eq_comm
      exact ⟨x,x,val,val,iff_of_true rfl rfl⟩⟩
  | _ => none

def keyRuntime (u : Runtime) : RangeMap.Runtime :=
  ⟨u.sig,u.rs,RangeMap.keySort u.sig,RangeMap.reader.accept u.sig u.rs,
    RangeMap.reader.compare u.sig u.rs⟩

theorem rangeBasis {c M} {ρ : Valuation M} (f : Facts u c M ρ) :
    Nonempty (RangeMap.Basis (keyRuntime u) c M ρ) := by
  have spec := f.laws.ranges
  obtain ⟨atoms⟩ := RangeMap.reader_sound _ u.rs _ f.basis.selected _ f.basis.sorted
    spec.2 ρ f.basis.typed
  exact ⟨⟨spec.1,spec.2.2.2.2.1,f.basis.selected,f.basis.sorted,atoms⟩⟩

def keyPair (u : Runtime) (p q : Pat) : Option {a // Pair u p q a} := do
  if ok : ((keyRuntime u).support p).isSome = true ∧
      ((keyRuntime u).support q).isSome = true ∧ (p = q ∨ (keyRuntime u).apartKeys p q = true) then
    return ⟨decide (p = q),by
      intro c M ρ f
      obtain ⟨b⟩ := rangeBasis f
      obtain ⟨x,l⟩ := RangeMap.Runtime.support_value b ok.1
      obtain ⟨y,r⟩ := RangeMap.Runtime.support_value b ok.2.1
      refine ⟨x,y,l,r,?_⟩
      rw [decide_eq_true_eq]
      constructor
      · rintro rfl
        exact (l y).mp ((r y).mpr rfl)
      · rintro rfl
        exact ok.2.2.resolve_right fun apart =>
          RangeMap.Runtime.apartKeys_sound b apart ((l x).mpr rfl) ((r x).mpr rfl)⟩
  else none

mutual
  def pair (u : Runtime) (p q : Pat) : Option {a // Pair u p q a} := do
    if ok : p = q ∧ p.every (P1.nodeOK u.sig []) = true ∧ u.single p = true then
      return ⟨true,by
        intro c M ρ f
        obtain ⟨x,v⟩ := f.basis.value ok.2.1 ok.2.2
        exact ⟨x,x,v,ok.1 ▸ v,iff_of_true rfl rfl⟩⟩
    match hp : p, hq : q with
    | .dv s t,.dv d v =>
      if eq : s = d then by rw [hp,hq,← eq]; exact tokens u s t v else none
    | .app h ps,.dv s t => by rw [hp,hq]; exact nanApart u (.app h ps) s t
    | .dv s t,.app h ps =>
      let test ← nanApart u (.app h ps) s t
      return ⟨test.val,by rw [hp,hq]; exact swap test.property⟩
    | .app h ps,.app k qs =>
      if eq : h = k then
        if active : u.cache.one h = true ∧ (Pat.app h ps).every (P1.nodeOK u.sig []) = true ∧
            (Pat.app h qs).every (P1.nodeOK u.sig []) = true then
          let sub ← tuple u ps qs
          if lift : sub.val = true ∨ u.cache.injectiveOn h ps qs = true ∧ u.scalar.unrestricted h = true then
            return ⟨sub.val,by rw [hp,hq,← eq]; exact wrap sub.property active.1 lift active.2.1 active.2.2⟩
          else none
        else if same : ps = qs then (by
          rw [hp,hq,← eq,← same]
          exact listValue u h ps <|> keyPair u (.app h ps) (.app h ps))
        else keyPair u p q
      else keyPair u p q
    | _,_ => none

  def tuple (u : Runtime) (ps qs : List Pat) : Option {a // Tuple u ps qs a} := do
    match hp : ps, hq : qs with
    | [],[] => return ⟨true,by rw [hp,hq]; exact fun _ => ⟨[],[],fun _ => Iff.rfl,fun _ => Iff.rfl,iff_of_true rfl rfl⟩⟩
    | p :: tail,q :: rest =>
      let first ← pair u p q
      let more ← tuple u tail rest
      return ⟨first.val && more.val,by rw [hp,hq]; exact combine first.property more.property⟩
    | _,_ => none
end

def live (u : Runtime) (p : Pat) := (pair u p p).isSome

theorem hasValue {c M} {ρ : Valuation M} (f : Facts u c M ρ) (ok : live u p = true) :
    ∃ x, Value M ρ p x := by
  obtain ⟨a,_⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨x,_,v,_⟩ := a.property f
  exact ⟨x,v⟩

def reader (cache : Cache) : Collections.Reader where
  accept := fun sig rs p => sig.result? p == some item && p.every (P1.nodeOK sig []) &&
    live ⟨sig,rs,cache⟩ p
  compare := fun sig rs p q => (pair ⟨sig,rs,cache⟩ p q).map Subtype.val
  spec := Laws cache

theorem reader_sound (cache : Cache) : (reader cache).Sound := by
  intro sig rs c ext M sorted laws ρ typed
  change Laws cache sig c M at laws
  have f : Facts ⟨sig,rs,cache⟩ c M ρ := ⟨⟨ext,laws.basic,sorted,typed⟩,laws⟩
  apply Collections.evidence
  · intro p hp
    simp only [reader,Bool.and_eq_true,beq_iff_eq] at hp
    obtain ⟨x,v⟩ := hasValue f hp.2
    exact ⟨x,sorted.of_every _ _ hp.1.2 hp.1.1 ρ typed x ((v _).mpr rfl),v⟩
  · intro p q b test x y hx hy
    simp only [reader] at test
    obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp test
    obtain ⟨i,j,vi,vj,eq⟩ := a.property f
    rw [(hx.2 i).mp ((vi _).mpr rfl),(hy.2 j).mp ((vj _).mpr rfl)]
    exact eq

def equal (u : Runtime) (neg : Bool) (c : Call) : Result :=
  match c.args with
  | [p,q] =>
    if c.op.args = [kSort,kSort] ∧ domainName? u.sig c.op.result = some booleans.hook ∧
        p.every (P1.nodeOK u.sig []) = true ∧ q.every (P1.nodeOK u.sig []) = true then
      match pair u p q with
      | some same => .value (.dv c.op.result (toString (answer neg same.val)))
      | none => .unknown
    else .unknown
  | _ => .unknown

theorem equal_sound {choice M} {ρ : Valuation M} {c : Call} {neg : Bool} (f : Facts u choice M ρ)
    (ops : Operations u.sig M) (checked : CheckedCall u.sig c) (key : c.key = name neg) :
    CorrectResult M ρ c (equal u neg c) := by
  unfold equal
  split
  next p q args =>
    split
    next ok =>
      obtain ⟨types,dom,hp,hq⟩ := ok
      split
      next same _ =>
        have prof := checked.profile
        rw [args,types] at prof
        simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at prof
        obtain ⟨x,y,vp,vq,eq⟩ := same.property f
        have tx := f.basis.sorted.of_every _ _ hp prof.1 ρ f.basis.typed x ((vp _).mpr rfl)
        have ty := f.basis.sorted.of_every _ _ hq prof.2 ρ f.basis.typed y ((vq _).mpr rfl)
        obtain ⟨r⟩ := f.laws.basic.scalar.bools _ checked.output dom
        have law := ops.equality neg _ _ (named_for checked types rfl key) dom r x y tx ty same.val eq
        intro z
        rw [args]
        exact (vp.binary vq _ z).trans ((law z).trans
          ((Scalar.Spells.printBool (answer neg same.val)).denotes r ρ z).symm)
      next => exact True.intro
    next => exact True.intro
  next => exact True.intro

def operations (cache : Cache) : Plugin where
  spec := fun sig choice M => Laws cache sig choice M ∧ Operations sig M
  host := fun sig rs c =>
    let u := Runtime.mk sig rs cache
    if c.key = name false then equal u false c
    else if c.key = name true then equal u true c
    else if c.key = "KEQUAL.ite" then Runtime.branchWith (live u) u c
    else .unknown

theorem operations_sound (cache : Cache) : (operations cache).Sound := by
  intro sig rs choice ext M sorted spec h ps c ok ρ typed
  change Laws cache sig choice M ∧ Operations sig M at spec
  have f : Facts ⟨sig,rs,cache⟩ choice M ρ := ⟨⟨ext,spec.1.basic,sorted,typed⟩,spec.1⟩
  have checked := CheckedCall.of_call spec.1.basic.scalar.index ok
  simp only [operations]
  split
  · exact equal_sound f spec.2 checked (by assumption)
  · split
    · exact equal_sound f spec.2 checked (by assumption)
    · split
      next key =>
        refine Runtime.branchWith_correct ?_ f.basis spec.2 checked key
        intro p _ yes
        obtain ⟨x,v⟩ := hasValue f yes
        exact ⟨x,(v _).mpr rfl⟩
      next => exact True.intro

end KoreLean.Builtin.Equality.Observed
