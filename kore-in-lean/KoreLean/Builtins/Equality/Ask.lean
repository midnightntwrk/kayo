import KoreLean.Builtins.Equality.Observed

/-! t423 (5), (6)(ii). Where the identity of two one-valued terms rests on
    a fact the text does not state, KEQUAL.eq has the value of that fact.
    The fact is written at the least pair of terms it rests on. -/

namespace KoreLean.Builtin.Equality.Ask

open Collections (Value item named_for)
open Observed
open BinaryFloat (app_value)

/-- A head no library hook interprets and no sort argument instantiates. -/
def plain (u : Runtime) (h : Head) : Bool :=
  h.sorts.isEmpty && (u.sig.symbols[h.name]?).any fun d =>
    (hookStrings d.attrs).all fun key => !libraryHook key

/-- The two terms are one element exactly where the pair is. -/
def Rests (u : Runtime) (p q a b : Pat) : Prop :=
  ∀ {choice M} {ρ : Valuation M}, Facts u choice M ρ →
    ∃ x y v w, Value M ρ p x ∧ Value M ρ q y ∧ Value M ρ a v ∧ Value M ρ b w ∧ (x = y ↔ v = w)

def RestsArgs (u : Runtime) (ps qs : List Pat) (a b : Pat) : Prop :=
  ∀ {choice M} {ρ : Valuation M}, Facts u choice M ρ →
    ∃ xs ys v w, (∀ vs, M.denoteArgs KSort.var ρ ps vs ↔ vs = xs) ∧
      (∀ vs, M.denoteArgs KSort.var ρ qs vs ↔ vs = ys) ∧
      Value M ρ a v ∧ Value M ρ b w ∧ (xs = ys ↔ v = w)

inductive Found (u : Runtime) (ps qs : List Pat) where
  | same (ok : Tuple u ps qs true)
  | one (a b : Pat) (ok : RestsArgs u ps qs a b)
  | many

variable {u : Runtime} {p q a b : Pat} {ps qs : List Pat} {h : Head}

theorem below (sub : RestsArgs u ps qs a b) (one : u.cache.one h = true)
    (inj : u.cache.injectiveOn h ps qs = true)
    (left : (Pat.app h ps).every (P1.nodeOK u.sig []) = true)
    (right : (Pat.app h qs).every (P1.nodeOK u.sig []) = true) :
    Rests u (.app h ps) (.app h qs) a b := by
  intro c M ρ f
  obtain ⟨xs,ys,v,w,vp,vq,va,vb,eq⟩ := sub f
  obtain ⟨ts,s,prof,args,kids⟩ := Exec.Context.app_profile left
  obtain ⟨us,t,other,more,rest⟩ := Exec.Context.app_profile right
  have e : (ts,s) = (us,t) := Option.some.inj (prof.1.symm.trans other.1)
  cases e
  have tx := f.basis.sorted.args_of_every _ _ kids args ρ f.basis.typed xs ((vp _).mpr rfl)
  have ty := f.basis.sorted.args_of_every _ _ rest more ρ f.basis.typed ys ((vq _).mpr rfl)
  have law := f.laws.basic.heads.1 _ prof one
  obtain ⟨x,hx,ox⟩ := M.functional_unique law tx
  obtain ⟨y,hy,oy⟩ := M.functional_unique law ty
  refine ⟨x,y,v,w,fun z => (app_value vp z).trans ⟨fun r => (ox z r).symm,fun e => e ▸ hx⟩,
    fun z => (app_value vq z).trans ⟨fun r => (oy z r).symm,fun e => e ▸ hy⟩,va,vb,?_⟩
  constructor
  · intro same
    exact eq.mp (f.laws.basic.heads.2.2.2.1 _ prof ps qs inj KSort.var ρ ρ xs ys ((vp _).mpr rfl) ((vq _).mpr rfl) tx ty x hx (same.symm ▸ hy))
  · intro same
    exact ox y ((eq.mpr same).symm ▸ hy) |>.symm

theorem keep (first : Pair u p q true) (rest : RestsArgs u ps qs a b) :
    RestsArgs u (p :: ps) (q :: qs) a b := by
  intro c M ρ f
  obtain ⟨x,y,vp,vq,same⟩ := first f
  obtain ⟨xs,ys,v,w,vs,ws,va,vb,eq⟩ := rest f
  refine ⟨_,_,v,w,cons vp vs,cons vq ws,va,vb,?_⟩
  rw [List.cons.injEq,← eq]
  exact ⟨And.right,fun e => ⟨same.mp rfl,e⟩⟩

theorem enter (first : Rests u p q a b) (rest : Tuple u ps qs true) :
    RestsArgs u (p :: ps) (q :: qs) a b := by
  intro c M ρ f
  obtain ⟨x,y,v,w,vp,vq,va,vb,eq⟩ := first f
  obtain ⟨xs,ys,vs,ws,same⟩ := rest f
  refine ⟨_,_,v,w,cons vp vs,cons vq ws,va,vb,?_⟩
  rw [List.cons.injEq,← eq]
  exact ⟨And.left,fun e => ⟨e,same.mp rfl⟩⟩

def whole (u : Runtime) (p q : Pat) : Option {r : Pat × Pat // Rests u p q r.1 r.2} :=
  if ok : live u p = true ∧ live u q = true then
    some ⟨(p,q),fun f =>
      have ⟨x,vx⟩ := hasValue f ok.1
      have ⟨y,vy⟩ := hasValue f ok.2
      ⟨x,y,x,y,vx,vy,vx,vy,Iff.rfl⟩⟩
  else none

mutual
  /-- t423-meet-pair-below, t423-meet-pair-heads, t423-meet-pair-whole. -/
  def meet? (u : Runtime) (p q : Pat) : Option {r : Pat × Pat // Rests u p q r.1 r.2} :=
    match hp : p, hq : q with
    | .app h ps,.app k qs =>
      if eq : h = k then
        if active : u.cache.one h = true ∧ u.cache.injectiveOn h ps qs = true ∧
            u.scalar.unrestricted h = true ∧ (Pat.app h ps).every (P1.nodeOK u.sig []) = true ∧
            (Pat.app h qs).every (P1.nodeOK u.sig []) = true then
          match meetArgs? u ps qs with
          | some (.one a b ok) =>
            some ⟨(a,b),by
              rw [← eq]; exact below ok active.1 active.2.1 active.2.2.2.1 active.2.2.2.2⟩
          | some .many => if plain u h then whole u (.app h ps) (.app k qs) else none
          | _ => none
        else none
      else if plain u h && plain u k then whole u (.app h ps) (.app k qs) else none
    | _,_ => none

  def meetArgs? (u : Runtime) (ps qs : List Pat) : Option (Found u ps qs) :=
    match ps, qs with
    | [],[] => some (.same fun _ => ⟨[],[],fun _ => Iff.rfl,fun _ => Iff.rfl,iff_of_true rfl rfl⟩)
    | p :: tail,q :: rest =>
      match meetArgs? u tail rest with
      | none => none
      | some found =>
        match pair u p q with
        | some ⟨true,ok⟩ =>
          match found with
          | .same more => some (.same (combine ok more))
          | .one a b more => some (.one a b (keep ok more))
          | .many => some .many
        | some ⟨false,_⟩ => none
        | none =>
          match meet? u p q with
          | none => none
          | some ⟨(a,b),ok⟩ =>
            match found with
            | .same more => some (.one a b (enter ok more))
            | _ => some .many
    | _,_ => none
end

def fact (k s : KSort) (a b : Pat) : Pat := .test .ceil k s (.bin .conj k a b)

def split (s : KSort) (fact : Pat) (neg : Bool) : Pat :=
  .bin .disj s (.bin .conj s (.dv s (toString (answer neg true))) fact)
    (.bin .conj s (.dv s (toString (answer neg false))) (.un .neg s fact))

def ask (u : Runtime) (neg : Bool) (c : Call) : Result :=
  match c.args with
  | [p,q] =>
    if c.op.args = [kSort,kSort] ∧ domainName? u.sig c.op.result = some booleans.hook ∧
        p.every (P1.nodeOK u.sig []) = true ∧ q.every (P1.nodeOK u.sig []) = true ∧
        (pair u p q).isNone = true then
      match meet? u p q with
      | some found =>
        match u.sig.result? found.val.1 with
        | some k =>
          if u.sig.result? found.val.2 = some k then
            .value (split c.op.result (fact k c.op.result found.val.1 found.val.2) neg)
          else .unknown
        | none => .unknown
      | none => .unknown
    else .unknown
  | _ => .unknown

theorem ask_sound {choice M} {ρ : Valuation M} {c : Call} {neg : Bool}
    (f : Facts u choice M ρ) (ops : Operations u.sig M) (checked : CheckedCall u.sig c)
    (key : c.key = name neg) : CorrectResult M ρ c (ask u neg c) := by
  unfold ask
  split
  next p q args =>
    split
    next ok =>
      obtain ⟨types,dom,hp,hq,_⟩ := ok
      split
      next found _ =>
        split
        next k _ =>
          split
          next =>
            have prof := checked.profile
            rw [args,types] at prof
            simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at prof
            obtain ⟨x,y,v,w,vp,vq,va,vb,eq⟩ := found.property f
            have tx := f.basis.sorted.of_every _ _ hp prof.1 ρ f.basis.typed x ((vp _).mpr rfl)
            have ty := f.basis.sorted.of_every _ _ hq prof.2 ρ f.basis.typed y ((vq _).mpr rfl)
            obtain ⟨r⟩ := f.laws.basic.scalar.bools _ checked.output dom
            have law := fun same test => ops.equality neg _ _ (named_for checked types rfl key)
              dom r x y tx ty same test
            have token := fun (value : Bool) z =>
              (Scalar.Spells.printBool value).denotes r ρ z
            have meets : Inhabits (M.denotes ρ (.bin .conj k found.val.1 found.val.2)) ↔ x = y := by
              rw [eq]
              exact ⟨fun ⟨z,hz⟩ => ((va z).mp hz.1).trans ((vb z).mp hz.2).symm,
                fun e => ⟨v,(va v).mpr rfl,(vb v).mpr e.symm⟩⟩
            intro z
            rw [args]
            refine (vp.binary vq _ z).trans ?_
            change _ ↔ (M.denotes ρ _ z ∧ M.carrier (c.op.result.subst KSort.var) z ∧
                Inhabits (M.denotes ρ (.bin .conj k found.val.1 found.val.2))) ∨
              (M.denotes ρ _ z ∧ M.carrier (c.op.result.subst KSort.var) z ∧
                ¬ (M.carrier (c.op.result.subst KSort.var) z ∧
                  Inhabits (M.denotes ρ (.bin .conj k found.val.1 found.val.2))))
            rw [meets,token,token,KSort.subst_id]
            by_cases same : x = y
            · refine (law true (iff_of_true rfl same) z).trans ⟨fun e => .inl ⟨e,?_,same⟩,
                fun e => e.elim And.left fun no => False.elim (no.2.2 ⟨no.2.1,same⟩)⟩
              exact (r.carrier z).mpr ⟨_,e⟩
            · refine (law false (iff_of_false Bool.false_ne_true same) z).trans
                ⟨fun e => .inr ⟨e,?_,fun yes => same yes.2⟩,
                fun e => e.elim (fun yes => False.elim (same yes.2.2)) And.left⟩
              exact (r.carrier z).mpr ⟨_,e⟩
          next => exact True.intro
        next => exact True.intro
      next => exact True.intro
    next => exact True.intro
  next => exact True.intro

def plugin (cache : Cache) : Plugin where
  spec := fun sig choice M => Observed.Laws cache sig choice M ∧ Operations sig M
  host := fun sig rs c =>
    let u := Runtime.mk sig rs cache
    if c.key = name false then ask u false c
    else if c.key = name true then ask u true c
    else .unknown

theorem plugin_sound (cache : Cache) : (plugin cache).Sound := by
  intro sig rs choice ext M sorted spec h ps c ok ρ typed
  change Observed.Laws cache sig choice M ∧ Operations sig M at spec
  have f : Facts ⟨sig,rs,cache⟩ choice M ρ := ⟨⟨ext,spec.1.basic,sorted,typed⟩,spec.1⟩
  have checked := CheckedCall.of_call spec.1.basic.scalar.index ok
  simp only [plugin]
  split
  · exact ask_sound f spec.2 checked (by assumption)
  · split
    · exact ask_sound f spec.2 checked (by assumption)
    · exact True.intro

end KoreLean.Builtin.Equality.Ask
