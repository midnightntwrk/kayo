import KoreLean.Builtins.Collections.Sequence.Window
import KoreLean.Proofs.Sorting

/-! A list has a value even in a signature that cannot write every list.
    State each graph at its own declared profile. No placeholder heads are
    needed for absent constructors. -/
namespace KoreLean.Builtin.Collections.Sequence.Observers

structure Graph (sig : Signature) (M : Model) (s : KSort) where
  pack : List M.Val → M.Val
  unit : ∀ h, Named sig h [] s "LIST.unit" → ∀ z, M.rel h [] z ↔ pack [] = z
  elem : ∀ h, Named sig h [item] s "LIST.element" → ∀ x, M.carrier item x →
    ∀ z, M.rel h [x] z ↔ pack [x] = z
  join : ∀ h, Named sig h [s,s] s "LIST.concat" →
    ∀ xs ys, (∀ x ∈ xs ++ ys, M.carrier item x) →
    ∀ z, M.rel h [pack xs,pack ys] z ↔ pack (xs ++ ys) = z
  push : ∀ h, Named sig h [item,s] s "LIST.push" →
    ∀ x xs, M.carrier item x → (∀ y ∈ xs, M.carrier item y) →
    ∀ z, M.rel h [x,pack xs] z ↔ pack (x::xs) = z
  make : ∀ h t, Named sig h [t,item] s "LIST.make" → domainName? sig t = some integers.hook →
    ∀ (ri : Representation integers M t) (n : Int) x, 0 ≤ n → M.carrier item x →
    ∀ z, M.rel h [ri.encode n,x] z ↔ pack (List.replicate n.toNat x) = z
  size : ∀ h t, Named sig h [s] t "LIST.size" → domainName? sig t = some integers.hook →
    ∀ (ri : Representation integers M t) xs, (∀ x ∈ xs, M.carrier item x) →
    ∀ z, M.rel h [pack xs] z ↔ ri.encode (Int.ofNat xs.length) = z
  range : ∀ h t v, Named sig h [s,t,v] s "LIST.range" →
    domainName? sig t = some integers.hook → domainName? sig v = some integers.hook →
    ∀ (ri : Representation integers M t) (rj : Representation integers M v) xs (i j : Int),
    (∀ x ∈ xs, M.carrier item x) → 0 ≤ i → 0 ≤ j → i + j ≤ Int.ofNat xs.length →
    ∀ z, M.rel h [pack xs,ri.encode i,rj.encode j] z ↔
      pack ((xs.take (xs.length - j.toNat)).drop i.toNat) = z
  get : ∀ h t, Named sig h [s,t] item "LIST.get" → domainName? sig t = some integers.hook →
    ∀ (ri : Representation integers M t) xs, (∀ x ∈ xs, M.carrier item x) →
    ∀ (i : Nat) x, xs[i]? = some x →
    ∀ z, M.rel h [pack xs,ri.encode (Int.ofNat i)] z ↔ x = z

def Laws (sig : Signature) (M : Model) : Prop :=
  ∀ s, domainName? sig s = some "LIST.List" →
    ∀ h, element? sig s = some h → Named sig h [item] s "LIST.element" → Nonempty (Graph sig M s)

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M} {c : Call}
  {s : KSort} {p : Pat}

def withElement (u : Runtime) (s : KSort) (use : Head → Result) : Result :=
  match element? u.sig s with
  | some e =>
    if domainName? u.sig s = some "LIST.List" ∧ named u.sig e [item] s "LIST.element" = true
    then use e else .unknown
  | none => .unknown

theorem withElement_correct (laws : Laws u.sig M) {use : Head → Result}
    (step : ∀ e, Named u.sig e [item] s "LIST.element" → ∀ _ : Graph u.sig M s,
      CorrectResult M ρ c (use e)) : CorrectResult M ρ c (withElement u s use) := by
  unfold withElement
  split
  next e mark =>
    split
    next ok =>
      have ne := named_sound ok.2
      obtain ⟨g⟩ := laws s ok.1 e mark ne
      exact step e ne g
    next => exact True.intro
  next => exact True.intro

/-- Only use a different integer sort if the normal KItem writer is
    absent and all eligible productions agree on the argument sort. -/
def integerWriter (sig : Signature) (t : KSort) : Option (KSort × Head) := do
  guard ((writer? sig .set t "element" [item]).isNone)
  let sorts : List KSort := sig.declarations.filterMap fun d => do
    let [s] := d.args | none
    guard (d.params.isEmpty && d.result == t && hookName? d.attrs == some "SET.element" &&
      domainName? sig s == some integers.hook)
    return s
  let [s] := sorts.eraseDups | none
  return (s, ← writer? sig .set t "element" [s])

def singletonSet (u : Runtime) (c : Call) : Result :=
  match c.op.args,c.args with
  | [l],[.app e [.dv a text]] =>
    match integerWriter u.sig c.op.result, Bytes.intCodec.read text with
    | some (s,g), some _ =>
      if a = item ∧ (declaredSort.key,"hook-carries") ∈ u.rs ∧
          domainName? u.sig l = some "LIST.List" ∧ domainName? u.sig c.op.result = some "SET.Set" ∧
          domainName? u.sig item = some integers.hook ∧ domainName? u.sig s = some integers.hook ∧
          u.sig.sortOK [] item = true ∧ u.sig.sortOK [] s = true ∧
          named u.sig e [item] l "LIST.element" = true ∧
          named u.sig g [s] c.op.result "SET.element" = true then .value (.app g [.dv s text])
      else .unknown
    | _,_ => .unknown
  | _,_ => .unknown

theorem singletonSet_correct (b : Basis u choice M ρ c) (key : c.key = "SET.list2set") :
    CorrectResult M ρ c (singletonSet u c) := by
  unfold singletonSet
  split
  next l e a text ts args =>
    split
    next s g i _ read =>
      split
      next ok =>
        obtain ⟨rfl,sel,dl,dt,di,ds,ti,ts',el,put⟩ := ok
        obtain ⟨ri⟩ := b.laws.ints _ ti di
        obtain ⟨rs⟩ := b.laws.ints _ ts' ds
        obtain ⟨x,y,list,conv,image⟩ := b.laws.singletonImage _ dt _ dl _ ds di (b.selected _ _ sel)
          _ _ _ (named_sound el) (named_for b.checked ts rfl key) (named_sound put) ri rs i
        have spell := Bytes.intCodec.parsed _ _ read
        have v : Value M ρ (.app e [.dv item text]) x :=
          fun z => (Value.unary (spell.denotes ri ρ) _ z).trans (list z)
        intro z
        rw [args]
        exact (v.unary _ z).trans ((conv z).trans
          ((Value.unary (spell.denotes rs ρ) _ z).trans (image z)).symm)
      next => trivial
    next => trivial
  next => trivial

def push (u : Runtime) (c : Call) : Result :=
  match c.args with
  | [p,.app h []] =>
    withElement u c.op.result fun e =>
      if c.op.args = [item,c.op.result] ∧ u.accept p = true ∧
          named u.sig h [] c.op.result "LIST.unit" = true then .value (.app e [p])
      else .unknown
  | _ => .unknown

theorem push_correct (b : Basis u choice M ρ c) (laws : Laws u.sig M)
    (key : c.key = "LIST.push") : CorrectResult M ρ c (push u c) := by
  unfold push
  split
  next p h args =>
    apply withElement_correct laws
    intro e ne g
    split
    next good =>
      obtain ⟨types,hp,unit⟩ := good
      have vp : Value M ρ p (b.atoms.value p) := b.atoms.exactValue _ hp
      have vu : Value M ρ (.app h []) (g.pack []) := by
        intro z
        rw [Model.denotes,Model.app_nullary,Head.subst_id]
        exact g.unit _ (named_sound unit) z
      have ty := b.atoms.typed _ hp
      intro z
      rw [args]
      exact (vp.binary vu _ z).trans ((g.push _ (named_for b.checked types rfl key)
        _ [] ty (by simp) z).trans ((vp.unary _ z).trans (g.elem _ ne _ ty z)).symm)
    next => exact True.intro
  next => exact True.intro

def make (u : Runtime) (c : Call) : Result :=
  match c.args with
  | [.dv t text,p] =>
    withElement u c.op.result fun e =>
    number u t text fun n =>
      if c.op.args = [t,item] ∧ u.accept p = true ∧ 0 ≤ n then
        if n = 0 then
          match writer? u.sig .list c.op.result "unit" [] with
          | some h => if named u.sig h [] c.op.result "LIST.unit" then .singleton (.app h []) else .unknown
          | none => .unknown
        else .singleton (if n = 1 then .app e [p] else .app c.op.head c.args)
      else .unknown
  | _ => .unknown

theorem make_correct (b : Basis u choice M ρ c) (laws : Laws u.sig M)
    (key : c.key = "LIST.make") : CorrectResult M ρ c (make u c) := by
  unfold make
  split
  next t text p args =>
    apply withElement_correct laws
    intro e ne g
    apply number_correct b
    intro dom ri n vi
    split
    next good =>
      obtain ⟨types,hp,pos⟩ := good
      have vp : Value M ρ p (b.atoms.value p) := b.atoms.exactValue _ hp
      have ty := b.atoms.typed _ hp
      have full : Value M ρ (.app c.op.head c.args)
          (g.pack (List.replicate n.toNat (b.atoms.value p))) := by
        rw [args]
        exact fun z => (vi.binary vp _ z).trans
          (g.make _ _ (named_for b.checked types rfl key) dom ri n _ pos ty z)
      split
      next zero =>
        subst n
        split
        next h _ =>
          split
          next unit =>
            refine ⟨?_,_,fun z => (full z).trans eq_comm⟩
            intro z
            refine (full z).trans ?_
            rw [Model.denotes,Model.app_nullary,Head.subst_id]
            exact (g.unit _ (named_sound unit) z).symm
          next => exact True.intro
        next => exact True.intro
      next =>
        refine ⟨?_,_,fun z => (full z).trans eq_comm⟩
        split
        next one =>
          subst n
          exact fun z => (full z).trans ((vp.unary _ z).trans (g.elem _ ne _ ty z)).symm
        next => exact fun _ => Iff.rfl
    next => exact True.intro
  next => exact True.intro

/-- An observer needs the length, not a writer for the intermediate list. -/
def lengthOf (u : Runtime) (s : KSort) (e : Head) (use : Nat → Result) : Pat → Result
  | .app h [.dv t text,p] =>
    number u t text fun n =>
      if named u.sig h [t,item] s "LIST.make" = true ∧ u.accept p = true ∧ 0 ≤ n
      then use n.toNat else .unknown
  | .app h [.app a [p],.dv t first,.dv v last] =>
    number u t first fun i =>
    number u v last fun j =>
      if a = e ∧ named u.sig h [s,t,v] s "LIST.range" = true ∧ u.accept p = true ∧
          0 ≤ i ∧ 0 ≤ j ∧ i + j ≤ 1 then use (1 - j.toNat - i.toNat) else .unknown
  | .app a [p] => if a = e ∧ u.accept p = true then use 1 else .unknown
  | _ => .unknown

theorem lengthOf_correct (b : Basis u choice M ρ c) {e : Head} (g : Graph u.sig M s)
    (ne : Named u.sig e [item] s "LIST.element") {use : Nat → Result}
    (step : ∀ xs, (∀ x ∈ xs, M.carrier item x) → Value M ρ p (g.pack xs) →
      CorrectResult M ρ c (use xs.length)) :
    CorrectResult M ρ c (lengthOf u s e use p) := by
  unfold lengthOf
  split
  next h t text a =>
    apply number_correct b
    intro dom ri n vi
    split
    next ok =>
      obtain ⟨mk,ha,pos⟩ := ok
      have va : Value M ρ a (b.atoms.value a) := b.atoms.exactValue _ ha
      have ty := b.atoms.typed _ ha
      have out := step (List.replicate n.toNat (b.atoms.value a))
        (fun x hx => (List.eq_of_mem_replicate hx).symm ▸ ty)
        (fun z => (vi.binary va _ z).trans (g.make _ _ (named_sound mk) dom ri n _ pos ty z))
      rwa [List.length_replicate] at out
    next => exact True.intro
  next h a q t first v last =>
    apply number_correct b
    intro dt ri i vi
    apply number_correct b
    intro dv rj j vj
    split
    next ok =>
      obtain ⟨rfl,rg,hq,fi,lj,len⟩ := ok
      have vq : Value M ρ q (b.atoms.value q) := b.atoms.exactValue _ hq
      have ty := b.atoms.typed _ hq
      have elem : Value M ρ (.app a [q]) (g.pack [b.atoms.value q]) :=
        fun z => (vq.unary _ z).trans (g.elem _ ne _ ty z)
      have ready : ∀ x ∈ [b.atoms.value q], M.carrier item x := by simpa using ty
      have out := step (([b.atoms.value q].take (1 - j.toNat)).drop i.toNat)
        (fun x hx => ready x (List.mem_of_mem_take (List.mem_of_mem_drop hx)))
        (fun z => (RangeMap.Runtime.ternary elem vi vj _ z).trans
          (g.range _ _ _ (named_sound rg) dt dv ri rj _ i j ready fi lj len z))
      simpa [List.length_take] using out
    next => exact True.intro
  next a q =>
    split
    next ok =>
      obtain ⟨rfl,hq⟩ := ok
      have vq : Value M ρ q (b.atoms.value q) := b.atoms.exactValue _ hq
      have ty := b.atoms.typed _ hq
      exact step [b.atoms.value q] (by simpa using ty)
        (fun z => (vq.unary _ z).trans (g.elem _ ne _ ty z))
    next => exact True.intro
  next => exact True.intro

def size (u : Runtime) (c : Call) : Result :=
  match c.op.args,c.args with
  | [s],[p] =>
    if domainName? u.sig c.op.result = some integers.hook then
      withElement u s fun e =>
        lengthOf u s e (fun n => .value (.dv c.op.result (toString (Int.ofNat n)))) p
    else .unknown
  | _,_ => .unknown

theorem size_correct (b : Basis u choice M ρ c) (laws : Laws u.sig M)
    (key : c.key = "LIST.size") : CorrectResult M ρ c (size u c) := by
  unfold size
  split
  next s p types args =>
    split
    next dom =>
      obtain ⟨ri⟩ := b.laws.ints _ b.checked.output dom
      apply withElement_correct laws
      intro e ne g
      apply lengthOf_correct b g ne
      intro xs ready val
      intro z
      rw [args]
      exact (val.unary _ z).trans ((g.size _ _ (named_for b.checked types rfl key) dom ri xs ready z).trans
        ((Scalar.Spells.printInt (Int.ofNat xs.length)).denotes ri ρ z).symm)
    next => exact True.intro
  next => exact True.intro

/-- A projection can preserve an arbitrary region in the selected position.
    A discarded argument still needs a witness. -/
def project (u : Runtime) (c : Call) : Result :=
  match c.op.args,c.args with
  | [s,t],[l,.dv v text] =>
    if c.key = "LIST.get" ∧ c.op.result = item ∧ t = v then
      withElement u s fun e =>
      number u t text fun i =>
        if i = 0 then
          match l with
          | .app a [p] =>
            if a = e ∧ u.sig.result? p = some item ∧ p.every (P1.nodeOK u.sig []) = true
            then .value p else .unknown
          | .app h [.app a [p],.app d [q]] =>
            if a = e ∧ d = e ∧ named u.sig h [s,s] s "LIST.concat" = true ∧
                u.sig.result? p = some item ∧ p.every (P1.nodeOK u.sig []) = true ∧ u.accept q = true
            then .value p else .unknown
          | _ => .unknown
        else .unknown
    else .unknown
  | _,_ => .unknown

theorem project_correct (b : Basis u choice M ρ c) (laws : Laws u.sig M)
    (sorted : M.Sorted u.sig) (typed : ρ.Sorted u.sig KSort.var) :
    CorrectResult M ρ c (project u c) := by
  unfold project
  split
  next s t l v text types args =>
    split
    next ok =>
      obtain ⟨key,out,rfl⟩ := ok
      apply withElement_correct laws
      intro e ne g
      apply number_correct b
      intro dom ri i vi
      split
      next zero =>
        subst i
        have get := g.get _ _ (named_for b.checked types out key) dom ri
        split
        next a p =>
          split
          next good =>
            obtain ⟨rfl,sp,hp⟩ := good
            have tp := sorted.of_every _ _ hp sp ρ typed
            have law := fun x (hx : M.denotes ρ p x) =>
              get [x] (by simpa using tp x hx) 0 x rfl
            intro z
            simp only [args,Model.denotes,Model.app_binary,Head.subst_id,Model.app_unary]
            constructor
            · rintro ⟨l,k,⟨x,hx,el⟩,hk,rel⟩
              rw [← (g.elem _ ne _ (tp x hx) _).mp el, ← (vi k).mp hk] at rel
              rwa [← (law x hx z).mp rel]
            · intro hz
              exact ⟨g.pack [z],_,⟨z,hz,(g.elem _ ne _ (tp z hz) _).mpr rfl⟩,
                (vi _).mpr rfl,(law z hz z).mpr rfl⟩
          next => exact True.intro
        next h a p d q =>
          split
          next good =>
            obtain ⟨rfl,rfl,cat,sp,hp,hq⟩ := good
            have tp := sorted.of_every _ _ hp sp ρ typed
            let y := b.atoms.value q
            have ty : M.carrier item y := b.atoms.typed _ hq
            have vq : Value M ρ q y := b.atoms.exactValue _ hq
            have tail : Value M ρ (.app d [q]) (g.pack [y]) :=
              fun z => (vq.unary _ z).trans (g.elem _ ne _ ty z)
            have ready (x) (hx : M.denotes ρ p x) : ∀ w ∈ [x,y], M.carrier item w := by
              simp [tp x hx,ty]
            have join := fun x hx => g.join _ (named_sound cat) [x] [y] (ready x hx)
            have law := fun x hx => get [x,y] (ready x hx) 0 x rfl
            intro z
            simp only [args,Model.denotes,Model.app_binary,Head.subst_id,Model.app_unary (p := p)]
            constructor
            · rintro ⟨l,k,⟨m,n,⟨x,hx,el⟩,hn,catRel⟩,hk,rel⟩
              rw [← (g.elem _ ne _ (tp x hx) _).mp el, ← (tail n).mp hn] at catRel
              rw [← (join x hx l).mp catRel, ← (vi k).mp hk] at rel
              rwa [← (law x hx z).mp rel]
            · intro hz
              exact ⟨g.pack [z,y],_,⟨g.pack [z],g.pack [y],⟨z,hz,(g.elem _ ne _ (tp z hz) _).mpr rfl⟩,
                (tail _).mpr rfl,(join z hz _).mpr rfl⟩,(vi _).mpr rfl,(law z hz z).mpr rfl⟩
          next => exact True.intro
        next => exact True.intro
      next => exact True.intro
    next => exact True.intro
  next => exact True.intro

end KoreLean.Builtin.Collections.Sequence.Observers
