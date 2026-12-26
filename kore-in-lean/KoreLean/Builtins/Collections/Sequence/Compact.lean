import KoreLean.Builtins.Collections.Sequence.Range

namespace KoreLean.Builtin.Collections.Sequence.Compact

abbrev Runs := List (Nat × Pat)

/-- Expansion occurs only in the specification. -/
def expand {α : Type} (f : Pat → α) : Runs → Rows α
  | [] => []
  | (n,p)::xs => List.replicate n (f p,f p) ++ expand f xs

def count : Runs → Nat
  | [] => 0
  | (n,_)::xs => n + count xs

def atIndex : Runs → Nat → Option Pat
  | [], _ => none
  | (n,p)::xs, i => if i < n then some p else atIndex xs (i - n)

theorem expand_append {α : Type} (f : Pat → α) (xs ys : Runs) :
    expand f (xs ++ ys) = expand f xs ++ expand f ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [expand,ih]

theorem length {α : Type} (f : Pat → α) (xs : Runs) : (expand f xs).length = count xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [expand,count,ih]

theorem index {α : Type} (f : Pat → α) (xs : Runs) (i : Nat) :
    (expand f xs)[i]? = (atIndex xs i).map (fun p => (f p,f p)) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [expand,atIndex,List.getElem?_append,List.length_replicate,List.getElem?_replicate]
    split <;> simp_all

def parse (u : Runtime) (r : Roles) : Nat → Pat → Option Runs
  | 0, _ => none
  | fuel+1, p =>
    match p with
    | .app h [] => if h = r.unit then some [] else none
    | .app h [a] => if h = r.elem ∧ u.accept a = true then some [(1,a)] else none
    | .app h [a,b] =>
      if h = r.concat then do
        let l ← parse u r fuel a
        let t ← parse u r fuel b
        return l ++ t
      else match a with
        | .dv s t => do
          guard (named u.sig h [s,item] r.sort "LIST.make" = true ∧
            u.sig.sortOK [] s = true ∧ domainName? u.sig s = some integers.hook ∧ u.accept b = true)
          let n ← intToken? t
          guard (0 ≤ n)
          return [(n.toNat,b)]
        | _ => none
    | _ => none

private def parseLeaf (u : Runtime) (r : Roles) : Pat → Option Runs
  | .app h [] => if h = r.unit then some [] else none
  | .app h [a] => if h = r.elem ∧ u.accept a = true then some [(1,a)] else none
  | .app h [.dv s t,b] => do
    guard (named u.sig h [s,item] r.sort "LIST.make" = true ∧
      u.sig.sortOK [] s = true ∧ domainName? u.sig s = some integers.hook ∧ u.accept b = true)
    let n ← intToken? t
    guard (0 ≤ n)
    return [(n.toNat,b)]
  | _ => none

def parseFast (u : Runtime) (r : Roles) : Nat → Pat → Option Runs :=
  unpackSpine r.concat (parseLeaf u r)

@[csimp] theorem parse_eq_fast : parse = parseFast := by
  funext u r n p
  symm
  apply unpackSpine_eq _ _ _ (fun _ => rfl) _ n p
  intro fuel p
  cases p with
  | app h ps =>
    rcases ps with _ | ⟨a, _ | ⟨b, _ | ⟨c, ps⟩⟩⟩
    · rfl
    · rfl
    · by_cases eq : h = r.concat
      · simp [parse, spineChildren, eq]
      · cases a <;> simp [parse, spineChildren, parseLeaf, eq]
    · rfl
  | _ => rfl

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M} {c : Call}
  {r : Roles} {xs : Runs} {p : Pat}

def ReadyRuns (u : Runtime) (xs : Runs) := ∀ e ∈ xs, u.accept e.2 = true

theorem ready (b : Basis u choice M ρ c) (ok : ReadyRuns u xs) :
    Usable M .list (expand b.atoms.value xs) := by
  refine ⟨?_,.inl rfl⟩
  induction xs with
  | nil => simp [expand,Ready]
  | cons e xs ih =>
    intro x hx
    rw [expand] at hx
    rcases List.mem_append.mp hx with here | tail
    · rw [List.eq_of_mem_replicate here]
      have ty := b.atoms.typed _ (ok e (.head _))
      exact ⟨ty,ty,fun _ => rfl⟩
    · exact ih (fun y h => ok y (.tail _ h)) x tail

open CheckedCall

theorem parse_sound (b : Basis u choice M ρ c) (laws : RangeLaws u.sig choice M)
    (g : More.Library u.sig M .list r) {fuel : Nat} (ok : parse u r fuel p = some xs) :
    ReadyRuns u xs ∧ Value M ρ p (g.pack (expand b.atoms.value xs)) := by
  induction fuel generalizing p xs with
  | zero => contradiction
  | succ fuel ih =>
    unfold parse at ok
    split at ok
    next h =>
      split at ok
      next eq =>
        subst h
        cases ok
        refine ⟨by simp [ReadyRuns],fun z => ?_⟩
        rw [Model.denotes,Model.app_nullary,Head.subst_id]
        exact g.unit z
      next => contradiction
    next h a =>
      split at ok
      next yes =>
        obtain ⟨rfl,ha⟩ := yes
        cases ok
        refine ⟨by simpa [ReadyRuns] using ha,fun z => ?_⟩
        have va : Value M ρ a (b.atoms.value a) := b.atoms.exactValue a ha
        exact (va.unary _ z).trans (g.single (by decide) _ (b.atoms.typed a ha) z)
      next => contradiction
    next h a d =>
      split at ok
      next eq =>
        subst h
        obtain ⟨l,hl,rest⟩ := bind_some ok
        obtain ⟨t,ht,last⟩ := bind_some rest
        obtain rfl : l ++ t = xs := Option.some.inj last
        obtain ⟨al,vl⟩ := ih hl
        obtain ⟨at',vt⟩ := ih ht
        refine ⟨fun x hx => (List.mem_append.mp hx).elim (al x) (at' x),fun z => ?_⟩
        rw [expand_append]
        exact (vl.binary vt _ z).trans ((g.join _ _ (ready b al).1 (ready b at').1
          (.inl rfl) (.inl rfl) z).trans (and_iff_right (.inl rfl)))
      next =>
        split at ok
        next s t =>
          obtain ⟨⟨mark,well,dom,hd⟩,rest⟩ := guard_some ok
          obtain ⟨n,num,rest⟩ := bind_some rest
          obtain ⟨pos,last⟩ := guard_some rest
          obtain rfl : [(n.toNat,d)] = xs := Option.some.inj last
          obtain ⟨ri⟩ := b.laws.ints s well dom
          have vi : Value M ρ (.dv s t) (ri.encode n) := (Scalar.Spells.int num).denotes ri ρ
          have vd : Value M ρ d (b.atoms.value d) := b.atoms.exactValue d hd
          have law := laws.make _ g _ _ (named_sound mark) dom ri n _ (b.atoms.typed d hd)
            (some n.toNat) (.inl (by simp [makeWindow,pos]))
          refine ⟨by simpa [ReadyRuns] using hd,fun z => (vi.binary vd _ z).trans ?_⟩
          simpa only [expand,List.append_nil,Seen] using law z
        next => contradiction
    next => contradiction

def observe (u : Runtime) (s : KSort) (p : Pat) (use : Roles → Runs → Result) : Result :=
  match roles? u.sig .list s with
  | some r =>
    match parse u r (p.fold (fun _ ns => ns.foldl max 0 + 1)) p with
    | some xs => use r xs
    | none => .unknown
  | none => .unknown

theorem observe_correct (b : Basis u choice M ρ c) (laws : RangeLaws u.sig choice M)
    {s : KSort} {use : Roles → Runs → Result}
    (step : ∀ r, r.sort = s → ∀ g : Operations u.sig choice M .list r,
      ∀ xs, ReadyRuns u xs → Usable M .list (expand b.atoms.value xs) →
      Value M ρ p (g.pack (expand b.atoms.value xs)) → CorrectResult M ρ c (use r xs)) :
    CorrectResult M ρ c (observe u s p use) := by
  unfold observe
  split
  next r role =>
    split
    next xs found =>
      obtain ⟨known,sort⟩ := roles_sound role
      obtain ⟨g⟩ := b.laws.ops role
      obtain ⟨good,val⟩ := parse_sound b laws ⟨g.toAlgebra,known⟩ found
      exact step r sort g xs good (ready b good) val
    next => exact True.intro
  next => exact True.intro

def size (u : Runtime) (c : Call) : Result :=
  match c.op.args,c.args with
  | [s],[p] =>
    if domainName? u.sig c.op.result = some integers.hook then
      observe u s p fun _ xs => .value (.dv c.op.result (toString (Int.ofNat (count xs))))
    else .unknown
  | _,_ => .unknown

theorem size_correct (b : Basis u choice M ρ c) (laws : RangeLaws u.sig choice M)
    (key : c.key = "LIST.size") : CorrectResult M ρ c (size u c) := by
  unfold size
  split
  next s p types args =>
    split
    next out =>
      obtain ⟨ri⟩ := b.laws.ints _ b.checked.output out
      apply observe_correct b laws
      intro r sort g xs _ good val
      subst s
      have law := g.size _ _ (named_for b.checked types rfl key) out ri _ good
      rw [length] at law
      intro z
      rw [args]
      exact (val.unary _ z).trans ((law z).trans
        ((Scalar.Spells.printInt (Int.ofNat (count xs))).denotes ri ρ z).symm)
    next => exact True.intro
  next => exact True.intro

def sizeWord (u : Runtime) (c : Call) : Result :=
  match c.op.args,c.args,MInt.semanticWidth? u.sig u.rs c.op.result with
  | [s],[p],some w =>
    observe u s p fun _ xs =>
      if MInt.smallUnsignedFits (count xs) w then MInt.emitSmallUnsigned c.op.result w (count xs)
      else if absentWord u.rs then .undefined else .unknown
  | _,_,_ => .unknown

theorem sizeWord_correct (b : Basis u choice M ρ c) (laws : RangeLaws u.sig choice M)
    (key : c.key = "LIST.sizeMInt") : CorrectResult M ρ c (sizeWord u c) := by
  unfold sizeWord
  split
  next s p w types args width =>
    apply observe_correct b laws
    intro r sort g xs _ good val
    subst s
    have named := named_for b.checked types rfl key
    have resolved := MInt.semanticWidth_sound b.selected width
    split
    next =>
      obtain ⟨rep,law⟩ := g.sizeWord rfl _ _ named w resolved
      apply MInt.emitSmallUnsigned_sound b.selected rep
      intro x fits z
      rw [args]
      exact (val.unary _ z).trans (law _ good _ (by rw [length]; exact fits) z)
    next large =>
      have overflow := Nat.not_lt.mp (mt (MInt.smallUnsignedFits_iff resolved.1).mpr large)
      split
      next off =>
        have empty := g.sizeOverflow rfl _ _ named w resolved (absentWord_sound b.selected off)
          _ good (by rw [length]; exact overflow)
        rintro ⟨z,hz⟩
        rw [args] at hz
        exact empty z ((val.unary _ z).mp hz)
      next => exact True.intro
  next => exact True.intro

def get (u : Runtime) (c : Call) : Result :=
  match c.op.args,c.args with
  | [s,t],[p,.dv v text] =>
    if t = v ∧ c.op.result = item then
      number u v text fun i =>
      observe u s p fun _ xs =>
        let j := if i < 0 then Int.ofNat (count xs) + i else i
        match (if j < 0 then none else atIndex xs j.toNat) with
        | some a => .value a
        | none => if (offRange.key,"no-value") ∈ u.rs then .undefined else .unknown
    else .unknown
  | _,_ => .unknown

theorem accepted (ok : ReadyRuns u xs) {i : Nat} (hit : atIndex xs i = some p) :
    u.accept p = true := by
  induction xs generalizing i with
  | nil => contradiction
  | cons e xs ih =>
    rw [atIndex] at hit
    split at hit
    · cases hit; exact ok e (.head _)
    · exact ih (fun x h => ok x (.tail _ h)) hit

theorem get_correct (b : Basis u choice M ρ c) (laws : RangeLaws u.sig choice M)
    (key : c.key = "LIST.get") : CorrectResult M ρ c (get u c) := by
  unfold get
  split
  next s t p v text types args =>
    split
    next ok =>
      obtain ⟨rfl,out⟩ := ok
      apply number_correct b
      intro dom ri i vi
      apply observe_correct b laws
      intro r sort g xs yes good val
      subst s
      have named := named_for b.checked types out key
      let j := if i < 0 then Int.ofNat (count xs) + i else i
      have pos : position (expand b.atoms.value xs) i =
          (if j < 0 then none else atIndex xs j.toNat).map
            (fun p => (b.atoms.value p,b.atoms.value p)) := by
        simp only [position,length,index]
        unfold j; split <;> first | rfl | split <;> rfl
      dsimp only
      split
      next a hit =>
        rw [hit] at pos
        have ha : u.accept a = true := by
          change (if j < 0 then none else atIndex xs j.toNat) = some a at hit
          split at hit
          · contradiction
          · exact accepted yes hit
        have law := g.get rfl _ _ named dom ri _ good i (b.atoms.value a,b.atoms.value a) pos
        intro z
        rw [args]
        exact (val.binary vi _ z).trans ((law z).trans (b.atoms.exactValue a ha z).symm)
      next miss =>
        split
        next active =>
          rw [miss] at pos
          have empty := g.outOfBounds rfl (b.selected _ _ active) _ _ named dom ri _ good i pos
          rintro ⟨z,hz⟩
          rw [args] at hz
          exact empty z ((val.binary vi _ z).mp hz)
        next => exact True.intro
    next => exact True.intro
  next => exact True.intro

def members (xs : Runs) : Rows Pat :=
  (xs.filter fun e => e.1 != 0).map fun e => (e.2,e.2)

theorem membership {α : Type} (f : Pat → α) (x : α) (xs : Runs) :
    x ∈ (liftRows f (members xs)).map Prod.fst ↔ x ∈ (expand f xs).map Prod.fst := by
  induction xs with
  | nil => simp [members,expand,liftRows]
  | cons e xs ih =>
    obtain ⟨n,p⟩ := e
    cases n <;> simp [members,expand,liftRows] at ih ⊢ <;> simp only [ih]

def member (u : Runtime) (c : Call) : Result :=
  match c.op.args,c.args with
  | [t,s],[q,p] =>
    if t = item ∧ domainName? u.sig c.op.result = some booleans.hook ∧ u.accept q = true then
      observe u s p fun _ xs =>
        match find u.cmp q (members xs) with
        | some hit => .value (.dv c.op.result (toString hit.isSome))
        | none => .unknown
    else .unknown
  | _,_ => .unknown

theorem member_correct (b : Basis u choice M ρ c) (laws : RangeLaws u.sig choice M)
    (key : c.key = "LIST.in") : CorrectResult M ρ c (member u c) := by
  unfold member
  split
  next t s q p types args =>
    split
    next ok =>
      obtain ⟨rfl,out,hq⟩ := ok
      obtain ⟨rb⟩ := b.laws.bools _ b.checked.output out
      apply observe_correct b laws
      intro r sort g xs yes good val
      subst s
      have ready' : Ready .list (fun p => u.accept p = true) (members xs) := by
        intro e he
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
        have ok := yes a (List.mem_filter.mp ha).1
        exact ⟨ok,ok,fun _ => rfl⟩
      split
      next hit found =>
        have search := find_sound b.atoms hq ready' found
        have mem : hit.isSome = true ↔
            b.atoms.value q ∈ (expand b.atoms.value xs).map Prod.fst := by
          rw [← membership]
          cases hit with
          | none => exact ⟨fun h => by contradiction,fun h => False.elim (search h)⟩
          | some v => exact ⟨fun _ => List.mem_map.mpr ⟨_,search.2,rfl⟩,fun _ => rfl⟩
        have law := g.member _ _ (named_for b.checked types rfl key) out rb _ good _
          (b.atoms.typed q hq) hit.isSome mem
        have vq : Value M ρ q (b.atoms.value q) := b.atoms.exactValue _ hq
        intro z
        rw [args]
        exact (vq.binary val _ z).trans ((law z).trans
          ((Scalar.Spells.printBool hit.isSome).denotes rb ρ z).symm)
      next => exact True.intro
    next => exact True.intro
  next => exact True.intro

def parsed (u : Runtime) (r : Roles) (p : Pat) : Option Runs :=
  parse u r (p.fold (fun _ ns => ns.foldl max 0 + 1)) p

/-- Reassembly after a head/tail match should recover the original run.
    Use the tail's existing make operation and verify its profile. -/
def fuse (u : Runtime) (r : Roles) (original q : Pat) (xs ys : Runs) : Pat :=
  match q,xs,ys with
  | .app h [.dv t _,_],[(m,p)],[(n,a)] =>
    if p = a ∧ named u.sig h [t,item] r.sort "LIST.make" = true ∧
        u.sig.sortOK [] t = true ∧ domainName? u.sig t = some integers.hook then
      .app h [.dv t (toString (Int.ofNat (m+n))),a]
    else original
  | _,_,_ => original

theorem fuse_correct (b : Basis u choice M ρ c) (laws : RangeLaws u.sig choice M)
    (g : More.Library u.sig M .list r) {q original : Pat} {ys : Runs} (good : ReadyRuns u xs)
    (whole : Value M ρ original (g.pack (expand b.atoms.value xs ++ expand b.atoms.value ys))) :
    SameRegion (M.denotes ρ original) (M.denotes ρ (fuse u r original q xs ys)) := by
  unfold fuse
  split
  next h t _ _ m p n a =>
    split
    next ok =>
      obtain ⟨rfl,mark,well,dom⟩ := ok
      obtain ⟨ri⟩ := b.laws.ints _ well dom
      have hp : u.accept p = true := good _ (.head _)
      have vp : Value M ρ p (b.atoms.value p) := b.atoms.exactValue _ hp
      have vi : Value M ρ (.dv t (toString (Int.ofNat (m+n)))) (ri.encode (Int.ofNat (m+n))) :=
        (Scalar.Spells.printInt _).denotes ri ρ
      have law := laws.make _ g _ _ (named_sound mark) dom ri (Int.ofNat (m+n)) _
        (b.atoms.typed _ hp) (some (m+n)) (.inl (by simp [makeWindow]; omega))
      simp only [expand,List.append_nil,List.replicate_append_replicate] at whole
      exact fun z => (whole z).trans ((vi.binary vp _ z).trans (law z)).symm
    next => exact fun _ => Iff.rfl
  next => exact fun _ => Iff.rfl

def concat (u : Runtime) (c : Call) : Result :=
  match c.args with
  | [.app h [], .bin .conj s p q] =>
    More.withRole u .list c.op.result fun r =>
      match parsed u r p, parsed u r q with
      | some xs, some ys =>
        if c.op.head = r.concat ∧ h = r.unit ∧ count xs ≠ count ys then
          .value (.bot s)
        else .unknown
      | _,_ => .unknown
  | [p,q] =>
    More.withRole u .list c.op.result fun r =>
      match parsed u r p, parsed u r q with
      | some xs, some ys =>
        if c.op.head = r.concat then
          .singleton (if count xs = 0 then q else if count ys = 0 then p else
            fuse u r (.app c.op.head c.args) q xs ys)
        else .unknown
      | _,_ => .unknown
  | _ => .unknown

theorem concat_correct (b : Basis u choice M ρ c) (laws : RangeLaws u.sig choice M) :
    CorrectResult M ρ c (concat u c) := by
  unfold concat
  split
  next h s p q args =>
    apply More.withRole_correct b
    intro r _ g
    split
    next xs ys left right =>
      obtain ⟨hx,val⟩ := parse_sound b laws g left
      obtain ⟨hy,val'⟩ := parse_sound b laws g right
      split
      next ok =>
        obtain ⟨_,_,ne⟩ := ok
        intro z
        refine ⟨fun hz => ?_,fun hz => False.elim hz⟩
        rw [args,Model.denotes,Model.app_binary] at hz
        obtain ⟨_,v,_,hv,_⟩ := hz
        rw [Model.denote,Model.binary] at hv
        have eq := (g.faithful _ _ (ready b hx).1 (.inl rfl) (ready b hy).1 (.inl rfl)
          (((val v).mp hv.1).trans ((val' v).mp hv.2).symm)).2 rfl
        rw [← length b.atoms.value xs,← length b.atoms.value ys,eq] at ne
        exact False.elim (ne rfl)
      next => exact True.intro
    next => exact True.intro
  next p q _ args =>
    apply More.withRole_correct b
    intro r _ g
    split
    next xs ys left right =>
      obtain ⟨hx,val⟩ := parse_sound b laws g left
      obtain ⟨hy,val'⟩ := parse_sound b laws g right
      have good := ready b hx
      have good' := ready b hy
      split
      next head =>
        have whole : Value M ρ (.app c.op.head c.args)
            (g.pack (expand b.atoms.value xs ++ expand b.atoms.value ys)) := by
          rw [args,head]
          exact fun z => (val.binary val' _ z).trans ((g.join _ _ good.1 good'.1 good.2 good'.2 z).trans
            (and_iff_right (.inl rfl)))
        refine ⟨?_,_,fun z => (whole z).trans eq_comm⟩
        split
        next zero =>
          rw [List.eq_nil_of_length_eq_zero ((length b.atoms.value xs).trans zero),List.nil_append] at whole
          exact fun z => (whole z).trans (val' z).symm
        next =>
          split
          next zero =>
            rw [List.eq_nil_of_length_eq_zero ((length b.atoms.value ys).trans zero),List.append_nil] at whole
            exact fun z => (whole z).trans (val z).symm
          next => exact fuse_correct b laws g hx whole
      next => exact True.intro
    next => exact True.intro
  next => exact True.intro

end KoreLean.Builtin.Collections.Sequence.Compact
