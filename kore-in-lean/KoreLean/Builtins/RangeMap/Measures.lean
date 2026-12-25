import KoreLean.Builtins.RangeMap.Spine

namespace KoreLean.Builtin.RangeMap.Runtime

open Collections (named_for)

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M} {c : Call}

def count? (u : Runtime) : List Segment → Option Nat
  | [] => some 0
  | [_] => some 1
  | [x,y] =>
    if x.hi ≠ y.lo ∧ y.hi ≠ x.lo then some 2
    else if (adjacency.key,"as-written") ∈ u.rs then some 2
    else match u.cmp x.payload y.payload with
      | some false => some 2
      | some true => if (adjacency.key,"merged") ∈ u.rs then some 1 else none
      | none => none
  | _ => none

theorem count_sound (b : Basis u choice M ρ) {xs : List Segment} {n : Nat}
    (ready : Prepared u xs) (ok : u.count? xs = some n) :
    Count choice (materialize b.atoms.value xs) n := by
  unfold count? at ok
  split at ok
  · cases ok; exact .empty
  · cases ok; exact .one _
  next x y =>
    let a := x.map b.atoms.value
    let d := y.map b.atoms.value
    split at ok
    next gap => cases ok; exact .apart a d (.inl gap)
    next touch =>
      split at ok
      next mode => cases ok; exact .written a d (b.selected _ _ mode)
      next =>
        have cmp := b.atoms.reflects _ _ (ready.2 x (.head _)).2 (ready.2 y (.tail _ (.head _))).2
        split at ok
        next test =>
          cases ok
          exact .apart a d (.inr (fun eq => Bool.false_ne_true ((cmp _ test).mpr eq)))
        next test =>
          split at ok
          next mode =>
            cases ok
            have edge : x.hi = y.lo ∨ y.hi = x.lo := by omega
            exact .merged a d edge ((cmp _ test).mp rfl) (b.selected _ _ mode)
          next => contradiction
        next => contradiction
  next => contradiction

def size (u : Runtime) (c : Call) : Result :=
  match c.op.args,c.args with
  | [s],[p] =>
    if domainName? u.sig c.op.result = some integers.hook then
      match roles? u.sig s with
      | some r =>
        match u.read r p with
        | some (some xs) =>
          match u.count? xs with
          | some n => .value (.dv c.op.result (toString (Int.ofNat n)))
          | none => .unknown
        | _ => .unknown
      | none => .unknown
    else .unknown
  | _,_ => .unknown

theorem size_correct (b : Basis u choice M ρ) (checked : CheckedCall u.sig c)
    (key : c.key = "RANGEMAP.size") : CorrectResult M ρ c (u.size c) := by
  unfold size
  split
  next s p types args =>
    split
    next out =>
      split
      next r role =>
        obtain ⟨known,sort⟩ := roles_sound role
        obtain ⟨g⟩ := b.laws.library _ known
        subst s
        split
        next xs hit =>
          obtain ⟨good,val⟩ := read_sound b g hit
          split
          next n result =>
            obtain ⟨ri⟩ := b.laws.ints _ checked.output out
            have law := g.size _ _ (named_for checked types rfl key) out ri _ (good.good b)
              n (count_sound b good result)
            intro z
            rw [args]
            exact (val.unary _ z).trans ((law z).trans
              ((Scalar.Spells.printInt (Int.ofNat n)).denotes ri ρ z).symm)
          next => exact True.intro
        next => exact True.intro
      next => exact True.intro
    next => exact True.intro
  next => exact True.intro

def includePair (x y : Segment) (same : Bool) : Bool :=
  decide (y.lo ≤ x.lo ∧ x.hi ≤ y.hi) && same

theorem includePair_sound {α : Sort _} {x y : Segment} {same : Bool} (f : Pat → α)
    (proper : x.lo < x.hi) (cmp : same = true ↔ f x.payload = f y.payload) :
    includePair x y same = true ↔
      ∀ i v, Binds (materialize f [x]) i v → Binds (materialize f [y]) i v := by
  simp only [includePair,Bool.and_eq_true,decide_eq_true_eq,cmp,Binds,materialize,
    List.map_cons,List.map_nil,List.mem_singleton,exists_eq_left,Span.holds,Span.map]
  constructor
  · rintro ⟨⟨lo,hi⟩,val⟩ i v ⟨⟨l,h⟩,rfl⟩
    exact ⟨⟨Int.le_trans lo l,Int.lt_of_lt_of_le h hi⟩,val.symm⟩
  · intro included
    have a := included x.lo _ ⟨⟨Int.le_refl _,proper⟩,rfl⟩
    have d := included (x.hi - 1) _ ⟨by omega,rfl⟩
    exact ⟨⟨a.1.1,by omega⟩,a.2.symm⟩

def inclusion (u : Runtime) (c : Call) : Result :=
  match c.op.args,c.args with
  | [s,t],[p,q] =>
    if s = t ∧ domainName? u.sig c.op.result = some booleans.hook then
      match roles? u.sig s with
      | some r =>
        match u.read r p,u.read r q with
        | some (some [x]),some (some [y]) =>
          match u.cmp x.payload y.payload with
          | some same => .value (.dv c.op.result (toString (includePair x y same)))
          | _ => .unknown
        | _,_ => .unknown
      | _ => .unknown
    else .unknown
  | _,_ => .unknown

theorem inclusion_correct (b : Basis u choice M ρ) (checked : CheckedCall u.sig c)
    (key : c.key = "RANGEMAP.inclusion") : CorrectResult M ρ c (u.inclusion c) := by
  unfold inclusion
  split
  next s t p q types args =>
    split
    next yes =>
      obtain ⟨rfl,out⟩ := yes
      split
      next r role =>
        obtain ⟨known,sort⟩ := roles_sound role
        obtain ⟨g⟩ := b.laws.library _ known
        rw [← sort] at types
        split
        next x y left right =>
          obtain ⟨l,vx⟩ := read_sound b g left
          obtain ⟨d,vy⟩ := read_sound b g right
          split
          next same test =>
            obtain ⟨rb⟩ := b.laws.bools _ checked.output out
            have cmp := b.atoms.reflects _ _ (l.2 x (.head _)).2 (d.2 y (.head _)).2 same test
            have law := g.inclusion _ _ (named_for checked types rfl key) out rb _ _
              (l.good b) (d.good b) _ (includePair_sound b.atoms.value (l.2 x (.head _)).1 cmp)
            intro z
            rw [args]
            exact (vx.binary vy _ z).trans ((law z).trans
              ((Scalar.Spells.printBool (includePair x y same)).denotes rb ρ z).symm)
          next => exact True.intro
        next => exact True.intro
      next => exact True.intro
    next => exact True.intro
  next => exact True.intro

end KoreLean.Builtin.RangeMap.Runtime
