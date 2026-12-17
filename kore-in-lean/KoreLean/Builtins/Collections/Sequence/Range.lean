import KoreLean.Builtins.Collections.Sequence.Window

namespace KoreLean.Builtin.Collections.Sequence

open More (Library withRole withRole_correct input input_correct)

structure RangeLaws (sig : Signature) (choice : Choice) (M : Model) : Prop where
  make : ∀ r (g : Library sig M .list r) h s,
    Named sig h [s,item] r.sort "LIST.make" → domainName? sig s = some integers.hook →
    ∀ (ri : Representation integers M s) n x, M.carrier item x →
    ∀ pos, (makeWindow n).allows choice pos →
    ∀ z, M.rel h [ri.encode n,x] z ↔ Seen pos (fun i => g.pack (List.replicate i (x,x))) z
  range : ∀ r (g : Library sig M .list r) h s t,
    Named sig h [r.sort,s,t] r.sort "LIST.range" →
    domainName? sig s = some integers.hook → domainName? sig t = some integers.hook →
    ∀ (ri : Representation integers M s) (rj : Representation integers M t)
      xs i j, Usable M .list xs →
    ∀ pos, (rangeWindow xs.length i j).allows choice pos →
    ∀ z, M.rel h [g.pack xs,ri.encode i,rj.encode j] z ↔
      Seen pos (fun start => g.pack (rangeRows xs j start)) z

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M} {c : Call}

/-- List creation can request an arbitrarily large output from a short
    token. A resource refusal has no mathematical consequences. -/
def make (limit : Nat) (u : Runtime) (c : Call) : Result :=
  match c.args with
  | [.dv s text,q] =>
    if c.op.args = [s,item] ∧ u.accept q = true then
      withRole u .list c.op.result fun r =>
      number u s text fun n =>
        if n.toNat ≤ limit then answer u r (makeWindow n) (fun i => List.replicate i (q,q))
        else .singleton (.app c.op.head c.args)
    else .unknown
  | _ => .unknown

theorem make_correct (limit : Nat) (b : Basis u choice M ρ c) (laws : RangeLaws u.sig choice M)
    (hk : c.key = "LIST.make") : CorrectResult M ρ c (make limit u c) := by
  unfold make
  split
  next s text q args =>
    split
    next ok =>
      obtain ⟨types,hq⟩ := ok
      apply withRole_correct b
      intro r sort g
      apply number_correct b
      intro domain ri n val
      split
      next =>
        apply answer_correct b g
        intro pos accepted z
        have itemVal : Value M ρ q (b.atoms.value q) := b.atoms.exactValue _ hq
        have law := laws.make _ g _ _ (named_for b.checked types sort.symm hk)
          domain ri n _ (b.atoms.typed _ hq) pos accepted
        rw [args]
        refine (val.binary itemVal _ z).trans ?_
        simpa only [lift_repeat] using law z
      next large =>
        have pos : 0 ≤ (n : Int) := by
          change ¬ Int.toNat n ≤ limit at large
          exact Int.le_of_not_gt fun h => large ((Int.toNat_eq_zero.mpr (Int.le_of_lt h)) ▸ Nat.zero_le limit)
        have itemVal : Value M ρ q (b.atoms.value q) := b.atoms.exactValue _ hq
        have law := laws.make _ g _ _ (named_for b.checked types sort.symm hk)
          domain ri n _ (b.atoms.typed _ hq) (some n.toNat) (.inl (by simp [makeWindow,pos]))
        refine ⟨fun _ => Iff.rfl, g.pack (List.replicate n.toNat (b.atoms.value q,b.atoms.value q)),?_⟩
        intro z
        rw [args]
        exact (val.binary itemVal _ z).trans ((law z).trans eq_comm)
    next => exact True.intro
  next => exact True.intro

def range (u : Runtime) (c : Call) : Result :=
  match c.args with
  | [p,.dv s first,.dv t last] =>
    if c.op.args = [c.op.result,s,t] then
      withRole u .list c.op.result fun r =>
      number u s first fun i =>
      number u t last fun j =>
      input u .list r p fun xs => answer u r (rangeWindow xs.length i j) (rangeRows xs j)
    else .unknown
  | _ => .unknown

theorem range_correct (b : Basis u choice M ρ c) (laws : RangeLaws u.sig choice M)
    (hk : c.key = "LIST.range") : CorrectResult M ρ c (range u c) := by
  unfold range
  split
  next p s first t last args =>
    split
    next types =>
      apply withRole_correct b
      intro r sort g
      rw [← sort] at types
      apply number_correct b
      intro ds ri i vi
      apply number_correct b
      intro dt rj j vj
      apply input_correct b g
      intro xs _ good val
      apply answer_correct b g
      intro pos accepted z
      have len := liftRows_length b.atoms.value xs
      rw [← len] at accepted
      have law := laws.range _ g _ _ _ (named_for b.checked types sort.symm hk)
        ds dt ri rj _ i j good pos accepted
      rw [args]
      refine (RangeMap.Runtime.ternary val vi vj _ z).trans ?_
      simpa only [lift_range] using law z
    next => exact True.intro
  next => exact True.intro

end KoreLean.Builtin.Collections.Sequence
