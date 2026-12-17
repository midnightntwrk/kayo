import KoreLean.Builtins.Collections.Graph

namespace KoreLean.Builtin.Collections

/-- The budget only bounds descent through concat nodes. An exhausted
    traversal declines to answer and never asserts undefinedness. -/
def unpack (k : Kind) (r : Roles) (accept : Pat → Bool) : Nat → Pat → Option (Rows Pat)
  | 0, _ => none
  | fuel + 1, p =>
    match p with
    | .app h [] => if h = r.unit then some [] else none
    | .app h [a] =>
      if h = r.elem ∧ k ≠ .map ∧ accept a = true then some [(a,a)] else none
    | .app h [a,b] =>
      if h = r.concat then do
        let xs ← unpack k r accept fuel a
        let ys ← unpack k r accept fuel b
        return xs ++ ys
      else if h = r.elem ∧ k = .map ∧ accept a = true ∧ accept b = true then some [(a,b)]
      else none
    | _ => none

def read (k : Kind) (r : Roles) (accept : Pat → Bool) (p : Pat) : Option (Rows Pat) :=
  unpack k r accept (p.fold (fun _ ns => ns.foldl max 0 + 1)) p

def write (k : Kind) (r : Roles) : Rows Pat → Pat
  | [] => .app r.unit []
  | (a,b) :: xs =>
    let e := if k = .map then Pat.app r.elem [a,b] else Pat.app r.elem [a]
    if xs.isEmpty then e else .app r.concat [e, write k r xs]

variable {M : Model} {ρ : Valuation M} {k : Kind} {r : Roles}
  {accept : Pat → Bool} {compare : Pat → Pat → Option Bool}

theorem Algebra.empty (A : Algebra M k r) :
    Represents A ρ (.app r.unit []) [] := by
  intro z
  rw [Model.denotes, Model.app_nullary, Head.subst_id, A.unit]
  simp [Valid]

theorem Algebra.single_item (A : Algebra M k r) (a : Items M ρ accept compare)
    (nonmap : k ≠ .map) (p : Pat) (ok : accept p = true) :
    Represents A ρ (.app r.elem [p]) [(a.value p, a.value p)] := by
  intro z
  rw [Model.denotes, Model.app_unary, Head.subst_id]
  have law := A.single nonmap (a.value p) (a.typed p ok) z
  constructor
  · rintro ⟨x, hx, rel⟩
    rw [← (a.exactValue p ok x).mp hx] at rel
    exact ⟨by simp [Valid], law.mp rel⟩
  · exact fun h => ⟨_, (a.exactValue p ok _).mpr rfl, law.mpr h.2⟩

theorem Algebra.pair_item (A : Algebra M k r) (a : Items M ρ accept compare)
    (map : k = .map) (p q : Pat) (hp : accept p = true) (hq : accept q = true) :
    Represents A ρ (.app r.elem [p,q]) [(a.value p, a.value q)] := by
  intro z
  rw [Model.denotes, Model.app_binary, Head.subst_id]
  have law := A.binding map (a.value p) (a.value q) (a.typed p hp) (a.typed q hq) z
  constructor
  · rintro ⟨x, y, hx, hy, rel⟩
    rw [← (a.exactValue p hp x).mp hx, ← (a.exactValue q hq y).mp hy] at rel
    exact ⟨by simp [Valid], law.mp rel⟩
  · exact fun h => ⟨_, _, (a.exactValue p hp _).mpr rfl, (a.exactValue q hq _).mpr rfl,
      law.mpr h.2⟩

open CheckedCall

theorem unpack_sound (A : Algebra M k r) (a : Items M ρ accept compare)
    {n : Nat} {p : Pat} {xs : Rows Pat} (ok : unpack k r accept n p = some xs) :
    Ready k (fun q => accept q = true) xs ∧ Represents A ρ p (liftRows a.value xs) := by
  induction n generalizing p xs with
  | zero => contradiction
  | succ n ih =>
    cases p with
    | app h args =>
      cases args with
      | nil =>
        rw [unpack] at ok
        split at ok
        next head =>
          subst h
          rw [← Option.some.inj ok]
          exact ⟨by simp [Ready], A.empty⟩
        next => contradiction
      | cons x args =>
        cases args with
        | nil =>
          rw [unpack] at ok
          split at ok
          next tests =>
            obtain ⟨rfl, nonmap, hx⟩ := tests
            rw [← Option.some.inj ok]
            exact ⟨by simp [Ready, hx], A.single_item a nonmap x hx⟩
          next => contradiction
        | cons y args =>
          cases args with
          | nil =>
            rw [unpack] at ok
            split at ok
            next head =>
              subst h
              obtain ⟨left, hl, rest⟩ := bind_some ok
              obtain ⟨right, hr, result⟩ := bind_some rest
              have eq : left ++ right = xs := Option.some.inj result
              subst xs
              obtain ⟨gl, dl⟩ := ih hl
              obtain ⟨gr, dr⟩ := ih hr
              constructor
              · intro z hz
                exact (List.mem_append.mp hz).elim (gl z) (gr z)
              · rw [liftRows, List.map_append]
                exact dl.concat dr (a.ready gl) (a.ready gr)
            next =>
              split at ok
              next tests =>
                obtain ⟨rfl, map, hx, hy⟩ := tests
                rw [← Option.some.inj ok]
                exact ⟨by simp [Ready, map, hx, hy], A.pair_item a map x y hx hy⟩
              next => contradiction
          | cons => contradiction
    | _ => contradiction

theorem read_sound (A : Algebra M k r) (a : Items M ρ accept compare)
    {p : Pat} {xs : Rows Pat} (ok : read k r accept p = some xs) :
    Ready k (fun q => accept q = true) xs ∧ Represents A ρ p (liftRows a.value xs) :=
  unpack_sound A a ok

theorem write_sound (A : Algebra M k r) (a : Items M ρ accept compare)
    {xs : Rows Pat} (ok : Ready k (fun q => accept q = true) xs) :
    Represents A ρ (write k r xs) (liftRows a.value xs) := by
  induction xs with
  | nil => exact A.empty
  | cons entry xs ih =>
    obtain ⟨p,q⟩ := entry
    obtain ⟨hp, hq, same⟩ := ok (p,q) (.head _)
    have tail : Ready k (fun q => accept q = true) xs := fun y hy => ok y (.tail _ hy)
    have one : Ready k (fun q => accept q = true) [(p,q)] := by
      intro y hy
      rw [List.mem_singleton.mp hy]
      exact ⟨hp, hq, same⟩
    have first : Represents A ρ
        (if k = .map then Pat.app r.elem [p,q] else Pat.app r.elem [p])
        (liftRows a.value [(p,q)]) := by
      split
      next map => exact A.pair_item a map p q hp hq
      next nonmap =>
        have eq : p = q := same nonmap
        subst q
        exact A.single_item a nonmap p hp
    cases xs with
    | nil => exact first
    | cons => exact first.concat (ih tail) (a.ready one) (a.ready tail)

/-- Normalization preserves an empty denotation as well as each value.
    A set/map with overlapping keys never gets a fabricated merged value. -/
theorem normalize_sound (A : Algebra M k r) (a : Items M ρ accept compare)
    {p : Pat} {xs : Rows Pat} (ok : read k r accept p = some xs) :
    SameRegion (M.denotes ρ p) (M.denotes ρ (write k r xs)) := by
  obtain ⟨ready, den⟩ := read_sound A a ok
  exact fun z => (den z).trans (write_sound A a ready z).symm

end KoreLean.Builtin.Collections
