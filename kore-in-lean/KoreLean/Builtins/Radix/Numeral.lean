import KoreLean.Builtins.Text

namespace KoreLean.Builtin.Radix

abbrev Legal (r : Int) : Prop := 2 ≤ r ∧ r ≤ 36

/-- The sentinel 36 is excluded at every legal radix. Only ASCII
    decimal digits and the two Latin alphabets are numeral characters. -/
def digit (d : Char) : Nat :=
  let u := d.toNat
  if 48 ≤ u ∧ u ≤ 57 then u - 48
  else if 65 ≤ u ∧ u ≤ 90 then u - 65 + 10
  else if 97 ≤ u ∧ u ≤ 122 then u - 97 + 10
  else 36

def digits : List Char → List Char
  | '+' :: ds | '-' :: ds => ds
  | ds => ds

def signed (cs : List Char) (n : Nat) : Int :=
  if cs.head? = some '-' then -Int.ofNat n else Int.ofNat n

/-- t173 and t466. Each next digit advances the place values of
    the prefix. No minimality constraint applies to an input string. -/
def Reads (r : Int) (s : String) (z : Int) : Prop :=
  let ds := digits s.toList
  Legal r ∧ ds ≠ [] ∧ (∀ d ∈ ds, digit d < r.toNat) ∧
    signed s.toList (ds.foldl (fun x d => x*r.toNat + digit d) 0) = z

def scan (r : Nat) : List Char → Nat → Option Nat
  | [], x => some x
  | d :: ds, x =>
    if digit d < r then scan r ds (x*r + digit d) else none

theorem scan_iff (r : Nat) (ds : List Char) (x n : Nat) :
    scan r ds x = some n ↔ (∀ d ∈ ds, digit d < r) ∧
      ds.foldl (fun z d => z*r + digit d) x = n := by
  induction ds generalizing x with
  | nil => simp [scan]
  | cons d ds ih =>
    rw [scan,List.foldl_cons]
    split
    next fit =>
      rw [ih]
      constructor
      · rintro ⟨valid,eq⟩
        refine ⟨?_,eq⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | mem
        · exact fit
        · exact valid e mem
      · rintro ⟨valid,eq⟩
        exact ⟨fun e he => valid e (List.mem_cons_of_mem d he),eq⟩
    next bad =>
      constructor
      · intro h
        contradiction
      · rintro ⟨valid,_⟩
        exact False.elim (bad (valid d List.mem_cons_self))

def parse (r : Int) (s : String) : Option Int :=
  if Legal r ∧ digits s.toList ≠ [] then
    (scan r.toNat (digits s.toList) 0).map (signed s.toList)
  else none

theorem parse_iff (r : Int) (s : String) (z : Int) :
    parse r s = some z ↔ Reads r s z := by
  unfold parse Reads
  split
  next ok =>
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨n,read,eq⟩
      obtain ⟨valid,value⟩ := (scan_iff _ _ _ _).mp read
      exact ⟨ok.1,ok.2,valid,(congrArg (signed _) value).trans eq⟩
    · rintro ⟨_,_,valid,eq⟩
      exact ⟨_,(scan_iff _ _ _ _).mpr ⟨valid,rfl⟩,eq⟩
  next bad =>
    constructor
    · intro h
      contradiction
    · rintro ⟨valid,nonempty,_⟩
      exact False.elim (bad ⟨valid,nonempty⟩)

theorem Reads.unique {r : Int} {s : String} {a b : Int}
    (ha : Reads r s a) (hb : Reads r s b) : a = b :=
  Option.some.inj (((parse_iff r s a).mpr ha).symm.trans ((parse_iff r s b).mpr hb))

end KoreLean.Builtin.Radix
