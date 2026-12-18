import KoreLean.Builtins.Collections.Spine

namespace KoreLean.Builtin.Collections

/-- The outer option records whether the reader decided enough comparisons.
    Only a successful search may report an absent key. -/
def find (cmp : Pat → Pat → Option Bool) (key : Pat) : Rows Pat → Option (Option Pat)
  | [] => some none
  | (p,v) :: xs =>
    match cmp key p with
    | none => none
    | some true => some (some v)
    | some false => find cmp key xs

def unique (cmp : Pat → Pat → Option Bool) : Rows Pat → Option Bool
  | [] => some true
  | (p,_) :: xs =>
    match find cmp p xs with
    | none => none
    | some (some _) => some false
    | some none => unique cmp xs

def status (k : Kind) (cmp : Pat → Pat → Option Bool) (xs : Rows Pat) : Option Bool :=
  if k = .list then some true else unique cmp xs

namespace KeyIndex

variable {cmp : Pat → Pat → Option Bool}

def distinct (index : KeyIndex cmp) : Std.HashSet String → Rows Pat → Bool
  | _, [] => true
  | seen, (p,_) :: xs =>
    match index.key p with
    | some x => !seen.contains x && index.distinct (seen.insert x) xs
    | none => false

private theorem miss (index : KeyIndex cmp) (p : Pat) (x : String) (hp : index.key p = some x)
    (xs : Rows Pat) (seen : Std.HashSet String) (mem : x ∈ seen)
    (ok : index.distinct seen xs = true) : find cmp p xs = some none := by
  induction xs generalizing seen with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨q,v⟩ := e
    rw [distinct] at ok
    split at ok
    next y hy =>
      obtain ⟨fresh,tail⟩ := Bool.and_eq_true_iff.mp ok
      have ne : x ≠ y := by rintro rfl; simp [mem] at fresh
      rw [find, index.apart p q x y hp hy ne]
      exact ih _ (by simp [mem]) tail
    · contradiction

theorem unique_of_distinct (index : KeyIndex cmp) (xs : Rows Pat) (seen : Std.HashSet String)
    (ok : index.distinct seen xs = true) : unique cmp xs = some true := by
  induction xs generalizing seen with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨p,v⟩ := e
    rw [distinct] at ok
    split at ok
    next x hp =>
      have tail := (Bool.and_eq_true_iff.mp ok).2
      rw [unique, index.miss p x hp xs (seen.insert x) (by simp) tail]
      exact ih _ tail
    · contradiction

end KeyIndex

variable {M : Model} {ρ : Valuation M} {k : Kind} {r : Roles}
  {accept : Pat → Bool} {cmp : Pat → Pat → Option Bool}

theorem find_sound (a : Items M ρ accept cmp) {key : Pat} (hk : accept key = true)
    {xs : Rows Pat} (ok : Ready k (fun q => accept q = true) xs)
    {ans : Option Pat} (runEq : find cmp key xs = some ans) :
    match ans with
    | none => a.value key ∉ (liftRows a.value xs).map Prod.fst
    | some v => accept v = true ∧ (a.value key, a.value v) ∈ liftRows a.value xs := by
  induction xs with
  | nil =>
    have eq : none = ans := Option.some.inj runEq
    subst ans
    simp [liftRows]
  | cons entry xs ih =>
    obtain ⟨p,v⟩ := entry
    obtain ⟨hp, hv, _⟩ := ok (p,v) (.head _)
    have tail : Ready k (fun q => accept q = true) xs := fun y hy => ok y (.tail _ hy)
    rw [find] at runEq
    cases test : cmp key p with
    | none =>
      rw [test] at runEq
      contradiction
    | some b =>
      have eq := a.reflects key p hk hp b test
      rw [test] at runEq
      cases b with
      | true =>
        have hit : some v = ans := Option.some.inj runEq
        subst ans
        exact ⟨hv, by rw [eq.mp rfl]; exact .head _⟩
      | false =>
        have ne : a.value key ≠ a.value p := fun h => Bool.false_ne_true (eq.mpr h)
        have rest := ih tail runEq
        cases ans with
        | none =>
          change a.value key ∉ a.value p :: (liftRows a.value xs).map Prod.fst
          exact fun h => (List.mem_cons.mp h).elim ne rest
        | some t => exact ⟨rest.1, .tail _ rest.2⟩

theorem unique_sound (a : Items M ρ accept cmp) {xs : Rows Pat}
    (ok : Ready k (fun q => accept q = true) xs)
    {b : Bool} (runEq : unique cmp xs = some b) :
    b = true ↔ ((liftRows a.value xs).map Prod.fst).Nodup := by
  induction xs with
  | nil =>
    have eq : true = b := Option.some.inj runEq
    rw [← eq]
    simp [liftRows]
  | cons entry xs ih =>
    obtain ⟨p,v⟩ := entry
    have hp := (ok (p,v) (.head _)).1
    have tail : Ready k (fun q => accept q = true) xs := fun y hy => ok y (.tail _ hy)
    change b = true ↔ (a.value p :: (liftRows a.value xs).map Prod.fst).Nodup
    rw [List.nodup_cons]
    rw [unique] at runEq
    cases searched : find cmp p xs with
    | none =>
      rw [searched] at runEq
      contradiction
    | some ans =>
      rw [searched] at runEq
      have facts := find_sound a hp tail searched
      cases ans with
      | none =>
        rw [and_iff_right facts]
        exact ih tail runEq
      | some q =>
        have hit : a.value p ∈ (liftRows a.value xs).map Prod.fst :=
          List.mem_map.mpr ⟨_, facts.2, rfl⟩
        have no : false = b := Option.some.inj runEq
        rw [← no]
        exact ⟨fun h => False.elim (Bool.false_ne_true h), fun h => False.elim (h.1 hit)⟩

theorem status_sound (a : Items M ρ accept cmp) {xs : Rows Pat}
    (ok : Ready k (fun q => accept q = true) xs)
    {b : Bool} (runEq : status k cmp xs = some b) :
    b = true ↔ Valid k (liftRows a.value xs) := by
  unfold status at runEq
  split at runEq
  next list =>
    exact ⟨fun _ => Or.inl list, fun _ => (Option.some.inj runEq).symm⟩
  next nonlist =>
    have equiv := unique_sound a ok runEq
    exact ⟨fun h => Or.inr (equiv.mp h), fun h => equiv.mpr (Or.resolve_left h nonlist)⟩

end KoreLean.Builtin.Collections
