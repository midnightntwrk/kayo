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

/-- A bucket is an ordered subsequence. A missing key declines the whole
    index, so no unclassified row can hide an inconclusive comparison. -/
structure KeyBuckets {cmp : Pat → Pat → Option Bool} (i : KeyIndex cmp) (xs : Rows Pat) where
  table : Std.HashMap String (Rows Pat)
  covered : ∀ r ∈ xs, ∃ k, i.key r.1 = some k
  valid : ∀ k, table.getD k [] = xs.filter (fun r => i.key r.1 == some k)

namespace KeyBuckets

variable {cmp : Pat → Pat → Option Bool} {i : KeyIndex cmp} {xs : Rows Pat}

def empty (i : KeyIndex cmp) : KeyBuckets i [] :=
  ⟨{}, by simp, by simp⟩

def push (b : KeyBuckets i xs) (r : Pat × Pat) (k : String) (h : i.key r.1 = some k) :
    KeyBuckets i (r :: xs) where
  table := b.table.insert k (r :: b.table.getD k [])
  covered := List.forall_mem_cons.mpr ⟨⟨_,h⟩, b.covered⟩
  valid := by
    intro y
    rw [Std.HashMap.getD_insert, List.filter_cons, h, b.valid, b.valid]
    split <;> simp_all

def build (i : KeyIndex cmp) : (xs : Rows Pat) → Option (KeyBuckets i xs)
  | [] => some (empty i)
  | r :: xs => do
    let b ← build i xs
    match h : i.key r.1 with
    | none => none
    | some k => some (b.push r k h)

private theorem filter_eq {p : Pat} {k : String} (h : i.key p = some k)
    (total : ∀ r ∈ xs, ∃ y, i.key r.1 = some y) :
    find cmp p (xs.filter (fun r => i.key r.1 == some k)) = find cmp p xs := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    obtain ⟨q,v⟩ := r
    obtain ⟨⟨y,hy⟩,tail⟩ := List.forall_mem_cons.mp total
    change i.key q = some y at hy
    by_cases eq : k = y
    · subst y
      simp [hy, find, ih tail]
    · simp [hy, Ne.symm eq, find, i.apart p q k y h hy eq, ih tail]

theorem find_bucket_eq (b : KeyBuckets i xs) {p : Pat} {k : String} (h : i.key p = some k) :
    find cmp p (b.table.getD k []) = find cmp p xs := by
  rw [b.valid]
  exact filter_eq h b.covered

def query (b : KeyBuckets i xs) (p : Pat) :=
  match i.key p with
  | none => find cmp p xs
  | some k => find cmp p (b.table.getD k [])

theorem query_eq (b : KeyBuckets i xs) (p : Pat) : b.query p = find cmp p xs := by
  unfold query
  split
  · rfl
  · exact b.find_bucket_eq (by assumption)

variable {α : Type}

/-- Keep the full suffix in the index even when the result drops a duplicate. -/
def scan (i : KeyIndex cmp) (step : Pat × Pat → Option (Option Pat) → α → α) (z : α) :
    (xs : Rows Pat) → Option (KeyBuckets i xs × α)
  | [] => some (empty i, z)
  | r :: xs => do
    let (b, acc) ← scan i step z xs
    match h : i.key r.1 with
    | none => none
    | some k =>
      let hit := find cmp r.1 (b.table.getD k [])
      some (b.push r k h, step r hit acc)

theorem scan_eq (step : Pat × Pat → Option (Option Pat) → α → α) (z : α)
    (spec : Rows Pat → α) (nil : spec [] = z)
    (cons : ∀ r rs, spec (r :: rs) = step r (find cmp r.1 rs) (spec rs))
    {out : KeyBuckets i xs × α} (ok : scan i step z xs = some out) : out.2 = spec xs := by
  induction xs with
  | nil => cases ok; exact nil.symm
  | cons r rs ih =>
    rw [scan] at ok
    obtain ⟨⟨b,acc⟩,tail,eq⟩ := CheckedCall.bind_some ok
    dsimp only at eq
    split at eq
    · contradiction
    next k h =>
      cases eq
      simp only [cons, b.find_bucket_eq h, ← ih tail]

def fold (index : Indexer cmp) (step : Pat × Pat → Option (Option Pat) → α → α)
    (z : α) (spec : Rows Pat → α) (xs : Rows Pat) : α :=
  match xs with
  | (p,_) :: _ :: _ =>
    match index p with
    | some idx =>
      match scan idx step z xs with
      | some out => out.2
      | none => spec xs
    | none => spec xs
  | _ => spec xs

theorem fold_eq (index : Indexer cmp) (step : Pat × Pat → Option (Option Pat) → α → α)
    (z : α) (spec : Rows Pat → α) (nil : spec [] = z)
    (cons : ∀ r rs, spec (r :: rs) = step r (find cmp r.1 rs) (spec rs)) :
    fold index step z spec = spec := by
  funext xs
  unfold fold
  split
  · split
    · split
      · exact scan_eq step z spec nil cons (by assumption)
      · rfl
    · rfl
  · rfl

def uniqueStep (_ : Pat × Pat) (hit : Option (Option Pat)) (tail : Option Bool) :=
  match hit with
  | none => none
  | some (some _) => some false
  | some none => tail

def uniqueIndexed (index : Indexer cmp) := fold index uniqueStep (some true) (unique cmp)

theorem uniqueIndexed_eq (index : Indexer cmp) : uniqueIndexed index = unique cmp :=
  fold_eq _ _ _ _ rfl (fun ⟨_,_⟩ _ => by rw [unique]; rfl)

/-- A one-off lookup can skip certified misses without allocating a table. -/
def probe (i : KeyIndex cmp) (p : Pat) (x : String) (q : Pat) :=
  match i.key q with
  | some y => if x = y then cmp p q else some false
  | none => cmp p q

def findOne (index : Indexer cmp) (p : Pat) (xs : Rows Pat) :=
  match index p with
  | some idx =>
    match idx.key p with
    | some x => find (fun _ => probe idx p x) p xs
    | none => find cmp p xs
  | none => find cmp p xs

theorem findOne_eq (index : Indexer cmp) : findOne index = find cmp := by
  funext p xs
  unfold findOne
  split
  next idx _ =>
    split
    next x hp =>
      have eq : probe idx p x = cmp p := by
        funext q
        unfold probe
        split
        next y hq =>
          split
          · rfl
          next ne => exact (idx.apart p q x y hp hq ne).symm
        · rfl
      rw [eq]
      induction xs with
      | nil => rfl
      | cons r xs ih => simp only [find, ih]
    · rfl
  · rfl

end KeyBuckets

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
