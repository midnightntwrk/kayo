import KoreLean.Builtins.Collections.Operations

/-! Catalogue snapshot stage1-kore-in-k-freeze. t798 recognizes SortRange by its whole
    name. t790 identifies the library production by agreement of its
    marks, or by the selected reading if the marks differ. -/

namespace KoreLean.Builtin.RangeMap

open Collections (Roles item Named named named_sound attributes? reference?)
open CheckedCall

def rangeSort : KSort := .app "SortRange" []

def recognition : Point := ⟨"hook-constant-recognition", "kk:t790-hook-constant-recognition"⟩
def offDomain : Point := ⟨"rangemap-off-domain", "kk:t355-rangemap-off-domain"⟩
def improper : Point := ⟨"rangemap-empty-range-element", "kk:t469-rangemap-element-choice-writings"⟩

def byName (d : SymbolDecl) : Prop := d.name = "LblRangeMap'Coln'Range"
def keywordMarks (d : SymbolDecl) : List String :=
  d.attrs.filterMap fun
    | .app ⟨"symbol'Kywd'", []⟩ [.lit t] => some t
    | _ => none

def byKeyword (d : SymbolDecl) : Prop :=
  keywordMarks d = ["RangeMap:Range"]

def Marked (choice : Choice) (d : SymbolDecl) : Prop :=
  (byName d ∧ byKeyword d) ∨
  (choice recognition.key = "by-id" ∧ byName d) ∨
  (choice recognition.key = "by-kywd" ∧ byKeyword d)

def recognized (rs : Readings) (d : SymbolDecl) : Bool :=
  let idMark := d.name == "LblRangeMap'Coln'Range"
  let kwMark := keywordMarks d == ["RangeMap:Range"]
  (idMark && kwMark) ||
    ((rs.contains (recognition.key, "by-id") && idMark) ||
      (rs.contains (recognition.key, "by-kywd") && kwMark))

theorem marked {choice : Choice} {rs : Readings} {d : SymbolDecl}
    (ext : ExtendsReadings choice rs) (ok : recognized rs d = true) : Marked choice d := by
  simp only [recognized, Bool.or_eq_true_iff, Bool.and_eq_true_iff, List.contains_iff_mem, beq_iff_eq] at ok
  rcases ok with both | ⟨sel, name⟩ | ⟨sel, kw⟩
  · exact Or.inl both
  · exact Or.inr (Or.inl ⟨ext _ _ sel, name⟩)
  · exact Or.inr (Or.inr ⟨ext _ _ sel, kw⟩)

def RangeHead (sig : Signature) (choice : Choice) (h : Head) : Prop :=
  ∃ d, Declared sig d ⟨h, [item,item], rangeSort⟩ ∧ Marked choice d

def rangeHead (sig : Signature) (rs : Readings) (h : Head) : Bool :=
  sig.declarations.any fun d => decide (d.params = [] ∧ h.sorts = [] ∧
    (⟨h, [item,item], rangeSort⟩ : Operation) = d.operation [] ∧ recognized rs d = true)

theorem rangeHead_sound {choice : Choice} {rs : Readings} {sig : Signature} {h : Head}
    (ext : ExtendsReadings choice rs) (ok : rangeHead sig rs h = true) :
    RangeHead sig choice h := by
  unfold rangeHead at ok
  obtain ⟨d, mem, tests⟩ := List.any_eq_true.mp ok
  obtain ⟨params, mono, op, mark⟩ := of_decide_eq_true tests
  refine ⟨d, ⟨mem, ?_, ?_, ?_⟩, marked ext mark⟩
  · change h.sorts.length = d.params.length
    simp only [mono, params, List.length_nil]
  · change h.sorts.all (sig.sortOK []) = true
    rw [mono] <;> rfl
  · change (⟨h, [item,item], rangeSort⟩ : Operation) = d.operation h.sorts
    rw [mono]
    exact op

structure Known (sig : Signature) (r : Roles) : Prop where
  domain : domainName? sig r.sort = some "RANGEMAP.RangeMap"
  refs : ∃ attrs, attributes? sig r.sort = some attrs ∧
    reference? attrs "unit" = some r.unit ∧ reference? attrs "element" = some r.elem ∧
    reference? attrs "concat" = some r.concat
  empty : Named sig r.unit [] r.sort "RANGEMAP.unit"
  singleton : Named sig r.elem [rangeSort,item] r.sort "RANGEMAP.elementRng"
  combine : Named sig r.concat [r.sort,r.sort] r.sort "RANGEMAP.concat"
  separate : r.elem ≠ r.concat

def roles? (sig : Signature) (s : KSort) : Option Roles := do
  guard (domainName? sig s == some "RANGEMAP.RangeMap")
  let attrs ← attributes? sig s
  let u ← reference? attrs "unit"
  let e ← reference? attrs "element"
  let c ← reference? attrs "concat"
  guard (e ≠ c)
  guard (named sig u [] s "RANGEMAP.unit")
  guard (named sig e [rangeSort,item] s "RANGEMAP.elementRng")
  guard (named sig c [s,s] s "RANGEMAP.concat")
  return ⟨s,u,e,c⟩

theorem roles_sound {sig : Signature} {s : KSort} {r : Roles}
    (ok : roles? sig s = some r) : Known sig r ∧ r.sort = s := by
  unfold roles? at ok
  obtain ⟨domain, rest⟩ := guard_some ok
  obtain ⟨attrs, ha, rest⟩ := bind_some rest
  obtain ⟨u, hu, rest⟩ := bind_some rest
  obtain ⟨e, he, rest⟩ := bind_some rest
  obtain ⟨c, hc, rest⟩ := bind_some rest
  obtain ⟨apart, rest⟩ := guard_some rest
  obtain ⟨unit, rest⟩ := guard_some rest
  obtain ⟨elem, rest⟩ := guard_some rest
  obtain ⟨concat, result⟩ := guard_some rest
  have eq : (⟨s,u,e,c⟩ : Roles) = r := Option.some.inj result
  subst r
  exact ⟨⟨eq_of_beq domain, ⟨attrs, ha, hu, he, hc⟩, named_sound unit, named_sound elem,
    named_sound concat, apart⟩, rfl⟩

end KoreLean.Builtin.RangeMap

/-! t469 (1), t735, t565. Intervals are half open. The finite
    presentation of a map keeps its cuts, including those between equal
    values. None of the point queries sees how the intervals are stored. -/

namespace KoreLean.Builtin.RangeMap

structure Span (α : Type) where
  lo : Int
  hi : Int
  payload : α
  deriving DecidableEq

variable {α β : Type}

abbrev Span.holds (e : Span α) (i : Int) := e.lo ≤ i ∧ i < e.hi

abbrev Span.apart (e f : Span α) := e.hi ≤ f.lo ∨ f.hi ≤ e.lo

theorem apart_excludes {x y : Span α} {i : Int} (sep : Span.apart x y)
    (hx : x.holds i) (hy : y.holds i) : False := by
  rcases sep with a | b
  · exact (Int.not_le_of_gt hx.2) (Int.le_trans a hy.1)
  · exact (Int.not_le_of_gt hy.2) (Int.le_trans b hx.1)

def Binds (xs : List (Span α)) (i : Int) (a : α) : Prop :=
  ∃ x ∈ xs, x.holds i ∧ x.payload = a

theorem Binds.unique {xs : List (Span α)} {i : Int} {a b : α}
    (sorted : xs.Pairwise Span.apart) (first : Binds xs i a) (second : Binds xs i b) : a = b := by
  induction xs with
  | nil => obtain ⟨_, h, _⟩ := first; contradiction
  | cons x xs ih =>
    obtain ⟨sep, rest⟩ := List.pairwise_cons.mp sorted
    obtain ⟨u, hu, ui, ua⟩ := first
    obtain ⟨v, hv, vi, vb⟩ := second
    rcases List.mem_cons.mp hu with rfl | tailU
    · rcases List.mem_cons.mp hv with rfl | tailV
      · exact ua.symm.trans vb
      · exact False.elim (apart_excludes (sep _ tailV) ui vi)
    · rcases List.mem_cons.mp hv with rfl | tailV
      · exact False.elim (apart_excludes (sep _ tailU) vi ui)
      · exact ih rest ⟨u,tailU,ui,ua⟩ ⟨v,tailV,vi,vb⟩

def Span.map (f : α → β) (x : Span α) : Span β := ⟨x.lo, x.hi, f x.payload⟩

/-- The part of a span under a cut, and the part from a cut on. -/
def Span.below (i : Int) (x : Span α) : Option (Span α) :=
  if x.lo < min x.hi i then some ⟨x.lo, min x.hi i, x.payload⟩ else none

def Span.above (j : Int) (x : Span α) : Option (Span α) :=
  if max x.lo j < x.hi then some ⟨max x.lo j, x.hi, x.payload⟩ else none

/-- What a presentation keeps outside the range from i to j. -/
def carve (i j : Int) (xs : List (Span α)) : List (Span α) :=
  xs.filterMap (Span.below i) ++ xs.filterMap (Span.above j)

theorem below_part {i : Int} {x y : Span α} (cut : x.below i = some y) :
    y.payload = x.payload ∧ y.lo < y.hi ∧ y.hi ≤ i ∧ x.lo ≤ y.lo ∧ y.hi ≤ x.hi := by
  unfold Span.below at cut
  split at cut
  next proper =>
    rw [← Option.some.inj cut]
    exact ⟨rfl, proper, Int.min_le_right _ _, Int.le_refl _, Int.min_le_left _ _⟩
  next => contradiction

theorem above_part {j : Int} {x y : Span α} (cut : x.above j = some y) :
    y.payload = x.payload ∧ y.lo < y.hi ∧ j ≤ y.lo ∧ x.lo ≤ y.lo ∧ y.hi ≤ x.hi := by
  unfold Span.above at cut
  split at cut
  next proper =>
    rw [← Option.some.inj cut]
    exact ⟨rfl, proper, Int.le_max_right _ _, Int.le_max_left _ _, Int.le_refl _⟩
  next => contradiction

theorem carve_part {i j : Int} {xs : List (Span α)} {y : Span α} (mem : y ∈ carve i j xs) :
    ∃ x ∈ xs, y.payload = x.payload ∧ y.lo < y.hi ∧ (y.hi ≤ i ∨ j ≤ y.lo) := by
  rcases List.mem_append.mp mem with low | high
  · obtain ⟨x, hx, cut⟩ := List.mem_filterMap.mp low
    obtain ⟨same, proper, under, _⟩ := below_part cut
    exact ⟨x, hx, same, proper, Or.inl under⟩
  · obtain ⟨x, hx, cut⟩ := List.mem_filterMap.mp high
    obtain ⟨same, proper, over, _⟩ := above_part cut
    exact ⟨x, hx, same, proper, Or.inr over⟩

theorem carve_apart {i j : Int} {xs : List (Span α)} (order : i ≤ j)
    (sep : xs.Pairwise Span.apart) : (carve i j xs).Pairwise Span.apart := by
  refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
  · refine sep.filterMap _ ?_
    intro a b ab c ca d db
    obtain ⟨_, _, _, alo, ahi⟩ := below_part ca
    obtain ⟨_, _, _, blo, bhi⟩ := below_part db
    rcases ab with h | h
    · exact Or.inl (Int.le_trans ahi (Int.le_trans h blo))
    · exact Or.inr (Int.le_trans bhi (Int.le_trans h alo))
  · refine sep.filterMap _ ?_
    intro a b ab c ca d db
    obtain ⟨_, _, _, alo, ahi⟩ := above_part ca
    obtain ⟨_, _, _, blo, bhi⟩ := above_part db
    rcases ab with h | h
    · exact Or.inl (Int.le_trans ahi (Int.le_trans h blo))
    · exact Or.inr (Int.le_trans bhi (Int.le_trans h alo))
  · intro a low b high
    obtain ⟨_, _, ca⟩ := List.mem_filterMap.mp low
    obtain ⟨_, _, cb⟩ := List.mem_filterMap.mp high
    exact Or.inl (Int.le_trans (below_part ca).2.2.1 (Int.le_trans order (above_part cb).2.2.1))

theorem filterMap_map {γ δ : Type} (m : γ → δ) (g : γ → Option γ) (k : δ → Option δ)
    (same : ∀ x, k (m x) = (g x).map m) (xs : List γ) :
    (xs.map m).filterMap k = (xs.filterMap g).map m := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, same]
    cases g x with
    | none => exact ih
    | some y => rw [Option.map_some, List.map_cons, ih]

theorem carve_map (f : α → β) (i j : Int) (xs : List (Span α)) :
    carve i j (xs.map (Span.map f)) = (carve i j xs).map (Span.map f) := by
  unfold carve
  rw [List.map_append, filterMap_map (Span.map f) (Span.below i) (Span.below i),
    filterMap_map (Span.map f) (Span.above j) (Span.above j)]
  · intro x
    unfold Span.above Span.map
    split <;> rfl
  · intro x
    unfold Span.below Span.map
    split <;> rfl

/-- A written pair of a map: its two Int bounds and the pattern of its value. -/
abbrev Segment := Span Pat

def materialize (f : Pat → α) (xs : List Segment) := xs.map (Span.map f)

theorem materialize_sep (f : Pat → α) (xs : List Segment) :
    (materialize f xs).Pairwise Span.apart ↔ xs.Pairwise Span.apart :=
  List.pairwise_map

theorem materialize_carve (f : Pat → α) (i j : Int) (xs : List Segment) :
    materialize f (carve i j xs) = carve i j (materialize f xs) :=
  (carve_map f i j xs).symm

theorem materialize_insert (f : Pat → α) (i j : Int) (xs : List Segment) (v : Pat) :
    materialize f (carve i j xs ++ [⟨i,j,v⟩]) = carve i j (materialize f xs) ++ [⟨i,j,f v⟩] := by
  rw [materialize, materialize, List.map_append, carve_map]
  rfl

def search (xs : List Segment) (i : Int) : Option Segment :=
  xs.find? (fun x => decide (x.holds i))

theorem held {xs : List Segment} {i : Int} {x : Segment} (f : Pat → α) (mem : x ∈ xs)
    (inside : x.holds i) : Binds (materialize f xs) i (f x.payload) :=
  ⟨x.map f, List.mem_map.mpr ⟨x, mem, rfl⟩, inside, rfl⟩

theorem found {xs : List Segment} {i : Int} {x : Segment}
    (ok : search xs i = some x) : x ∈ xs ∧ x.holds i := by
  unfold search at ok
  have matched := List.find?_some ok
  exact ⟨List.mem_of_find?_eq_some ok, of_decide_eq_true matched⟩

theorem hit {xs : List Segment} {i : Int} {x : Segment} (f : Pat → α)
    (ok : search xs i = some x) :
    x ∈ xs ∧ Binds (materialize f xs) i (f x.payload) :=
  ⟨(found ok).1, held f (found ok).1 (found ok).2⟩

theorem miss {xs : List Segment} {i : Int} (f : Pat → α)
    (absent : search xs i = none) : ¬ ∃ a, Binds (materialize f xs) i a := by
  rintro ⟨_, y, hy, yi, _⟩
  obtain ⟨x, mem, rfl⟩ := List.mem_map.mp hy
  unfold search at absent
  exact (List.find?_eq_none.mp absent x mem) (decide_eq_true yi)

theorem present {xs : List Segment} {i : Int} (f : Pat → α) :
    (search xs i).isSome = true ↔ ∃ a, Binds (materialize f xs) i a := by
  cases ok : search xs i with
  | none => exact ⟨fun h => by contradiction, fun h => False.elim (miss f ok h)⟩
  | some x => exact ⟨fun _ => ⟨_, (hit f ok).2⟩, fun _ => rfl⟩

end KoreLean.Builtin.RangeMap
