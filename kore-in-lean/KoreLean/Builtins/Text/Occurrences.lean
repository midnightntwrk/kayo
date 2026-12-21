import KoreLean.Builtins.Text.Substring

/-! Backward search, character search, counting and replacement at the
    decided readings of t175, t176, t186, t245, t494 and t733.
    A reading other than the decided one leaves the graph without a result,
    and the host declines. -/

namespace KoreLean.Builtin.Text

open Literal (Profile)

/-- The least position in `[lo, hi)` satisfying `P`. -/
def Least (P : Nat → Prop) (lo hi : Nat) : Option Nat → Prop
  | none => ∀ j, lo ≤ j → j < hi → ¬ P j
  | some k => lo ≤ k ∧ k < hi ∧ P k ∧ ∀ j, lo ≤ j → j < k → ¬ P j

/-- The greatest position at or before `bound` satisfying `P`. -/
def Greatest (P : Nat → Prop) (bound : Nat) : Option Nat → Prop
  | none => ∀ j, j ≤ bound → ¬ P j
  | some k => k ≤ bound ∧ P k ∧ ∀ j, k < j → j ≤ bound → ¬ P j

def least (P : Nat → Prop) [DecidablePred P] (lo : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 => if P lo then some lo else least P (lo+1) n

def greatest (P : Nat → Prop) [DecidablePred P] : Nat → Option Nat
  | 0 => if P 0 then some 0 else none
  | b+1 => if P (b+1) then some (b+1) else greatest P b

theorem least_sound (P : Nat → Prop) [DecidablePred P] (lo hi : Nat) :
    Least P lo hi (least P lo (hi - lo)) := by
  generalize size : hi - lo = n
  induction n generalizing lo with
  | zero =>
    rw [least]
    exact fun j ge lt => by omega
  | succ n ih =>
    rw [least]
    split
    next hit => exact ⟨Nat.le_refl _, by omega, hit, fun j ge lt => by omega⟩
    next miss =>
      have rest := ih (lo+1) (by omega)
      cases found : least P (lo+1) n with
      | none =>
        rw [found] at rest
        exact fun j ge lt => if eq : j = lo then eq ▸ miss else rest j (by omega) lt
      | some k =>
        rw [found] at rest
        exact ⟨Nat.le_of_succ_le rest.1, rest.2.1, rest.2.2.1, fun j ge lt =>
          if eq : j = lo then eq ▸ miss else rest.2.2.2 j (by omega) lt⟩

theorem greatest_sound (P : Nat → Prop) [DecidablePred P] (b : Nat) :
    Greatest P b (greatest P b) := by
  induction b with
  | zero =>
    rw [greatest]
    split
    next hit => exact ⟨Nat.le_refl _, hit, fun j gt le => by omega⟩
    next miss => exact fun j le => (Nat.le_zero.mp le) ▸ miss
  | succ b ih =>
    rw [greatest]
    split
    next hit => exact ⟨Nat.le_refl _, hit, fun j gt le => by omega⟩
    next miss =>
      cases found : greatest P b with
      | none =>
        rw [found] at ih
        exact fun j le => if eq : j = b+1 then eq ▸ miss else ih j (by omega)
      | some k =>
        rw [found] at ih
        exact ⟨Nat.le_succ_of_le ih.1, ih.2.1, fun j gt le =>
          if eq : j = b+1 then eq ▸ miss else ih.2.2 j gt (by omega)⟩

/-- Absence is the index -1 of the search hooks. -/
def index : Option Nat → Int
  | none => -1
  | some k => Int.ofNat k

instance (xs t : List Char) : DecidablePred (Occurs xs t) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The character at a position is one of a set of characters. -/
def Among (xs set : List Char) (i : Nat) : Prop := ∃ c, c ∈ set ∧ xs[i]? = some c

instance (xs set : List Char) : DecidablePred (Among xs set) :=
  fun _ => inferInstanceAs (Decidable (∃ c, c ∈ set ∧ _))

/-- Occurrences are taken leftmost first and never overlap (t733, t785).
    `gaps` holds the text before each occurrence, `rest` the text after the last. -/
inductive Cuts (t : List Char) : List Char → List (List Char) → List Char → Prop
  | done {xs} : First xs t none → Cuts t xs [] xs
  | step {xs k gaps rest} : First xs t (some k) →
    Cuts t (xs.drop (k + t.length)) gaps rest → Cuts t xs (xs.take k :: gaps) rest

def cuts (t : List Char) : Nat → List Char → List (List Char) × List Char
  | 0, xs => ([], xs)
  | fuel+1, xs =>
    match scan t xs with
    | none => ([], xs)
    | some k =>
      let tail := cuts t fuel (xs.drop (k + t.length))
      (xs.take k :: tail.1, tail.2)

theorem cuts_sound {t : List Char} (nonempty : t ≠ []) (fuel : Nat) (xs : List Char)
    (enough : xs.length < fuel) : Cuts t xs (cuts t fuel xs).1 (cuts t fuel xs).2 := by
  induction fuel generalizing xs with
  | zero => omega
  | succ fuel ih =>
    rw [cuts]
    have first := scan_sound xs t
    cases found : scan t xs with
    | none =>
      rw [found] at first
      exact .done first
    | some k =>
      rw [found] at first
      have fits := first.1.2.length_le
      have inside := first.1.1
      have pos : 0 < t.length := List.length_pos_iff.mpr nonempty
      rw [List.length_drop] at fits
      exact .step first (ih _ (by rw [List.length_drop]; omega))

/-- The first `n` occurrences give way to `r`, the later ones stay. -/
def spliced (r t : List Char) (n : Nat) (gaps : List (List Char)) (rest : List Char) :
    List Char :=
  (gaps.take n).flatMap (· ++ r) ++ (gaps.drop n).flatMap (· ++ t) ++ rest

/-- t186 at the description: the empty needle occurs at each index up to
    the length, and `r` goes before each of the first `n` of these. -/
def before (r : List Char) (n : Nat) (xs : List Char) : List Char :=
  (xs.take n).flatMap (r ++ [·]) ++ (if xs.length < n then r else []) ++ xs.drop n

/-- The most characters a replacement may write. -/
def maxOutput : Nat := 16777216

/-- A bound on the text after `count` replacements by `r`, read from
    lengths alone. An answer above the limit is declined before it is built. -/
def roomy (xs r : List Char) (count : Nat) : Bool :=
  decide (xs.length + count * r.length ≤ maxOutput)

def direction : Point := ⟨"rfind-direction","kk:t245-rfind-direction"⟩
def atLength : Point := ⟨"search-at-length","kk:t245-rfind-direction"⟩
def belowZero : Point := ⟨"rfind-below-zero","kk:t494-rfind-out-of-range"⟩
def negativeCount : Point := ⟨"replace-negative-count","kk:t175-replace-negative-count"⟩
def emptyCount : Point := ⟨"count-empty-needle","kk:t176-count-empty-needle"⟩
def emptyReplace : Point := ⟨"replace-empty-needle","kk:t186-replace-empty-needle"⟩
def overlapping : Point :=
  ⟨"string-count-overlapping-occurrences","kk:t733-string-count-overlap"⟩

/-- t245 and t494. The answer is the last occurrence starting at or before
    the bound, and the empty needle also occurs at the length. -/
def Rfind (choice : Choice) (xs t : List Char) (i out : Int) : Prop :=
  if i < 0 then choice belowZero.key = "bound-at-or-before" ∧ out = -1
  else choice direction.key = "at-or-before" ∧
    (t = [] → choice atLength.key = "occurs-at-length") ∧
    ∃ r, Greatest (Occurs xs t) (min i.toNat xs.length) r ∧ out = index r

/-- An empty set has no member, at any bound. -/
def RfindChar (choice : Choice) (xs set : List Char) (i out : Int) : Prop :=
  if set = [] then out = -1
  else if i < 0 then choice belowZero.key = "bound-at-or-before" ∧ out = -1
  else choice direction.key = "at-or-before" ∧
    ∃ r, Greatest (Among xs set) (min i.toNat (xs.length - 1)) r ∧ out = index r

/-- A negative start admits every position (t184), a start at or past the length none. -/
def FindChar (xs set : List Char) (i out : Int) : Prop :=
  ∃ r, Least (Among xs set) i.toNat xs.length r ∧ out = index r

def Overlap (xs t : List Char) : Prop :=
  ∃ i j, Occurs xs t i ∧ Occurs xs t j ∧ i < j ∧ j < i + t.length

/-- A later occurrence that overlaps an earlier one starts inside it. -/
def Overlapping (xs t : List Char) : Prop :=
  ∃ i, i < xs.length + 1 ∧ (Occurs xs t i ∧ ∃ d, d < t.length ∧ (0 < d ∧ Occurs xs t (i + d)))

instance (xs t : List Char) : Decidable (Overlapping xs t) :=
  inferInstanceAs (Decidable (∃ i, i < xs.length + 1 ∧ _))

theorem Overlap.bounded {xs t : List Char} (h : Overlap xs t) : Overlapping xs t := by
  obtain ⟨i, j, first, second, lt, inside⟩ := h
  refine ⟨i, Nat.lt_succ_of_le first.1, first, j - i, by omega, by omega, ?_⟩
  rwa [show i + (j - i) = j by omega]

def Count (choice : Choice) (xs t : List Char) (out : Int) : Prop :=
  if t = [] then choice emptyCount.key = "description" ∧ out = Int.ofNat (xs.length + 1)
  else ∃ gaps rest, Cuts t xs gaps rest ∧ out = Int.ofNat gaps.length ∧
    (Overlap xs t → choice overlapping.key = "left-to-right")

def Replace (choice : Choice) (xs t r : List Char) (n : Int) : Option (List Char) → Prop
  | none => n < 0 ∧ choice negativeCount.key = "no-value"
  | some out => 0 ≤ n ∧
    if t = [] then
      (0 < n → choice emptyReplace.key = "description") ∧ out = before r n.toNat xs
    else ∃ gaps rest, Cuts t xs gaps rest ∧ out = spliced r t n.toNat gaps rest

def ReplaceAll (choice : Choice) (xs t r out : List Char) : Prop :=
  if t = [] then
    choice emptyCount.key = "description" ∧ choice emptyReplace.key = "description" ∧
      out = before r (xs.length + 1) xs
  else ∃ gaps rest, Cuts t xs gaps rest ∧ out = spliced r t gaps.length gaps rest

def ReplaceFirst (choice : Choice) (xs t r out : List Char) : Prop :=
  if t = [] then (xs = [] → choice atLength.key = "occurs-at-length") ∧ out = r ++ xs
  else ∃ gaps rest, Cuts t xs gaps rest ∧ out = spliced r t 1 gaps rest

abbrev triple : Profile := .cons strings pair
abbrev counted : Profile := .cons strings (.cons strings (.cons strings num))

def rfindRule : Rule searching integers :=
  ⟨"STRING.rfind", fun choice a out =>
    ∃ i, Rfind choice a.1.toList a.2.1.toList a.2.2.1 i ∧ out = some i⟩

def rfindCharRule : Rule searching integers :=
  ⟨"STRING.rfindChar", fun choice a out =>
    ∃ i, RfindChar choice a.1.toList a.2.1.toList a.2.2.1 i ∧ out = some i⟩

def findCharRule : Rule searching integers :=
  ⟨"STRING.findChar", fun _ a out =>
    ∃ i, FindChar a.1.toList a.2.1.toList a.2.2.1 i ∧ out = some i⟩

def countRule : Rule pair integers :=
  ⟨"STRING.countAllOccurrences", fun choice a out =>
    ∃ i, Count choice a.1.toList a.2.1.toList i ∧ out = some i⟩

def replaceRule : Rule counted strings :=
  ⟨"STRING.replace", fun choice a out =>
    Replace choice a.1.toList a.2.1.toList a.2.2.1.toList a.2.2.2.1 (out.map String.toList)⟩

def replaceAllRule : Rule triple strings :=
  ⟨"STRING.replaceAll", fun choice a out =>
    ∃ s : String, ReplaceAll choice a.1.toList a.2.1.toList a.2.2.1.toList s.toList ∧
      out = some s⟩

def replaceFirstRule : Rule triple strings :=
  ⟨"STRING.replaceFirst", fun choice a out =>
    ∃ s : String, ReplaceFirst choice a.1.toList a.2.1.toList a.2.2.1.toList s.toList ∧
      out = some s⟩

def rfindAnswer (rs : Readings) (a : searching.Args) : rfindRule.Answer rs a :=
  if neg : a.2.2.1 < 0 then
    if sel : (belowZero.key,"bound-at-or-before") ∈ rs then
      some ⟨some (-1), fun _ ext => ⟨-1, by
        unfold Rfind
        rw [ite_eq_left neg]
        exact ⟨ext _ _ sel, rfl⟩, rfl⟩⟩
    else none
  else if sel : (direction.key,"at-or-before") ∈ rs ∧
      ((atLength.key,"occurs-at-length") ∈ rs ∨ a.2.1.toList ≠ []) then
    some ⟨some (index (greatest (Occurs a.1.toList a.2.1.toList)
      (min a.2.2.1.toNat a.1.toList.length))), fun _ ext => ⟨_, by
        unfold Rfind
        rw [ite_eq_right neg]
        exact ⟨ext _ _ sel.1, fun empty => sel.2.elim (ext _ _) (fun some => absurd empty some),
          _, greatest_sound _ _, rfl⟩, rfl⟩⟩
  else none

def rfindCharAnswer (rs : Readings) (a : searching.Args) : rfindCharRule.Answer rs a :=
  if empty : a.2.1.toList = [] then
    some ⟨some (-1), fun _ _ => ⟨-1, by unfold RfindChar; rw [ite_eq_left empty], rfl⟩⟩
  else if neg : a.2.2.1 < 0 then
    if sel : (belowZero.key,"bound-at-or-before") ∈ rs then
      some ⟨some (-1), fun _ ext => ⟨-1, by
        unfold RfindChar
        rw [ite_eq_right empty, ite_eq_left neg]
        exact ⟨ext _ _ sel, rfl⟩, rfl⟩⟩
    else none
  else if sel : (direction.key,"at-or-before") ∈ rs then
    some ⟨some (index (greatest (Among a.1.toList a.2.1.toList)
      (min a.2.2.1.toNat (a.1.toList.length - 1)))), fun _ ext => ⟨_, by
        unfold RfindChar
        rw [ite_eq_right empty, ite_eq_right neg]
        exact ⟨ext _ _ sel, _, greatest_sound _ _, rfl⟩, rfl⟩⟩
  else none

def findCharAnswer (rs : Readings) (a : searching.Args) : findCharRule.Answer rs a :=
  some ⟨some (index (least (Among a.1.toList a.2.1.toList) a.2.2.1.toNat
    (a.1.toList.length - a.2.2.1.toNat))), fun _ _ => ⟨_, ⟨_, least_sound _ _ _, rfl⟩, rfl⟩⟩

def countAnswer (rs : Readings) (a : pair.Args) : countRule.Answer rs a :=
  if empty : a.2.1.toList = [] then
    if sel : (emptyCount.key,"description") ∈ rs then
      some ⟨some (Int.ofNat (a.1.toList.length + 1)), fun _ ext => ⟨_, by
        unfold Count
        rw [ite_eq_left empty]
        exact ⟨ext _ _ sel, rfl⟩, rfl⟩⟩
    else none
  else if sel : (overlapping.key,"left-to-right") ∈ rs ∨
      ¬ Overlapping a.1.toList a.2.1.toList then
    let found := cuts a.2.1.toList (a.1.toList.length + 1) a.1.toList
    some ⟨some (Int.ofNat found.1.length), fun _ ext => ⟨_, by
      unfold Count
      rw [ite_eq_right empty]
      exact ⟨_, _, cuts_sound empty _ _ (Nat.lt_succ_self _), rfl,
        fun over => sel.elim (ext _ _) (fun none => absurd over.bounded none)⟩, rfl⟩⟩
  else none

def replaceAnswer (rs : Readings) (a : counted.Args) : replaceRule.Answer rs a :=
  let xs := a.1.toList
  let t := a.2.1.toList
  let r := a.2.2.1.toList
  let n : Int := a.2.2.2.1
  if neg : n < 0 then
    if sel : (negativeCount.key,"no-value") ∈ rs then
      some ⟨none, fun _ ext => ⟨neg, ext _ _ sel⟩⟩
    else none
  else if empty : t = [] then
    if sel : n = 0 ∨ (emptyReplace.key,"description") ∈ rs then
      if roomy xs r (min n.toNat (xs.length + 1)) then
        some ⟨some (String.ofList (before r n.toNat xs)), fun _ ext => by
          change Replace _ xs t r n (some (String.ofList (before r n.toNat xs)).toList)
          rw [String.toList_ofList]
          refine ⟨Int.not_lt.mp neg, ?_⟩
          rw [ite_eq_left empty]
          exact ⟨fun pos => sel.elim (fun zero => by omega) (ext _ _), rfl⟩⟩
      else none
    else none
  else
    let found := cuts t (xs.length + 1) xs
    if roomy xs r (min n.toNat found.1.length) then
      some ⟨some (String.ofList (spliced r t n.toNat found.1 found.2)), fun _ _ => by
        change Replace _ xs t r n
          (some (String.ofList (spliced r t n.toNat found.1 found.2)).toList)
        rw [String.toList_ofList]
        refine ⟨Int.not_lt.mp neg, ?_⟩
        rw [ite_eq_right empty]
        exact ⟨_, _, cuts_sound empty _ _ (Nat.lt_succ_self _), rfl⟩⟩
    else none

def replaceAllAnswer (rs : Readings) (a : triple.Args) : replaceAllRule.Answer rs a :=
  let xs := a.1.toList
  let t := a.2.1.toList
  let r := a.2.2.1.toList
  if empty : t = [] then
    if sel : (emptyCount.key,"description") ∈ rs ∧ (emptyReplace.key,"description") ∈ rs then
      if roomy xs r (xs.length + 1) then
        some ⟨some (String.ofList (before r (xs.length + 1) xs)), fun _ ext => ⟨_, by
          rw [String.toList_ofList]
          unfold ReplaceAll
          rw [ite_eq_left empty]
          exact ⟨ext _ _ sel.1, ext _ _ sel.2, rfl⟩, rfl⟩⟩
      else none
    else none
  else
    let found := cuts t (xs.length + 1) xs
    if roomy xs r found.1.length then
      some ⟨some (String.ofList (spliced r t found.1.length found.1 found.2)), fun _ _ => ⟨_, by
        rw [String.toList_ofList]
        unfold ReplaceAll
        rw [ite_eq_right empty]
        exact ⟨_, _, cuts_sound empty _ _ (Nat.lt_succ_self _), rfl⟩, rfl⟩⟩
    else none

def replaceFirstAnswer (rs : Readings) (a : triple.Args) : replaceFirstRule.Answer rs a :=
  let xs := a.1.toList
  let t := a.2.1.toList
  let r := a.2.2.1.toList
  if empty : t = [] then
    if sel : xs ≠ [] ∨ (atLength.key,"occurs-at-length") ∈ rs then
      if roomy xs r 1 then
        some ⟨some (String.ofList (r ++ xs)), fun _ ext => ⟨_, by
          rw [String.toList_ofList]
          unfold ReplaceFirst
          rw [ite_eq_left empty]
          exact ⟨fun none => sel.elim (fun some => absurd none some) (ext _ _), rfl⟩, rfl⟩⟩
      else none
    else none
  else
    let found := cuts t (xs.length + 1) xs
    if roomy xs r 1 then
      some ⟨some (String.ofList (spliced r t 1 found.1 found.2)), fun _ _ => ⟨_, by
        rw [String.toList_ofList]
        unfold ReplaceFirst
        rw [ite_eq_right empty]
        exact ⟨_, _, cuts_sound empty _ _ (Nat.lt_succ_self _), rfl⟩, rfl⟩⟩
    else none

end KoreLean.Builtin.Text
