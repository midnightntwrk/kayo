import KoreLean.Builtins.Collections.More.Framework
import Init.Data.List.TakeDrop

namespace KoreLean.Builtin.Collections.Sequence

open More (Library emit emit_correct)

def negativeFill : Point := ⟨"list-fill-negative-length","kk:t799-list-fill-negative-length"⟩

/-- The front offset is settled by the list operations' prose.
    An offset counted from the end requires a t356 selection. -/
structure Window where
  front : Option Nat
  back : Option Nat := none
  point : Point := offRange

def makeWindow (n : Int) : Window :=
  { front := if 0 ≤ n then some n.toNat else none }

def rangeWindow (len : Nat) (first last : Int) : Window :=
  { front := if 0 ≤ first ∧ 0 ≤ last ∧ first + last ≤ Int.ofNat len
      then some first.toNat else none }

/-- t799 governs negative fill lengths precisely where neither
    off-range test in t356 applies. The other write operations have
    nonnegative lengths by construction. -/
def writeWindow (len : Nat) (i n : Int) : Window :=
  { front := if 0 ≤ i ∧ 0 ≤ n ∧ i + n ≤ Int.ofNat len then some i.toNat else none
    back := if -Int.ofNat len ≤ i ∧ i < 0 ∧ 0 ≤ n ∧ i + n ≤ 0
      then some (Int.ofNat len + i).toNat else none
    point := if 0 ≤ i ∧ i + n ≤ Int.ofNat len ∧ n < 0 then negativeFill else offRange }

def Window.allows (w : Window) (choice : Choice) : Option Nat → Prop
  | some i => w.front = some i ∨
    (w.front = none ∧ w.back = some i ∧ choice offRange.key = "from-back-update")
  | none => w.front = none ∧ choice w.point.key = "no-value"

def Window.solve (w : Window) (rs : Readings) :
    Option { pos : Option Nat // ∀ c, ExtendsReadings c rs → w.allows c pos } :=
  match front : w.front with
  | some i => some ⟨some i, fun _ _ => .inl front⟩
  | none =>
    if absent : (w.point.key,"no-value") ∈ rs then
      some ⟨none, fun _ ext => ⟨front, ext _ _ absent⟩⟩
    else
      match back : w.back with
      | none => none
      | some i =>
        if enabled : (offRange.key,"from-back-update") ∈ rs then
          some ⟨some i, fun _ ext => .inr ⟨front,back,ext _ _ enabled⟩⟩
        else none

def Seen {α : Type} (pos : Option Nat) (render : Nat → α) (z : α) : Prop :=
  match pos with
  | none => False
  | some i => render i = z

def answer (u : Runtime) (r : Roles) (w : Window) (render : Nat → Rows Pat) : Result :=
  match w.solve u.rs with
  | none => .unknown
  | some ans =>
    match ans.val with
    | none => .undefined
    | some i => emit u .list r (render i)

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M} {c : Call}

theorem answer_correct (b : Basis u choice M ρ c) {r : Roles} (g : Library u.sig M .list r)
    {w : Window} {render : Nat → Rows Pat}
    (law : ∀ pos, w.allows choice pos → ∀ z,
      M.denotes ρ (.app c.op.head c.args) z ↔
      Seen pos (fun i => g.pack (liftRows b.atoms.value (render i))) z) :
    CorrectResult M ρ c (answer u r w render) := by
  unfold answer
  cases solved : w.solve u.rs with
  | none => exact True.intro
  | some ans =>
    have valid := law ans.val (ans.property choice b.selected)
    simp only
    cases result : ans.val with
    | none =>
      rw [result] at valid
      rintro ⟨z,hz⟩
      exact (valid z).mp hz
    | some i =>
      rw [result] at valid
      exact emit_correct b g (fun _ => valid)

/-- Parse the literal against its actual domain declaration, before
    converting to an index. Never coerce a negative integer to offset 0. -/
def number (u : Runtime) (s : KSort) (text : String) (use : Int → Result) : Result :=
  if u.sig.sortOK [] s = true ∧ domainName? u.sig s = some integers.hook then
    match intToken? text with
    | some i => use i
    | none => .unknown
  else .unknown

theorem number_correct (b : Basis u choice M ρ c) {s : KSort} {text : String}
    {use : Int → Result}
    (step : domainName? u.sig s = some integers.hook →
      ∀ (ri : Representation integers M s) i, Value M ρ (.dv s text) (ri.encode i) →
      CorrectResult M ρ c (use i)) :
    CorrectResult M ρ c (number u s text use) := by
  unfold number
  split
  next ok =>
    obtain ⟨ri⟩ := b.laws.ints s ok.1 ok.2
    cases parsed : intToken? text with
    | some i => exact step ok.2 ri i ((Scalar.Spells.int parsed).denotes ri ρ)
    | none => exact True.intro
  next => exact True.intro

def rangeRows {α : Type} (xs : Rows α) (last : Int) (start : Nat) : Rows α :=
  (xs.take (xs.length - last.toNat)).drop start

def replaceRows {α : Type} (xs ys : Rows α) (start : Nat) : Rows α :=
  xs.take start ++ ys ++ xs.drop (start + ys.length)

theorem lift_range {α β : Type} (f : α → β) (xs : Rows α) (last : Int) (i : Nat) :
    liftRows f (rangeRows xs last i) = rangeRows (liftRows f xs) last i := by
  simp [rangeRows,liftRows]

theorem lift_replace {α β : Type} (f : α → β) (xs ys : Rows α) (i : Nat) :
    liftRows f (replaceRows xs ys i) = replaceRows (liftRows f xs) (liftRows f ys) i := by
  simp [replaceRows,liftRows]

theorem lift_repeat {α β : Type} (f : α → β) (n : Nat) (v : α) :
    liftRows f (List.replicate n (v,v)) = List.replicate n (f v,f v) :=
  List.map_replicate

end KoreLean.Builtin.Collections.Sequence
