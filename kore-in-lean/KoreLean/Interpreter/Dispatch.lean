import KoreLean.Syntax
import Std.Data.HashMap.Lemmas

namespace KoreLean.Exec.Dispatch

inductive Key where
  | dv (text : String)
  | lit (text : String)
  | app (name : String)
  | other
  deriving DecidableEq, Hashable

def subject : List Pat → Key
  | .dv _ t :: _ => .dv t
  | .lit t :: _ => .lit t
  | .app h _ :: _ => .app h.name
  | _ => .other

/-- Binary patterns can preview a list element as a concatenation.
    An injection preview preserves the name, but may change its sorts. -/
def pattern : Pat → Option Key
  | .dv _ t => some (.dv t)
  | .lit t => some (.lit t)
  | .app _ [_,_] => none
  | .app h _ => some (.app h.name)
  | _ => none

def membership (x : Var) : Pat → Option Key
  | .bin .conj _ a b => membership x a <|> membership x b
  | .cmp .mem _ _ (.var y) p => if x == y then pattern p else none
  | _ => none

def discriminator (args : List Pat) (premise : Option Pat) : Option Key :=
  match args with
  | .var x :: _ => premise.bind (membership x)
  | p :: _ => pattern p
  | [] => none

variable {α : Type}

/-- Reverse ordinals count the remaining visits after this candidate. -/
abbrev Visit (α : Type) := Nat × α

structure Buckets (α : Type) where
  length : Nat := 0
  table : Std.HashMap Key (List (Visit α)) := {}
  fallback : List (Visit α) := []

def Buckets.bucket (b : Buckets α) (k : Key) := b.table[k]?.getD []

def Buckets.select (b : Buckets α) (k : Key) :=
  (b.bucket k).merge b.fallback fun x y => x.1 > y.1

def insert (tag : α → Option Key) (x : α) (b : Buckets α) : Buckets α :=
  let v := (b.length,x)
  match tag x with
  | none => { b with length := b.length + 1, fallback := v :: b.fallback }
  | some k => { b with length := b.length + 1, table := b.table.insert k (v :: b.bucket k) }

def build (tag : α → Option Key) (xs : List α) : Buckets α := xs.foldr (insert tag) {}

def visits (tag : α → Option Key) (k : Key) : List α → List (Visit α)
  | [] => []
  | x :: xs => if (tag x).all (· == k) then (xs.length,x) :: visits tag k xs else visits tag k xs

theorem length_build (tag : α → Option Key) (xs : List α) :
    (build tag xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (insert tag x (build tag xs)).length = _
    cases h : tag x <;> simp [insert, h, ih]

private theorem bounds (tag : α → Option Key) (xs : List α) (k : Key) :
    (∀ v ∈ (build tag xs).bucket k, v.1 < xs.length) ∧
    (∀ v ∈ (build tag xs).fallback, v.1 < xs.length) := by
  induction xs with
  | nil => simp [Buckets.bucket, build]
  | cons x xs ih =>
    change (∀ v ∈ (insert tag x (build tag xs)).bucket k, _) ∧
      (∀ v ∈ (insert tag x (build tag xs)).fallback, _)
    have a := fun n x hv => Nat.lt_succ_of_lt (ih.1 (n,x) hv)
    have b := fun n x hv => Nat.lt_succ_of_lt (ih.2 (n,x) hv)
    unfold Buckets.bucket at *
    cases h : tag x with
    | none => simp [insert, h, length_build]; exact ⟨a,b⟩
    | some j =>
      by_cases e : j = k
      · subst j
        simp [insert, h, Buckets.bucket, length_build]; exact ⟨a,b⟩
      · simp [insert, h, Std.HashMap.getElem?_insert, e]; exact ⟨a,b⟩

theorem select_build (tag : α → Option Key) (xs : List α) (k : Key) :
    (build tag xs).select k = visits tag k xs := by
  induction xs with
  | nil => simp [Buckets.select, build, Buckets.bucket, visits]
  | cons x xs ih =>
    change (insert tag x (build tag xs)).select k = _
    rw [visits, ← ih]
    have bd := bounds tag xs k
    cases h : tag x with
    | none =>
      simp only [Buckets.select, insert, h, length_build, Option.all_none, ↓reduceIte]
      change ((build tag xs).bucket k).merge _ _ = _
      cases he : (build tag xs).bucket k with
      | nil => simp
      | cons y ys =>
        have lt := bd.1 y (by simp [he])
        simp [Nat.not_lt_of_ge (Nat.le_of_lt lt)]
    | some j =>
      by_cases e : j = k
      · subst j
        simp [Buckets.select, insert, h, Buckets.bucket, length_build]
        cases he : (build tag xs).fallback with
        | nil => simp
        | cons y ys =>
          have lt := bd.2 y (by simp [he])
          simp [lt]
      · simp [Buckets.select, insert, h, Buckets.bucket, Std.HashMap.getElem?_insert, e]

end KoreLean.Exec.Dispatch
