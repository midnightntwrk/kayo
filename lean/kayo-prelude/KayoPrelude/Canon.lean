module

public import KayoPrelude.Effects

@[expose] public section
namespace KayoSpec

def kayoCanonHexDigit (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | 9 => '9'
  | 10 => 'a' | 11 => 'b' | 12 => 'c' | 13 => 'd' | 14 => 'e'
  | _ => 'f'

def kayoEscapeStr (s : String) : String :=
  String.ofList <| s.toList.foldr (fun c acc =>
    let n := c.toNat
    if c == '\\' then '\\' :: '\\' :: acc
    else if c == '"' then '\\' :: '"' :: acc
    else if c == '\n' then '\\' :: 'n' :: acc
    else if c == '\r' then '\\' :: 'r' :: acc
    else if c == '\t' then '\\' :: 't' :: acc
    else if n == 0 then '\\' :: '0' :: acc
    else if n < 32 || n == 127 then
      '\\' :: 'x' :: kayoCanonHexDigit (n / 16) :: kayoCanonHexDigit (n % 16) :: acc
    else c :: acc) []

class KayoCanon (α : Type) where
  kCanon : α → String

structure KayoCanon.Builder where
  write : String → String
  write_eq : ∀ acc, write acc = acc ++ write ""

def kayoChunk (s : String) : KayoCanon.Builder :=
  ⟨(· ++ s), by intro acc; rw [String.empty_append]⟩

namespace KayoCanon.Builder

def render (b : Builder) : String := b.write ""

instance : Append Builder where
  append a b := ⟨fun acc => b.write (a.write acc), by
    intro acc
    rw [b.write_eq (a.write acc), a.write_eq acc, b.write_eq (a.write ""), String.append_assoc]⟩

theorem render_chunk (s : String) : (kayoChunk s).render = s := String.empty_append

theorem render_append (a b : Builder) : (a ++ b).render = a.render ++ b.render :=
  b.write_eq (a.write "")

def cons (head : Builder) (last : Bool) (tail : Builder) : Builder :=
  if last then head else head ++ kayoChunk ", " ++ tail

theorem render_cons (head tail : Builder) (xs : List String)
    (h : tail.render = String.intercalate ", " xs) :
    (cons head xs.isEmpty tail).render = String.intercalate ", " (head.render :: xs) := by
  cases xs with
  | nil => exact String.intercalate_singleton.symm
  | cons x xs =>
    simp only [cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, render_append,
      render_chunk, h, String.intercalate_cons_cons]

end KayoCanon.Builder

theorem kayoCompareAnd (x y : Ordering) :
    ((match x with | .eq => y | o => o) == Ordering.eq) = ((x == .eq) && (y == .eq)) := by
  cases x <;> rfl

instance : KayoCanon Unit where
  kCanon _ := "unit"

instance : KayoCanon Bool where
  kCanon b := if b then "bool(true)" else "bool(false)"

instance : KayoCanon UInt8 where
  kCanon n := s!"int({n.toNat})"

instance : KayoCanon UInt16 where
  kCanon n := s!"int({n.toNat})"

instance : KayoCanon UInt32 where
  kCanon n := s!"int({n.toNat})"

instance : KayoCanon UInt64 where
  kCanon n := s!"int({n.toNat})"

instance : KayoCanon Int64 where
  kCanon n := s!"int({n.toInt})"

instance : KayoCanon Nat where
  kCanon n := s!"int({n})"

instance : KayoCanon Int where
  kCanon n := s!"int({n})"

instance : KayoCanon String where
  kCanon s := s!"str(\"{kayoEscapeStr s}\")"

instance {α : Type} [KayoCanon α] : KayoCanon (Option α) where
  kCanon
    | .some v => s!"some({KayoCanon.kCanon v})"
    | .none => "none"

instance {ε α : Type} [KayoCanon ε] [KayoCanon α] : KayoCanon (Except ε α) where
  kCanon
    | .ok v => s!"ok({KayoCanon.kCanon v})"
    | .error e => s!"err({KayoCanon.kCanon e})"

instance {α β : Type} [KayoCanon α] [KayoCanon β] : KayoCanon (α × β) where
  kCanon p := s!"tuple({KayoCanon.kCanon p.1}, {KayoCanon.kCanon p.2})"

instance {α : Type} [KayoCanon α] : KayoCanon (List α) where
  kCanon xs := s!"list([{String.intercalate ", " (xs.map KayoCanon.kCanon)}])"

def kayoFormatRes {α : Type} [KayoCanon α] : KayoRes α → String
  | .ok v => s!"finished:{KayoCanon.kCanon v}"
  | .refused c => s!"refused:{c}"

class KayoMeasure (α : Type) where
  kMeasure : α → Int

instance : KayoMeasure UInt8 where kMeasure n := Int.ofNat n.toNat
instance : KayoMeasure UInt16 where kMeasure n := Int.ofNat n.toNat
instance : KayoMeasure UInt32 where kMeasure n := Int.ofNat n.toNat
instance : KayoMeasure UInt64 where kMeasure n := Int.ofNat n.toNat
instance : KayoMeasure Int64 where kMeasure n := n.toInt
instance : KayoMeasure Nat where kMeasure n := Int.ofNat n
instance : KayoMeasure Int where kMeasure n := n
instance {α : Type} : KayoMeasure (List α) where kMeasure xs := Int.ofNat xs.length
instance {α β : Type} [KayoMeasure α] [KayoMeasure β] : KayoMeasure (α × β) where
  kMeasure p := KayoMeasure.kMeasure p.1 + KayoMeasure.kMeasure p.2

def kayoFormatOutcome {α : Type} [KayoCanon α] : Outcome α → String
  | .ok v => kayoFormatRes (.ok v)
  | .refused c => kayoFormatRes (α := α) (.refused c)
  | .timeout => "timeout"

end KayoSpec
