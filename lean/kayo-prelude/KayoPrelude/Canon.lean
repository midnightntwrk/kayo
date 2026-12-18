module

public import KayoPrelude.Effects

@[expose] public section
namespace KayoSpec

def kayoEscapeStr (s : String) : String :=
  String.ofList <| s.toList.foldr (fun c acc =>
    match c with
    | '\\' => '\\' :: '\\' :: acc
    | '"'  => '\\' :: '"' :: acc
    | '\n' => '\\' :: 'n' :: acc
    | '\t' => '\\' :: 't' :: acc
    | '\r' => '\\' :: 'r' :: acc
    | _    => c :: acc) []

class KayoCanon (α : Type) where
  kCanon : α → String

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
