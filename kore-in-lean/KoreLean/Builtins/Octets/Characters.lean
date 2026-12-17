import KoreLean.Builtins.Text

namespace KoreLean.Builtin.Octets

/-- t461 pairs the elements by code point. In particular, encoding
    a character above U+00FF is a silent point of a total function. -/
def Correspond (bs : ByteArray) (s : String) : Prop :=
  s.toList.map Char.toNat = (Bytes.contents bs).map UInt8.toNat

theorem correspond_encode (bs : ByteArray) : Correspond bs (Bytes.encode bs) := by
  unfold Correspond Bytes.encode Bytes.contents
  rw [String.toList_ofList,List.map_map]
  exact List.map_congr_left (fun b _ => Bytes.code b)

def byteString : Text.Rule Bytes.unary strings :=
  ⟨"BYTES.bytes2string", fun _ a result => ∃ s, result = some s ∧ Correspond a.1 s⟩

def stringBytes : Text.Rule Text.str Bytes.domain :=
  ⟨"BYTES.string2bytes", fun _ a result => ∃ bs, result = some bs ∧ Correspond bs a.1⟩

def byteStringAnswer (rs : Readings) (a : Bytes.unary.Args) : byteString.Answer rs a :=
  some ⟨some (Bytes.encode a.1), fun _ _ => ⟨_,rfl,correspond_encode _⟩⟩

def stringBytesAnswer (rs : Readings) (a : Text.str.Args) : stringBytes.Answer rs a :=
  match ok : Bytes.decode a.1 with
  | none => none
  | some bs => some ⟨some bs, fun _ _ => ⟨bs,rfl,by
      rw [← Bytes.decode_iff.mp ok]
      exact correspond_encode bs⟩⟩

/-- t477 gives two hex digits per byte, high first, without stating
    the case of any letter. Only output independent of case is emitted. -/
def numeric (b : UInt8) : Bool := decide (b.toNat / 16 < 10 ∧ b.toNat % 16 < 10)

def digits (b : UInt8) : List Char :=
  [Char.ofNat (48 + b.toNat / 16),Char.ofNat (48 + b.toNat % 16)]

def hex : Text.Rule Bytes.unary strings :=
  ⟨"BYTES.bytes2hex", fun _ a result =>
    let xs := Bytes.contents a.1
    (∀ b ∈ xs, b.toNat / 16 < 10 ∧ b.toNat % 16 < 10) ∧
    ∃ s : String, result = some s ∧ s.toList = xs.flatMap digits⟩

def hexAnswer (rs : Readings) (a : Bytes.unary.Args) : hex.Answer rs a :=
  let xs := Bytes.contents a.1
  if valid : xs.all numeric = true then
    some ⟨some (String.ofList (xs.flatMap digits)), fun _ _ =>
      ⟨fun b hb => of_decide_eq_true (List.all_eq_true.mp valid b hb),_,rfl,String.toList_ofList⟩⟩
  else none

end KoreLean.Builtin.Octets
