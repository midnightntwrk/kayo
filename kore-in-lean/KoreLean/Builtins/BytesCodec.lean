import KoreLean.Builtins.ScalarProof.Tokens
import Init.Data.ByteArray.Lemmas

/-! kk:t405-hook-attribute §(12) and kk:t835-bytes-end-written-form.
    KORE escapes have already been decoded by the parser. Each scalar
    value through U+00FF gives one byte, regardless of the UTF-8 length. -/

namespace KoreLean.Builtin.Bytes

def ofByte (b : UInt8) : Char := Char.ofNat b.toNat

def toByte (c : Char) : UInt8 := UInt8.ofNat c.toNat

def decode (s : String) : Option ByteArray :=
  if s.toList.all (fun c => decide (c.toNat < 256)) then
    some (s.toList.map toByte).toByteArray
  else none

def encode (bs : ByteArray) : String := String.ofList (bs.data.toList.map ofByte)

abbrev domain := bytes decode

theorem code (b : UInt8) : (ofByte b).toNat = b.toNat := by
  have valid : b.toNat.isValidChar :=
    Or.inl (Nat.lt_trans b.toNat_lt (by decide))
  unfold ofByte Char.ofNat
  rw [dite_eq_left valid] <;> rfl

theorem byte_char (b : UInt8) : toByte (ofByte b) = b := by
  rw [toByte, code, UInt8.ofNat_toNat]

theorem char_byte (c : Char) (ok : c.toNat < 256) : ofByte (toByte c) = c := by
  rw [ofByte, toByte, UInt8.toNat_ofNat_of_lt' ok, Char.ofNat_toNat]

theorem pack (bs : ByteArray) : bs.data.toList.toByteArray = bs := by
  apply ByteArray.ext
  rw [List.data_toByteArray, Array.toArray_toList]

theorem decode_encode (bs : ByteArray) : decode (encode bs) = some bs := by
  rw [decode, encode, String.toList_ofList]
  have valid : (bs.data.toList.map ofByte).all (fun c => decide (c.toNat < 256)) = true := by
    rw [List.all_eq_true]
    intro c hc
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc
    rw [code, decide_eq_true_eq]
    exact b.toNat_lt
  rw [ite_eq_left valid, List.map_map, List.map_id'' (f := toByte ∘ ofByte) byte_char, pack]

theorem decode_iff {s : String} {bs : ByteArray} :
    decode s = some bs ↔ encode bs = s := by
  constructor
  · intro ok
    unfold decode at ok
    split at ok
    next valid =>
      have mapped : s.toList.map (ofByte ∘ toByte) = s.toList.map id := by
        apply List.map_congr_left
        intro c hc
        exact char_byte c (of_decide_eq_true (List.all_eq_true.mp valid c hc))
      rw [← Option.some.inj ok, encode, List.toList_data_toByteArray, List.map_map,
        mapped, List.map_id, String.ofList_toList]
    next => contradiction
  · rintro rfl
    exact decode_encode bs

theorem decode_defined (s : String) :
    (∃ bs, decode s = some bs) ↔ ∀ c ∈ s.toList, c.toNat < 256 := by
  unfold decode
  split
  next valid =>
    exact ⟨fun _ c hc => of_decide_eq_true (List.all_eq_true.mp valid c hc),
      fun _ => ⟨_, rfl⟩⟩
  next invalid =>
    refine ⟨?_, fun h => False.elim (invalid ?_)⟩
    · rintro ⟨_, bad⟩
      contradiction
    · exact List.all_eq_true.mpr fun c hc => decide_eq_true (h c hc)

theorem spells {s : String} {bs : ByteArray} (ok : decode s = some bs) :
    Scalar.Spells domain s bs :=
  ⟨ok, fun _ h => Option.some.inj (Eq.trans (Eq.symm h) ok)⟩

/-- Every byte sequence has a denoting domain value. No constructor
    carrying a BYTES operation must exist in the user's signature. -/
theorem written {M : Model} {s : KSort} (r : Representation domain M s)
    (bs : ByteArray) (ρ : Valuation M) (z : M.Val) :
    M.denotes ρ (.dv s (encode bs)) z ↔ r.encode bs = z :=
  (spells (decode_encode bs)).denotes r ρ z

end KoreLean.Builtin.Bytes
