import KoreLean.Parser.Lexer

namespace KoreLean.Parser.Lexical

/-- The code point is interpreted in base sixteen, with any number of
    leading zeroes. The spelling rule below separately fixes the width. -/
def Scalar (ds : List Char) (c : Char) : Prop :=
  ∃ ns, ds.mapM hexDigit? = some ns ∧
    let n := ns.foldl (fun a d => a * 16 + d) 0
    n ≤ 0x10ffff ∧ (n < 0xd800 ∨ 0xdfff < n) ∧ c = Char.ofNat n

theorem unicode_iff (ds : List Char) (c : Char) : unicode ds = .ok c ↔ Scalar ds c := by
  unfold unicode Scalar
  cases digits : ds.mapM hexDigit? with
  | none =>
    constructor
    · intro bad; contradiction
    · rintro ⟨ns, bad, _⟩; contradiction
  | some ns =>
    let n := ns.foldl (fun a d => a * 16 + d) 0
    change (do
      if n > 0x10ffff || (n >= 0xd800 && n <= 0xdfff) then
        throw "invalid Unicode scalar"
      return Char.ofNat n : Except String Char) = .ok c ↔ _
    cases blocked : (n > 0x10ffff || (n >= 0xd800 && n <= 0xdfff)) with
    | true =>
      constructor
      · intro bad; contradiction
      · rintro ⟨vs, eq, good⟩
        have same := Option.some.inj eq
        subst vs
        change n ≤ 0x10ffff ∧ (n < 0xd800 ∨ 0xdfff < n) ∧ c = Char.ofNat n at good
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at blocked
        omega
    | false =>
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at blocked
      constructor
      · intro ok
        change (Except.ok (Char.ofNat n) : Except String _) = .ok c at ok
        refine ⟨ns, rfl, ?_⟩
        change n ≤ 0x10ffff ∧ (n < 0xd800 ∨ 0xdfff < n) ∧ c = Char.ofNat n
        exact ⟨by omega, by omega, (Except.ok.inj ok).symm⟩
      · rintro ⟨vs, eq, good⟩
        have same := Option.some.inj eq
        subst vs
        rw [good.2.2] <;> rfl

inductive Short : Char → Char → Prop where
  | newline : Short 'n' '\n'
  | tab : Short 't' '\t'
  | carriage : Short 'r' '\r'
  | feed : Short 'f' (Char.ofNat 12)
  | quote : Short '"' '"'
  | slash : Short '\\' '\\'

theorem short_iff (tag value : Char) : escape tag = .ok value ↔ Short tag value := by
  constructor
  · intro ok
    unfold escape at ok
    split at ok <;> subst_vars
    · rw [← Except.ok.inj ok]; exact .newline
    · rw [← Except.ok.inj ok]; exact .tab
    · rw [← Except.ok.inj ok]; exact .carriage
    · rw [← Except.ok.inj ok]; exact .feed
    · rw [← Except.ok.inj ok]; exact .quote
    · rw [← Except.ok.inj ok]; exact .slash
    · contradiction
  · intro h
    cases h <;> rfl

/-- Escape decoding is separated from quote delimitation. A raw quote is
    excluded by the delimiter grammar, before this grammar is applied. -/
inductive Character : List Char → Char → Prop where
  | ascii {c : Char} (ordinary : c ≠ '\\') (lo : 32 ≤ c.toNat) (hi : c.toNat ≤ 126) :
      Character [c] c
  | short {tag c : Char} (allowed : Short tag c) : Character ['\\', tag] c
  | byte {a b c : Char} (scalar : Scalar [a,b] c) : Character ['\\','x',a,b] c
  | four {a b d e c : Char} (scalar : Scalar [a,b,d,e] c) :
      Character ['\\','u',a,b,d,e] c
  | eight {a b d e f g h i c : Char} (scalar : Scalar [a,b,d,e,f,g,h,i] c) :
      Character ['\\','U',a,b,d,e,f,g,h,i] c

inductive Decoded : List Char → List Char → Prop where
  | nil : Decoded [] []
  | cons {raw cs c rest} (first : Character raw c) (next : Decoded cs rest) :
      Decoded (raw ++ cs) (c :: rest)

theorem Character.positive {raw c} (h : Character raw c) : 0 < raw.length := by
  cases h <;> simp

end KoreLean.Parser.Lexical
