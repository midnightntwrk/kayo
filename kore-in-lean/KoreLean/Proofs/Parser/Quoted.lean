import KoreLean.Parser.Lexer
import KoreLean.Printer

/-! Correctness of the hexadecimal escapes shared by the printer and lexer.
The base-16 representation can have leading zeros. The lexer rejects
surrogates and values above the largest Unicode scalar. -/

namespace KoreLean.Parser

def PlainQuoted (cs : List Char) : Prop :=
  ∀ c ∈ cs, c ≠ '\\' ∧ c ≠ '"'

private def HexValue (cs : List Char) (n : Nat) : Prop :=
  PlainQuoted cs ∧ ∃ ds, cs.mapM hexDigit? = some ds ∧
    ds.foldl (fun acc d => acc * 16 + d) 0 = n

private theorem digit (n : Nat) (small : n < 16) :
    n.digitChar ≠ '\\' ∧ n.digitChar ≠ '"' ∧ hexDigit? n.digitChar = some n := by
  have cases16 : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
      n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
  rcases cases16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem HexValue.snoc {cs : List Char} {n : Nat} (h : HexValue cs n)
    (d : Nat) (small : d < 16) : HexValue (cs ++ [d.digitChar]) (n * 16 + d) := by
  obtain ⟨plain, ds, digits, value⟩ := h
  obtain ⟨slash, quote, parsed⟩ := digit d small
  refine ⟨?_, ds ++ [d], ?_, ?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with old | last
    · exact plain c old
    · rw [List.mem_singleton.mp last]
      exact ⟨slash, quote⟩
  · rw [List.mapM_append, digits, List.mapM_cons, parsed] <;> rfl
  · rw [List.foldl_append, value] <;> rfl

private theorem HexValue.pad {cs : List Char} {n : Nat} (h : HexValue cs n) (k : Nat) :
    HexValue (List.replicate k '0' ++ cs) n := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    obtain ⟨plain, ds, digits, value⟩ := ih
    refine ⟨?_, 0 :: ds, ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | mem
      · decide
      · exact plain c mem
    · rw [List.mapM_cons, digits] <;> rfl
    · exact value

private theorem hex_digits (n : Nat) : HexValue (Nat.toDigits 16 n) n := by
  by_cases small : n < 16
  · rw [Nat.toDigits_of_lt_base small]
    have empty : HexValue [] 0 := ⟨fun _ h => False.elim (List.not_mem_nil h), [], rfl, rfl⟩
    simpa using empty.snoc n small
  · rw [Nat.toDigits_of_base_le (by decide) (Nat.le_of_not_gt small)]
    have step := (hex_digits (n / 16)).snoc (n % 16) (Nat.mod_lt _ (by decide))
    rw [Nat.mul_comm, Nat.div_add_mod] at step
    exact step
termination_by n
decreasing_by omega

private theorem HexValue.decode_scalar {cs : List Char} {c : Char} (h : HexValue cs c.toNat) :
    unicode cs = .ok c := by
  obtain ⟨_, ds, digits, value⟩ := h
  have valid : c.toNat < 0xd800 ∨ (0xdfff < c.toNat ∧ c.toNat < 0x110000) := c.valid
  have allowed : (c.toNat > 0x10ffff || (c.toNat >= 0xd800 && c.toNat <= 0xdfff)) = false := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  unfold unicode
  rw [digits]
  simp only [value, allowed, Bool.false_eq_true, ite_false, Char.ofNat_toNat] <;> rfl

theorem hex_escape (c : Char) (width : Nat) (pos : 0 < width) (fits : c.toNat < 16 ^ width) :
    let cs := (Printer.hex width c.toNat).toList
    cs.length = width ∧ PlainQuoted cs ∧ unicode cs = .ok c := by
  simp only [Printer.hex, String.toList_ofList]
  have len := (Nat.length_toDigits_le_iff (b := 16) (by decide) pos).mpr fits
  have spec := (hex_digits c.toNat).pad (width - (Nat.toDigits 16 c.toNat).length)
  refine ⟨?_, spec.1, spec.decode_scalar⟩
  rw [List.length_append, List.length_replicate]
  omega

end KoreLean.Parser

namespace KoreLean.Parser

/-- A complete encoding consumes exactly one character during decoding.
    The scanner retains the bytes of that encoding until the closing quote. -/
structure EscapedChar (c : Char) (part : List Char) : Prop where
  collect : ∀ buf acc tail, scan buf acc .quoted (part ++ tail) =
    scan (part.reverse ++ buf) acc .quoted tail
  read : ∀ buf tail, decode buf (part ++ tail) = decode (c :: buf) tail

private theorem scan_plain {cs : List Char} (plain : PlainQuoted cs)
    (buf : List Char) (acc : List Token) (tail : List Char) :
    scan buf acc .quoted (cs ++ tail) = scan (cs.reverse ++ buf) acc .quoted tail := by
  induction cs generalizing buf with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨slash, quote⟩ := plain c (.head _)
    have rest := ih (fun d hd => plain d (.tail _ hd)) (c :: buf)
    simp only [List.cons_append, List.reverse_cons, List.append_assoc, List.nil_append]
    rw [scan, scanWith] <;> first | exact rest | simp_all

private theorem escaped_hex {c tag : Char} {cs : List Char}
    (plain : PlainQuoted cs)
    (reads : ∀ buf tail, decode buf ('\\' :: tag :: (cs ++ tail)) = decode (c :: buf) tail) :
    EscapedChar c ('\\' :: tag :: cs) := by
  refine ⟨?_, reads⟩
  intro buf acc tail
  change scan (tag :: '\\' :: buf) acc .quoted (cs ++ tail) = _
  rw [scan_plain plain]
  simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

private theorem uncons {cs : List Char} {n : Nat} (h : cs.length = Nat.succ n) :
    ∃ d ds, cs = d :: ds ∧ ds.length = n := by
  cases cs with
  | nil => contradiction
  | cons d ds => exact ⟨d, ds, rfl, Nat.succ.inj h⟩

private theorem escaped_x (c : Char) (small : c.toNat < 256) :
    EscapedChar c ('\\' :: 'x' :: (Printer.hex 2 c.toNat).toList) := by
  obtain ⟨len, plain, value⟩ := hex_escape c 2 (by decide) small
  apply escaped_hex plain
  intro buf tail
  generalize (Printer.hex 2 c.toNat).toList = cs at len value ⊢
  obtain ⟨a, cs, rfl, afterA⟩ := uncons len
  obtain ⟨b, cs, rfl, afterB⟩ := uncons afterA
  have nil := List.length_eq_zero_iff.mp afterB
  subst cs
  simp only [List.cons_append, List.nil_append]
  rw [decode, value] <;> rfl

private theorem escaped_u (c : Char) (small : c.toNat < 65536) :
    EscapedChar c ('\\' :: 'u' :: (Printer.hex 4 c.toNat).toList) := by
  obtain ⟨len, plain, value⟩ := hex_escape c 4 (by decide) small
  apply escaped_hex plain
  intro buf tail
  generalize (Printer.hex 4 c.toNat).toList = cs at len value ⊢
  obtain ⟨a, cs, rfl, afterA⟩ := uncons len
  obtain ⟨b, cs, rfl, afterB⟩ := uncons afterA
  obtain ⟨d, cs, rfl, afterD⟩ := uncons afterB
  obtain ⟨e, cs, rfl, afterE⟩ := uncons afterD
  have nil := List.length_eq_zero_iff.mp afterE
  subst cs
  simp only [List.cons_append, List.nil_append]
  rw [decode, value] <;> rfl

private theorem escaped_U (c : Char) :
    EscapedChar c ('\\' :: 'U' :: (Printer.hex 8 c.toNat).toList) := by
  have fits : c.toNat < 16 ^ 8 := by
    have valid : c.toNat < 0xd800 ∨ (0xdfff < c.toNat ∧ c.toNat < 0x110000) := c.valid
    change c.toNat < 4294967296
    omega
  obtain ⟨len, plain, value⟩ := hex_escape c 8 (by decide) fits
  apply escaped_hex plain
  intro buf tail
  generalize (Printer.hex 8 c.toNat).toList = cs at len value ⊢
  obtain ⟨a, cs, rfl, afterA⟩ := uncons len
  obtain ⟨b, cs, rfl, afterB⟩ := uncons afterA
  obtain ⟨d, cs, rfl, afterD⟩ := uncons afterB
  obtain ⟨e, cs, rfl, afterE⟩ := uncons afterD
  obtain ⟨f, cs, rfl, afterF⟩ := uncons afterE
  obtain ⟨g, cs, rfl, afterG⟩ := uncons afterF
  obtain ⟨h, cs, rfl, afterH⟩ := uncons afterG
  obtain ⟨i, cs, rfl, afterI⟩ := uncons afterH
  have nil := List.length_eq_zero_iff.mp afterI
  subst cs
  simp only [List.cons_append, List.nil_append]
  rw [decode, value] <;> rfl

private theorem escaped_printable (c : Char) (slash : c ≠ '\\') (quote : c ≠ '"')
    (lo : 32 ≤ c.toNat) (hi : c.toNat ≤ 126) : EscapedChar c [c] := by
  refine ⟨scan_plain (cs := [c]) ?_, ?_⟩
  · intro d hd
    rw [List.mem_singleton.mp hd]
    exact ⟨slash, quote⟩
  · intro buf tail
    have ascii : ¬ c.toNat > 127 := by omega
    have printable : (c.toNat < 32 || c.toNat == 127) = false := by
      rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
      omega
    change decode buf (c :: tail) = _
    rw [decode] <;> simp [ascii, printable, slash]

theorem escape_char (c : Char) : EscapedChar c (Printer.escape c).toList := by
  by_cases quote : c = '"'
  · subst c
    constructor <;> intros <;> rfl
  by_cases slash : c = '\\'
  · subst c
    constructor <;> intros <;> rfl
  by_cases nl : c = '\n'
  · subst c
    constructor <;> intros <;> rfl
  by_cases tab : c = '\t'
  · subst c
    constructor <;> intros <;> rfl
  by_cases cr : c = '\r'
  · subst c
    constructor <;> intros <;> rfl
  by_cases ff : c.toNat = 12
  · have eq : c = Char.ofNat 12 := Char.toNat_inj.mp ff
    subst c
    constructor <;> intros <;> rfl
  simp only [Printer.escape, beq_iff_eq, ff, ite_false]
  split
  next printable =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at printable
    rw [String.toList_singleton]
    exact escaped_printable c slash quote printable.1 printable.2
  next =>
    split
    next small =>
      rw [String.toList_append]
      exact escaped_x c small
    next =>
      split
      next small =>
        rw [String.toList_append]
        exact escaped_u c small
      next =>
        rw [String.toList_append]
        exact escaped_U c

end KoreLean.Parser

namespace KoreLean.Parser

private def encoded (cs : List Char) : List Char :=
  (cs.map Printer.escape).flatMap String.toList

private theorem encoded_cons (c : Char) (cs : List Char) :
    encoded (c :: cs) = (Printer.escape c).toList ++ encoded cs := by
  simp only [encoded, List.map_cons, List.flatMap_cons]

private theorem decode_encoded (cs buf : List Char) :
    decode buf (encoded cs) = .ok (String.ofList (buf.reverse ++ cs)) := by
  induction cs generalizing buf with
  | nil =>
    rw [List.append_nil]
    rfl
  | cons c cs ih =>
    rw [encoded_cons, (escape_char c).read, ih]
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

private theorem scan_encoded (cs buf : List Char) (acc : List Token) (tail : List Char) :
    scan buf acc .quoted (encoded cs ++ tail) =
      scan ((encoded cs).reverse ++ buf) acc .quoted tail := by
  induction cs generalizing buf with
  | nil => rfl
  | cons c cs ih =>
    rw [encoded_cons, List.append_assoc, (escape_char c).collect, ih,
      List.reverse_append, List.append_assoc]

theorem scan_quoted (s : String) (acc : List Token) (tail : List Char) :
    scan [] acc .normal ((Printer.quoted s).toList ++ tail) =
      scan [] (.literal s :: acc) .normal tail := by
  rw [Printer.quoted, String.toList_append, String.toList_append, String.toList_join]
  change scan [] acc .normal (((['"'] ++ encoded s.toList) ++ ['"']) ++ tail) = _
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  change scan [] acc .quoted (encoded s.toList ++ '"' :: tail) = _
  rw [scan_encoded, List.append_nil, scan, scanWith, List.reverse_reverse, decode_encoded]
  simp only [List.reverse_nil, List.nil_append, String.ofList_toList] <;> rfl

/-- The literal token contains the original string, including any quotes,
    controls, backslashes and non-ASCII Unicode scalar values. -/
theorem lex_quoted (s : String) : lex (Printer.quoted s) = .ok [.literal s] := by
  have h := scan_quoted s [] []
  rw [List.append_nil] at h
  exact h

end KoreLean.Parser
