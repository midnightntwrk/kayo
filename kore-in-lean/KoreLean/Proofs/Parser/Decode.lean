import KoreLean.Proofs.Parser.Scalar

namespace KoreLean.Parser.Lexical

private theorem decode_plain {c : Char} (plain : c ≠ '\\') (acc rest : List Char) :
    decode acc (c :: rest) =
      if c.toNat > 127 then .error "kk:t492-raw-non-ascii-literal"
      else if c.toNat < 32 || c.toNat == 127 then .error "kk:t807-string-literal-control-character"
      else decode (c :: acc) rest := by
  rw [decode] <;> simp [plain]

private theorem decode_short {tag : Char}
    (x : tag ≠ 'x') (u : tag ≠ 'u') (big : tag ≠ 'U') (acc rest : List Char) :
    decode acc ('\\' :: tag :: rest) =
      (do decode ((← escape tag) :: acc) rest) := by
  rw [decode] <;> simp [x, u, big]

theorem Character.read {raw c} (ok : Character raw c) (acc tail : List Char) :
    decode acc (raw ++ tail) = decode (c :: acc) tail := by
  cases ok with
  | ascii plain lo hi =>
    simp only [List.cons_append, List.nil_append, decode_plain plain]
    split
    · omega
    · split
      next bad =>
        simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at bad
        omega
      next => rfl
  | short allowed => cases allowed <;> rfl
  | byte scalar | four scalar | eight scalar =>
    simp only [List.cons_append, List.nil_append]
    rw [decode, (unicode_iff _ _).mpr scalar] <;> rfl

theorem Decoded.read {input chars} (ok : Decoded input chars) (acc : List Char) :
    decode acc input = .ok (String.ofList (acc.reverse ++ chars)) := by
  induction ok generalizing acc with
  | nil => rw [List.append_nil]; rfl
  | cons first _ ih =>
    rw [first.read, ih]
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

private theorem read_char {p : Except String Char} {f : Char → Except String String} {s : String}
    (ok : (p >>= f) = .ok s) : ∃ c, p = .ok c ∧ f c = .ok s := by
  cases p with
  | error _ => contradiction
  | ok c => exact ⟨c, rfl, ok⟩

/-- Every nonempty successful decoding has a first complete unit.
    Truncated numeric escapes cannot become short escapes. -/
private theorem first_unit (acc : List Char) (c : Char) (cs : List Char) (s : String)
    (ok : decode acc (c :: cs) = .ok s) :
    ∃ raw d rest, c :: cs = raw ++ rest ∧ Character raw d ∧ decode (d :: acc) rest = .ok s := by
  by_cases slash : c = '\\'
  · subst c
    cases cs with
    | nil => contradiction
    | cons tag tail =>
      by_cases x : tag = 'x'
      · subst tag
        revert ok
        match tail with
        | [] | [_] => intro bad; contradiction
        | a :: b :: rest =>
          intro ok
          rw [decode] at ok
          obtain ⟨d, code, more⟩ := read_char ok
          exact ⟨['\\','x',a,b], d, rest, rfl, .byte ((unicode_iff _ _).mp code), more⟩
      by_cases u : tag = 'u'
      · subst tag
        revert ok
        match tail with
        | [] | [_] | [_,_] | [_,_,_] => intro bad; contradiction
        | a :: b :: e :: f :: rest =>
          intro ok
          rw [decode] at ok
          obtain ⟨d, code, more⟩ := read_char ok
          exact ⟨['\\','u',a,b,e,f], d, rest, rfl, .four ((unicode_iff _ _).mp code), more⟩
      by_cases big : tag = 'U'
      · subst tag
        revert ok
        match tail with
        | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_]
        | [_,_,_,_,_,_,_] => intro bad; contradiction
        | a :: b :: e :: f :: g :: h :: i :: j :: rest =>
          intro ok
          rw [decode] at ok
          obtain ⟨d, code, more⟩ := read_char ok
          exact ⟨['\\','U',a,b,e,f,g,h,i,j], d, rest, rfl,
            .eight ((unicode_iff _ _).mp code), more⟩
      rw [decode_short x u big] at ok
      obtain ⟨d, code, more⟩ := read_char ok
      exact ⟨['\\',tag], d, tail, rfl, .short ((short_iff _ _).mp code), more⟩
  · rw [decode_plain slash] at ok
    split at ok
    · contradiction
    next hi =>
      cases small : (c.toNat < 32 || c.toNat == 127) with
      | true => rw [small] at ok; contradiction
      | false =>
        rw [small] at ok
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at small
        exact ⟨[c], c, cs, rfl, .ascii slash (by omega) (by omega), ok⟩

private theorem decode_sound (acc input : List Char) (s : String)
    (ok : decode acc input = .ok s) :
    ∃ cs, Decoded input cs ∧ s = String.ofList (acc.reverse ++ cs) := by
  cases inputEq : input with
  | nil =>
    rw [inputEq, decode] at ok
    exact ⟨[], .nil, by rw [List.append_nil]; exact (Except.ok.inj ok).symm⟩
  | cons c cs =>
    rw [inputEq] at ok
    obtain ⟨raw, d, rest, eq, unit, after⟩ := first_unit acc c cs s ok
    have smaller : rest.length < (c :: cs).length := by
      have pos := unit.positive
      rw [eq, List.length_append]
      omega
    obtain ⟨ds, parts, value⟩ := decode_sound (d :: acc) rest s after
    rw [eq]
    refine ⟨d :: ds, .cons unit parts, ?_⟩
    simpa only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] using value
termination_by input.length
decreasing_by rw [inputEq]; exact smaller

theorem decode_iff (input : List Char) (s : String) :
    decode [] input = .ok s ↔ Decoded input s.toList := by
  constructor
  · intro ok
    obtain ⟨cs, valid, value⟩ := decode_sound [] input s ok
    rw [value, String.toList_ofList]
    exact valid
  · intro valid
    simpa only [List.reverse_nil, List.nil_append, String.ofList_toList] using valid.read []

end KoreLean.Parser.Lexical
