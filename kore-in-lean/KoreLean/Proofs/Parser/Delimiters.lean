import KoreLean.Proofs.Parser.Decode

namespace KoreLean.Parser.Lexical

/-- Input after the opening quote, captured spelling, and the suffix
    after its first unescaped closing quote. The same spelling is then
    constrained by Decoded. The two relations distinguish delimitation
    from the legality and width of an escape sequence. -/
inductive Quoted : List Char → List Char → List Char → Prop where
  | close {rest} : Quoted ('"' :: rest) [] rest
  | escaped {c cs raw rest} (suffix : Quoted cs raw rest) :
      Quoted ('\\' :: c :: cs) ('\\' :: c :: raw) rest
  | more {c cs raw rest} (ordinary : c ≠ '\\' ∧ c ≠ '"') (suffix : Quoted cs raw rest) :
      Quoted (c :: cs) (c :: raw) rest

theorem Quoted.size {input raw rest} (h : Quoted input raw rest) :
    rest.length ≤ input.length := by
  induction h with
  | close => exact Nat.le_succ _
  | escaped _ ih => exact Nat.le_succ_of_le (Nat.le_succ_of_le ih)
  | more _ _ ih => exact Nat.le_succ_of_le ih

private theorem quote_more {c : Char} (ordinary : c ≠ '\\' ∧ c ≠ '"')
    (buf cs : List Char) (acc : List Token) :
    scan buf acc .quoted (c :: cs) = scan (c :: buf) acc .quoted cs := by
  rw [scan, scanWith] <;> simp [ordinary.1, ordinary.2]

theorem Quoted.read {input raw rest} (h : Quoted input raw rest)
    (buf : List Char) (acc : List Token) {value : String}
    (decoded : Decoded (buf.reverse ++ raw) value.toList) :
    scan buf acc .quoted input = scan [] (.literal value :: acc) .normal rest := by
  induction h generalizing buf with
  | close =>
    rw [List.append_nil] at decoded
    rw [scan, scanWith, (decode_iff _ _).mpr decoded] <;> rfl
  | @escaped c cs raw rest _ ih =>
    change scan (c :: '\\' :: buf) acc .quoted cs = _
    apply ih
    simpa only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
      using decoded
  | more ordinary _ ih =>
    rw [quote_more ordinary]
    apply ih
    simpa only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
      using decoded

theorem quoted_sound (buf input : List Char) {acc out : List Token}
    (ok : scan buf acc .quoted input = .ok out) :
    ∃ raw rest, ∃ value : String, Quoted input raw rest ∧
      Decoded (buf.reverse ++ raw) value.toList ∧
      scan [] (.literal value :: acc) .normal rest = .ok out := by
  cases inputEq : input with
  | nil => rw [inputEq] at ok; contradiction
  | cons c cs =>
    rw [inputEq] at ok
    by_cases close : c = '"'
    · subst c
      rw [scan, scanWith] at ok
      cases dec : decode [] buf.reverse with
      | error _ => rw [dec] at ok; contradiction
      | ok value =>
        rw [dec] at ok
        exact ⟨[], cs, value, .close, by rw [List.append_nil]; exact (decode_iff _ _).mp dec, ok⟩
    by_cases slash : c = '\\'
    · subst c
      cases cs with
      | nil => contradiction
      | cons d ds =>
        obtain ⟨raw, rest, value, quoted, read, after⟩ :=
          quoted_sound (d :: '\\' :: buf) ds ok
        refine ⟨_, rest, value, .escaped quoted, ?_, after⟩
        simpa only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
          using read
    · rw [quote_more ⟨slash, close⟩] at ok
      obtain ⟨raw, rest, value, quoted, read, after⟩ := quoted_sound (c :: buf) cs ok
      refine ⟨_, rest, value, .more ⟨slash, close⟩ quoted, ?_, after⟩
      simpa only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
        using read
termination_by input.length
decreasing_by all_goals simp only [inputEq, List.length_cons] <;> omega

end KoreLean.Parser.Lexical
