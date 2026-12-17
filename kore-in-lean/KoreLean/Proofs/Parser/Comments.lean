import KoreLean.Parser.Lexer

namespace KoreLean.Parser.Lexical

/-- The first newline ends the comment. EOF can also end a line comment. -/
inductive Line : List Char → List Char → Prop where
  | eof : Line [] []
  | newline {rest} : Line ('\n' :: rest) rest
  | more {c cs rest} (ordinary : c ≠ '\n') (suffix : Line cs rest) : Line (c :: cs) rest

/-- The first star-slash pair ends the comment. No nesting rule. -/
inductive Block : List Char → List Char → Prop where
  | close {rest} : Block ('*' :: '/' :: rest) rest
  | more {c cs rest} (ordinary : ¬ (c = '*' ∧ cs.head? = some '/'))
      (suffix : Block cs rest) : Block (c :: cs) rest

variable {input rest : List Char} {acc out : List Token}

theorem Line.size (h : Line input rest) : rest.length ≤ input.length := by
  induction h with
  | eof => exact Nat.le_refl _
  | newline => exact Nat.le_succ _
  | more _ _ ih => exact Nat.le_succ_of_le ih

theorem Block.size (h : Block input rest) : rest.length ≤ input.length := by
  induction h with
  | close => exact Nat.le_succ_of_le (Nat.le_succ _)
  | more _ _ ih => exact Nat.le_succ_of_le ih

private theorem line_more {c : Char} (ordinary : c ≠ '\n') (cs : List Char) (acc : List Token) :
    scan [] acc .line (c :: cs) = scan [] acc .line cs := by
  rw [scan, scanWith] <;> simp [ordinary]

private theorem block_more {c : Char} {cs : List Char}
    (ordinary : ¬ (c = '*' ∧ cs.head? = some '/')) (acc : List Token) :
    scan [] acc .block (c :: cs) = scan [] acc .block cs := by
  by_cases star : c = '*'
  · subst c
    cases cs with
    | nil => rfl
    | cons d ds =>
      have other : d ≠ '/' := by intro eq; subst d; exact ordinary ⟨rfl, rfl⟩
      rw [scan, scanWith] <;> simp [other]
  · rw [scan, scanWith] <;> simp [star]

theorem Line.read (h : Line input rest) (acc : List Token) :
    scan [] acc .line input = scan [] acc .normal rest := by
  induction h with
  | eof | newline => rfl
  | more ordinary _ ih => rw [line_more ordinary, ih]

theorem Block.read (h : Block input rest) (acc : List Token) :
    scan [] acc .block input = scan [] acc .normal rest := by
  induction h with
  | close => rfl
  | more ordinary _ ih => rw [block_more ordinary, ih]

theorem line_sound (ok : scan [] acc .line input = .ok out) :
    ∃ tail, Line input tail ∧ scan [] acc .normal tail = .ok out := by
  induction input with
  | nil => exact ⟨[], .eof, ok⟩
  | cons c cs ih =>
    by_cases endLine : c = '\n'
    · subst c
      exact ⟨cs, .newline, ok⟩
    · rw [line_more endLine] at ok
      obtain ⟨tail, suffix, after⟩ := ih ok
      exact ⟨tail, .more endLine suffix, after⟩

theorem block_sound (ok : scan [] acc .block input = .ok out) :
    ∃ tail, Block input tail ∧ scan [] acc .normal tail = .ok out := by
  induction input with
  | nil => contradiction
  | cons c cs ih =>
    by_cases close : c = '*' ∧ cs.head? = some '/'
    · obtain ⟨rfl, head⟩ := close
      cases cs with
      | nil => contradiction
      | cons d ds =>
        have eq : d = '/' := Option.some.inj head
        subst d
        exact ⟨ds, .close, ok⟩
    · rw [block_more close] at ok
      obtain ⟨tail, suffix, after⟩ := ih ok
      exact ⟨tail, .more close suffix, after⟩

end KoreLean.Parser.Lexical
