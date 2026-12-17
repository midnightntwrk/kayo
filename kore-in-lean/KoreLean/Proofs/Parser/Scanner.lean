import KoreLean.Proofs.Parser.Segments

namespace KoreLean.Parser.Lexical

/-- A successful scan splits the answer into already emitted tokens
    and the lexical derivation of the remaining source. -/
theorem scan_sound (buf input : List Char) {acc out : List Token}
    (ok : scan buf acc .normal input = .ok out) :
    ∃ ts, Segments buf.reverse input ts ∧ out = acc.reverse ++ ts := by
  cases inputEq : input with
  | nil =>
    rw [inputEq, scan, scanWith, reverse_flush] at ok
    exact ⟨_, .done _, (Except.ok.inj ok).symm⟩
  | cons c cs =>
    rw [inputEq] at ok
    by_cases line : c = '/' ∧ cs.head? = some '/'
    · obtain ⟨rfl, head⟩ := line
      cases cs with
      | nil => contradiction
      | cons d ds =>
        have eq : d = '/' := Option.some.inj head
        subst d
        change scan [] (flush buf acc) .line ds = .ok out at ok
        obtain ⟨tail, skip, after⟩ := line_sound ok
        have bound := skip.size
        obtain ⟨ts, segments, result⟩ := scan_sound [] tail after
        refine ⟨_, .line skip segments, ?_⟩
        rw [result, reverse_flush, List.append_assoc]
    by_cases block : c = '/' ∧ cs.head? = some '*'
    · obtain ⟨rfl, head⟩ := block
      cases cs with
      | nil => contradiction
      | cons d ds =>
        have eq : d = '*' := Option.some.inj head
        subst d
        change scan [] (flush buf acc) .block ds = .ok out at ok
        obtain ⟨tail, skip, after⟩ := block_sound ok
        have bound := skip.size
        obtain ⟨ts, segments, result⟩ := scan_sound [] tail after
        refine ⟨_, .block skip segments, ?_⟩
        rw [result, reverse_flush, List.append_assoc]
    by_cases quote : c = '"'
    · subst c
      change scan [] (flush buf acc) .quoted cs = .ok out at ok
      obtain ⟨raw, tail, value, quoted, spelling, after⟩ := quoted_sound [] cs ok
      have bound := quoted.size
      obtain ⟨ts, segments, result⟩ := scan_sound [] tail after
      refine ⟨_, .literal quoted spelling segments, ?_⟩
      simpa only [List.reverse_cons, reverse_flush, List.append_assoc, List.cons_append,
        List.nil_append] using result
    have ordinary : Ordinary c cs := ⟨quote, line, block⟩
    rw [scan_data ordinary] at ok
    cases white : layoutChar c with
    | true =>
      rw [white, ite_eq_left rfl] at ok
      obtain ⟨ts, segments, result⟩ := scan_sound [] cs ok
      refine ⟨_, .space ordinary white segments, ?_⟩
      rw [result, reverse_flush, List.append_assoc]
    | false =>
      rw [white, ite_eq_right (by decide)] at ok
      cases punct : punctuation.contains c with
      | true =>
        rw [punct, ite_eq_left rfl] at ok
        obtain ⟨ts, segments, result⟩ := scan_sound [] cs ok
        refine ⟨_, .mark ordinary white (List.contains_iff_mem.mp punct) segments, ?_⟩
        simpa only [List.reverse_cons, reverse_flush, List.append_assoc, List.cons_append,
          List.nil_append] using result
      | false =>
        rw [punct, ite_eq_right (by decide)] at ok
        obtain ⟨ts, segments, result⟩ := scan_sound (c :: buf) cs ok
        have letter : c ∉ punctuation :=
          fun h => Bool.eq_false_iff.mp punct (List.contains_iff_mem.mpr h)
        rw [List.reverse_cons] at segments
        exact ⟨ts, .grow ordinary white letter segments, result⟩
termination_by input.length
decreasing_by all_goals simp only [inputEq, List.length_cons] <;> omega

end KoreLean.Parser.Lexical

namespace KoreLean.Parser

def Tokenizes (text : String) (ts : List Token) : Prop :=
  Lexical.Segments [] text.toList ts

theorem lex_iff (text : String) (ts : List Token) :
    lex text = .ok ts ↔ Tokenizes text ts := by
  constructor
  · intro ok
    obtain ⟨tokens, segments, eq⟩ :=
      Lexical.scan_sound [] text.toList (acc := []) (out := ts) ok
    change ts = tokens at eq
    subst ts
    exact segments
  · intro ok
    exact Lexical.Segments.read ok [] [] rfl

theorem Tokenizes.unique {text : String} {a b : List Token}
    (left : Tokenizes text a) (right : Tokenizes text b) : a = b :=
  Except.ok.inj (((lex_iff _ _).mpr left).symm.trans ((lex_iff _ _).mpr right))

end KoreLean.Parser
