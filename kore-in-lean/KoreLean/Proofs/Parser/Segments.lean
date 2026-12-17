import KoreLean.Proofs.Parser.Comments
import KoreLean.Proofs.Parser.Delimiters

namespace KoreLean.Parser.Lexical

def piece (word : List Char) : List Token :=
  if word.isEmpty then [] else [.word (String.ofList word)]

/-- A slash starts a comment only with a second slash or star. -/
def Ordinary (c : Char) (cs : List Char) : Prop :=
  c ≠ '"' ∧ ¬ (c = '/' ∧ cs.head? = some '/') ∧ ¬ (c = '/' ∧ cs.head? = some '*')

def punctuation : List Char := ['{','}','(',')','[',']',',',':','=']

/-- Segments w cs ts means that spelling w so far and remaining input cs
    form exactly ts. Words are maximal. The grammar of declarations and
    patterns later constrains which words are legal. All character lists
    and token lists are in source order. -/
inductive Segments : List Char → List Char → List Token → Prop where
  | done (w) : Segments w [] (piece w)
  | line {w input tail ts} (skip : Line input tail) (next : Segments [] tail ts) :
      Segments w ('/' :: '/' :: input) (piece w ++ ts)
  | block {w input tail ts} (skip : Block input tail) (next : Segments [] tail ts) :
      Segments w ('/' :: '*' :: input) (piece w ++ ts)
  | literal {w input raw tail value ts} (read : Quoted input raw tail)
      (spelling : Decoded raw (String.toList value)) (next : Segments [] tail ts) :
      Segments w ('"' :: input) (piece w ++ (.literal value :: ts))
  | space {w c cs ts} (plain : Ordinary c cs) (white : layoutChar c = true)
      (next : Segments [] cs ts) :
      Segments w (c :: cs) (piece w ++ ts)
  | mark {w c cs ts} (plain : Ordinary c cs) (visible : layoutChar c = false)
      (punct : c ∈ punctuation) (next : Segments [] cs ts) :
      Segments w (c :: cs) (piece w ++ (.word (String.singleton c) :: ts))
  | grow {w c cs ts} (plain : Ordinary c cs) (visible : layoutChar c = false)
      (letter : c ∉ punctuation) (next : Segments (w ++ [c]) cs ts) :
      Segments w (c :: cs) ts

theorem reverse_flush (buf : List Char) (acc : List Token) :
    (flush buf acc).reverse = acc.reverse ++ piece buf.reverse := by
  unfold flush piece
  rw [List.isEmpty_reverse]
  cases buf.isEmpty <;> simp [List.reverse_cons]

theorem scan_data {c : Char} {cs : List Char} (plain : Ordinary c cs)
    (buf : List Char) (acc : List Token) :
    scan buf acc .normal (c :: cs) =
      if layoutChar c then scan [] (flush buf acc) .normal cs
      else if punctuation.contains c then
        scan [] (.word (String.singleton c) :: flush buf acc) .normal cs
      else scan (c :: buf) acc .normal cs := by
  unfold punctuation
  obtain ⟨quote, line, block⟩ := plain
  by_cases slash : c = '/'
  · subst c
    cases cs with
    | nil => rfl
    | cons d ds =>
      have notSlash : d ≠ '/' := by intro eq; subst d; exact line ⟨rfl, rfl⟩
      have notStar : d ≠ '*' := by intro eq; subst d; exact block ⟨rfl, rfl⟩
      rw [scan, scanWith] <;> simp [notSlash, notStar]
  · rw [scan, scanWith] <;> simp [quote, slash]

theorem Segments.read {word input ts} (h : Segments word input ts)
    (buf : List Char) (acc : List Token) (pending : buf.reverse = word) :
    scan buf acc .normal input = .ok (acc.reverse ++ ts) := by
  induction h generalizing buf acc with
  | done => rw [scan, scanWith, reverse_flush, pending]
  | line skip _ ih =>
    change scan [] (flush buf acc) .line _ = _
    rw [skip.read, ih [] _ rfl, reverse_flush, pending, List.append_assoc]
  | block skip _ ih =>
    change scan [] (flush buf acc) .block _ = _
    rw [skip.read, ih [] _ rfl, reverse_flush, pending, List.append_assoc]
  | literal read spelling _ ih =>
    change scan [] (flush buf acc) .quoted _ = _
    rw [read.read [] _ spelling, ih [] _ rfl]
    simp only [List.reverse_cons, reverse_flush, pending, List.append_assoc,
      List.cons_append, List.nil_append]
  | space plain white _ ih =>
    rw [scan_data plain, white, ite_eq_left rfl, ih [] _ rfl, reverse_flush, pending,
      List.append_assoc]
  | mark plain visible punct _ ih =>
    have yes := List.contains_iff_mem.mpr punct
    rw [scan_data plain, visible, ite_eq_right (by decide), yes, ite_eq_left rfl, ih [] _ rfl]
    simp only [List.reverse_cons, reverse_flush, pending, List.append_assoc,
      List.cons_append, List.nil_append]
  | @grow w c cs ts plain visible letter _ ih =>
    have no : punctuation.contains c = false :=
      Bool.eq_false_iff.mpr fun h => letter (List.contains_iff_mem.mp h)
    rw [scan_data plain, visible, ite_eq_right (by decide), no, ite_eq_right (by decide)]
    exact ih _ _ (by rw [List.reverse_cons, pending])

end KoreLean.Parser.Lexical
