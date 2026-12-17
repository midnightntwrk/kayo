import KoreLean.Proofs.Parser.Quoted
import KoreLean.Parser.Pattern

namespace KoreLean.Parser

/-- All characters that can occur in a printed identifier, symbol or variable. -/
def NameChar (c : Char) : Bool :=
  c.isAlphanum || c == '\'' || c == '-' || c == '@' || c == '\\'

def WordChars (s : String) : Prop :=
  s.toList ≠ [] ∧ ∀ c ∈ s.toList, NameChar c = true

theorem wordChars_ident {s : String} (ok : identOK s = true) : WordChars s := by
  unfold WordChars
  unfold identOK at ok
  cases chars : s.toList with
  | nil =>
    rw [chars] at ok
    contradiction
  | cons c cs =>
    rw [chars] at ok
    simp only [Bool.and_eq_true, List.all_eq_true] at ok
    refine ⟨List.cons_ne_nil _ _, ?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | mem
    · simp [NameChar, Char.isAlphanum, ok.1.1]
    · simp only [NameChar, ok.1.2 d mem, Bool.true_or]

theorem WordChars.prefix {s : String} (h : WordChars s) {c : Char} (hc : NameChar c = true) :
    WordChars (String.singleton c ++ s) := by
  unfold WordChars
  simp only [String.toList_append, String.toList_singleton, List.cons_append, List.nil_append]
  refine ⟨List.cons_ne_nil _ _, ?_⟩
  intro d hd
  exact (List.mem_cons.mp hd).elim (fun eq => eq.symm ▸ hc) (h.2 d)

theorem wordChars_symbol {s : String} (ok : symbolOK s = true) : WordChars s := by
  unfold symbolOK at ok
  split at ok
  next cs eq =>
    have h := (wordChars_ident ok).prefix (c := '\\') (by decide)
    have same : String.singleton '\\' ++ String.ofList cs = s := by
      rw [← String.toList_inj, String.toList_append, String.toList_singleton,
        String.toList_ofList, eq] <;> rfl
    rw [same] at h
    exact h
  next => exact wordChars_ident ok

private theorem scan_name_char {c : Char} (ok : NameChar c = true)
    (buf : List Char) (acc : List Token) (tail : List Char) :
    scan buf acc .normal (c :: tail) = scan (c :: buf) acc .normal tail := by
  have slash : c ≠ '/' := by rintro rfl; revert ok; decide
  have quote : c ≠ '"' := by rintro rfl; revert ok; decide
  have white : layoutChar c = false := by
    apply Bool.eq_false_iff.mpr
    intro hw
    simp only [layoutChar, List.contains_iff_mem, List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> revert ok <;> decide
  rw [scan, scanWith] <;> simp [slash, quote, white]
  intro punct
  exfalso
  rcases punct with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert ok <;> decide

private theorem scan_name {cs : List Char} (ok : ∀ c ∈ cs, NameChar c = true)
    (buf : List Char) (acc : List Token) (tail : List Char) :
    scan buf acc .normal (cs ++ tail) = scan (cs.reverse ++ buf) acc .normal tail := by
  induction cs generalizing buf with
  | nil => rfl
  | cons c cs ih =>
    rw [List.cons_append, scan_name_char (ok c (.head _)),
      ih (fun d hd => ok d (.tail _ hd))]
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

/-- A suffix which forces a pending word to end. -/
def Boundary (cs : List Char) : Prop :=
  ∀ buf acc, scan buf acc .normal cs = scan [] (flush buf acc) .normal cs

def Begins (s : String) : Prop := ∀ tail, Boundary (s.toList ++ tail)

def Emits (s : String) (ts : List Token) : Prop :=
  ∀ acc tail, Boundary tail → scan [] acc .normal (s.toList ++ tail) =
    scan [] (ts.reverse ++ acc) .normal tail

def EmitsAll (s : String) (ts : List Token) : Prop :=
  ∀ acc tail, scan [] acc .normal (s.toList ++ tail) =
    scan [] (ts.reverse ++ acc) .normal tail

variable {s t : String} {ts us : List Token}

theorem Emits.lex (h : Emits s ts) : Parser.lex s = .ok ts := by
  have endOfInput : Boundary [] := fun _ _ => rfl
  have scanned := h [] [] endOfInput
  rw [List.append_nil, List.append_nil] at scanned
  change Parser.lex s = .ok ts.reverse.reverse at scanned
  rwa [List.reverse_reverse] at scanned

theorem EmitsAll.emits (h : EmitsAll s ts) : Emits s ts := fun acc tail _ => h acc tail

theorem WordChars.emits (h : WordChars s) : Emits s [.word s] := by
  intro acc tail stop
  rw [scan_name h.2, List.append_nil, stop, flush]
  have nonempty : s.toList.reverse.isEmpty = false := by
    apply Bool.eq_false_iff.mpr
    intro empty
    exact h.1 (List.reverse_eq_nil_iff.mp (List.isEmpty_iff.mp empty))
  rw [nonempty, ite_eq_right (by decide), List.reverse_reverse, String.ofList_toList] <;> rfl

theorem Emits.thenAll (h : Emits s ts) (start : Begins t) (g : EmitsAll t us) :
    EmitsAll (s ++ t) (ts ++ us) := by
  intro acc tail
  rw [String.toList_append, List.append_assoc, h _ _ (start tail), g,
    List.reverse_append, List.append_assoc]

theorem EmitsAll.append (h : EmitsAll s ts) (g : EmitsAll t us) :
    EmitsAll (s ++ t) (ts ++ us) := by
  intro acc tail
  rw [String.toList_append, List.append_assoc, h, g, List.reverse_append, List.append_assoc]

theorem EmitsAll.thenWord (h : EmitsAll s ts) (g : Emits t us) :
    Emits (s ++ t) (ts ++ us) := by
  intro acc tail stop
  rw [String.toList_append, List.append_assoc, h, g _ _ stop, List.reverse_append,
    List.append_assoc]

theorem Begins.append (h : Begins s) (t : String) : Begins (s ++ t) := by
  intro tail
  rw [String.toList_append, List.append_assoc]
  exact h _

def Punctuation (s : String) : Prop :=
  s = "{" ∨ s = "}" ∨ s = "(" ∨ s = ")" ∨ s = "[" ∨ s = "]" ∨ s = "," ∨ s = ":" ∨ s = "="

theorem Punctuation.begins (p : Punctuation s) : Begins s := by
  rcases p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intros tail buf acc <;> rfl

theorem Punctuation.emits (p : Punctuation s) : EmitsAll s [.word s] := by
  rcases p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intros acc tail <;> rfl

end KoreLean.Parser

namespace KoreLean.Parser

variable {α β : Type} {ts rest : List Token} {p : P α} {x : α}

theorem run_after (h : p.run ts = .ok (x, rest)) (f : α → P β) :
    (p >>= f).run ts = (f x).run rest := by
  rw [StateT.run_bind, h] <;> rfl

theorem run_word (s : String) (ts : List Token) : word.run (.word s :: ts) = .ok (s, ts) := rfl

theorem run_ident {s : String} (ok : identOK s = true) (ts : List Token) :
    ident.run (.word s :: ts) = .ok (s, ts) := by
  rw [ident, run_after (run_word s ts), ok] <;> rfl

theorem run_expect (s : String) (ts : List Token) :
    (expect s).run (.word s :: ts) = .ok ((), ts) := by
  rw [expect, run_after (run_word s ts), beq_self_eq_true] <;> rfl

theorem run_atWord (s t : String) (ts : List Token) :
    (atWord s).run (.word t :: ts) = .ok (t == s, .word t :: ts) := rfl

theorem run_at_self (s : String) (ts : List Token) :
    (atWord s).run (.word s :: ts) = .ok (true, .word s :: ts) := by
  rw [run_atWord, beq_self_eq_true]

def Closing (s : String) : Prop := s = "}" ∨ s = ")" ∨ s = "]"

theorem Closing.punct {s : String} (h : Closing s) : Punctuation s := by
  rcases h with rfl | rfl | rfl <;> simp [Punctuation]

theorem Closing.comma {s : String} (h : Closing s) (tail : List Token) :
    (atWord s).run (.word "," :: tail) = .ok (false, .word "," :: tail) := by
  rcases h with rfl | rfl | rfl <;> rfl

def SortEnd (ts : List Token) : Prop :=
  (atWord "{").run ts = .ok (false, ts)

theorem Closing.endSort {s : String} (h : Closing s) (tail : List Token) :
    SortEnd (.word s :: tail) := by
  rcases h with rfl | rfl | rfl <;> rfl

def StartsItem (ts : List Token) : Prop :=
  ∀ stop, Closing stop → ∀ tail,
    (atWord stop).run (ts ++ tail) = .ok (false, ts ++ tail)

theorem WordChars.starts {s : String} (h : WordChars s) (ts : List Token) :
    StartsItem (.word s :: ts) := by
  intro stop close tail
  have neq : s ≠ stop := by
    intro eq
    subst s
    rcases close with rfl | rfl | rfl
    · have bad := h.2 '}' (.head _)
      revert bad
      decide
    · have bad := h.2 ')' (.head _)
      revert bad
      decide
    · have bad := h.2 ']' (.head _)
      revert bad
      decide
  rw [List.cons_append, run_atWord, beq_eq_false_iff_ne.mpr neq]

/-- A token stream with scanner and parser laws. The parser may be followed
    by delimiters from an enclosing expression. Fuel is measured on this
    item's tokens, independent of what follows it. -/
def Printed (parser : Nat → P α) (x : α) (text : String) : Prop :=
  ∃ ts, Emits text ts ∧ StartsItem ts ∧
    ∀ n, ts.length ≤ n → ∀ tail, SortEnd tail →
      (parser n).run (ts ++ tail) = .ok (x, tail)

theorem Printed.parse {parser : Nat → P α} {text : String}
    (h : Printed parser x text) : parseAll parser text = .ok x := by
  obtain ⟨tokens, emit, _, parsed⟩ := h
  have all := parsed (tokens.length + 1) (Nat.le_succ _) [] rfl
  rw [List.append_nil] at all
  unfold parseAll
  rw [emit.lex]
  change (do
    let (value, tail) ← (parser (tokens.length + 1)).run tokens
    unless tail.isEmpty do throw "unexpected trailing tokens"
    return value : Except String α) = .ok x
  rw [all] <;> rfl

end KoreLean.Parser

namespace KoreLean.Parser

variable {α : Type} {parser : Nat → P α} {text : α → String}
  {p : P α} {x : α} {ts tail : List Token} {stop : String}

theorem more_last (acc : List α) (k : Nat)
    (first : p.run ts = .ok (x, .word stop :: tail)) :
    (more p stop acc (k + 1)).run ts = .ok ((x :: acc).reverse, tail) := by
  rw [more, run_after first, run_after (run_at_self stop tail)]
  change (do expect stop; return (x :: acc).reverse : P (List α)).run
    (.word stop :: tail) = _
  rw [run_after (run_expect stop tail)] <;> rfl

theorem more_next (close : Closing stop) (acc : List α) (k : Nat)
    (first : p.run ts = .ok (x, .word "," :: tail)) :
    (more p stop acc (k + 1)).run ts = (more p stop (x :: acc) k).run tail := by
  rw [more, run_after first, run_after (close.comma tail)]
  change (do expect ","; more p stop (x :: acc) k : P (List α)).run (.word "," :: tail) = _
  rw [run_after (run_expect "," tail)]

theorem bracket_empty (l r : String) (n : Nat) (p : P α) (tail : List Token) :
    (bracket n l r p).run (.word l :: .word r :: tail) = .ok ([], tail) := by
  rw [bracket, run_after (run_expect l _), run_after (run_at_self r tail)]
  change (do expect r; return [] : P (List α)).run (.word r :: tail) = _
  rw [run_after (run_expect r tail)] <;> rfl

theorem bracket_items (l : String) (n : Nat) (p : P α)
    (first : (atWord stop).run ts = .ok (false, ts)) :
    (bracket n l stop p).run (.word l :: ts) = (more p stop [] n).run ts := by
  rw [bracket, run_after (run_expect l _), run_after first] <;> rfl

private theorem items (parser : Nat → P α) (text : α → String)
    (x : α) (xs : List α) (ok : ∀ y ∈ x :: xs, Printed parser y (text y))
    (close : Closing stop) :
    ∃ tokens, Emits (String.intercalate "," ((x :: xs).map text)) tokens ∧
      StartsItem tokens ∧
      ∀ n, tokens.length ≤ n → ∀ k, tokens.length < k →
        ∀ acc tail, (more (parser n) stop acc k).run (tokens ++ .word stop :: tail) =
          .ok (acc.reverse ++ x :: xs, tail) := by
  induction xs generalizing x with
  | nil =>
    obtain ⟨tokens, emit, start, parse⟩ := ok x (.head _)
    rw [List.map_cons, List.map_nil, String.intercalate_singleton]
    refine ⟨tokens, emit, start, ?_⟩
    intro n hn k hk acc tail
    cases k with
    | zero => omega
    | succ k =>
      have first := parse n hn _ (close.endSort tail)
      simpa only [List.reverse_cons] using more_last acc k first
  | cons y ys ih =>
    obtain ⟨head, emit, start, parse⟩ := ok x (.head _)
    obtain ⟨rest, emitRest, _, parseRest⟩ := ih y (fun z hz => ok z (.tail _ hz))
    have comma : Punctuation "," := by simp [Punctuation]
    have seq := (emit.thenAll comma.begins comma.emits).thenWord emitRest
    rw [List.map_cons, String.intercalate_cons_of_ne_nil (by simp)]
    refine ⟨(head ++ [.word ","]) ++ rest, seq, ?_, ?_⟩
    · intro r hr tail
      simp only [List.append_assoc]
      exact start r hr _
    · intro n hn k hk acc tail
      simp only [List.length_append, List.length_cons, List.length_nil] at hn hk
      cases k with
      | zero => omega
      | succ k =>
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        have first := parse n (by omega) (.word "," :: (rest ++ .word stop :: tail)) rfl
        rw [more_next close acc k first,
          parseRest n (by omega) k (by omega) (x :: acc) tail]
        simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

/-- The first token is made explicit for lookahead. Descent fuel and the
    list counter are independent. The bound uses the printed list length
    plus the tokens of its delimiters. -/
theorem printed_group_bound (parser : Nat → P α) (text : α → String) (xs : List α)
    (ok : ∀ x ∈ xs, Printed parser x (text x)) {l r : String}
    (openP : Punctuation l) (close : Closing r) :
    ∃ tokens, EmitsAll (Printer.group l (xs.map text) r) (.word l :: tokens) ∧
      ∀ n k, (.word l :: tokens : List Token).length ≤ n →
        (.word l :: tokens : List Token).length ≤ k → ∀ tail,
        (bracket k l r (parser n)).run (.word l :: (tokens ++ tail)) = .ok (xs, tail) := by
  cases xs with
  | nil =>
    rw [Printer.group, List.map_nil, String.intercalate_nil, String.append_empty]
    exact ⟨[.word r], openP.emits.append close.punct.emits, fun n k _ _ tail =>
      bracket_empty l r k (parser n) tail⟩
  | cons x xs =>
    obtain ⟨ts, emit, start, parse⟩ := items parser text x xs ok close
    have all := (openP.emits.thenWord emit).thenAll close.punct.begins close.punct.emits
    refine ⟨ts ++ [.word r], ?_, ?_⟩
    · simpa only [List.cons_append, List.nil_append, Printer.group] using all
    · intro n k hn hk tail
      simp only [List.length_cons, List.length_append, List.length_nil] at hn hk
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [bracket_items l k (parser n) (start r close (.word r :: tail))]
      exact parse n (by omega) k (by omega) [] tail

theorem printed_group (parser : Nat → P α) (text : α → String) (xs : List α)
    (ok : ∀ x ∈ xs, Printed parser x (text x)) {l r : String}
    (openP : Punctuation l) (close : Closing r) :
    ∃ tokens, EmitsAll (Printer.group l (xs.map text) r) (.word l :: tokens) ∧
      ∀ n, (.word l :: tokens : List Token).length ≤ n → ∀ tail,
        (bracket (n+1) l r (parser n)).run (.word l :: (tokens ++ tail)) = .ok (xs, tail) := by
  obtain ⟨ts, emit, parse⟩ := printed_group_bound parser text xs ok openP close
  exact ⟨ts, emit, fun n hn => parse n (n+1) hn (Nat.le_succ_of_le hn)⟩

end KoreLean.Parser

namespace KoreLean.Parser

/-- Every name in a sort tree must be an admissible identifier.
    There is no restriction on nesting, arity or use of sort variables. -/
def sortNamesOK : KSort → Bool :=
  KSort.fold identOK (fun n xs => identOK n && xs.all id)

theorem foldList_map {α : Type} (v : String → α) (f : String → List α → α)
    (ss : List KSort) : KSort.foldList v f ss = ss.map (KSort.fold v f) := by
  induction ss with
  | nil => rfl
  | cons s ss ih => rw [KSort.foldList, List.map_cons, ih]

theorem sortNamesOK_app (name : String) (ss : List KSort) :
    sortNamesOK (.app name ss) = true ↔
      identOK name = true ∧ ∀ s ∈ ss, sortNamesOK s = true := by
  simp only [sortNamesOK, KSort.fold, foldList_map, Bool.and_eq_true, List.all_eq_true,
    List.forall_mem_map, id_eq]

theorem sortText_app (name : String) (ss : List KSort) :
    Printer.sortText (.app name ss) = name ++ Printer.braces (ss.map Printer.sortText) := by
  simp only [Printer.sortText, KSort.fold, foldList_map]

private theorem readSort_var {name : String} (ok : identOK name = true)
    (n : Nat) (tail : List Token) (stop : SortEnd tail) :
    (readSort (n+1)).run (.word name :: tail) = .ok (.var name, tail) := by
  unfold SortEnd at stop
  rw [readSort, run_after (run_ident ok tail), run_after stop] <;> rfl

private theorem readSort_app {name : String} {ss : List KSort} {ts tail : List Token}
    (ok : identOK name = true) (n : Nat)
    (args : (bracket (n+1) "{" "}" (readSort n)).run (.word "{" :: ts) = .ok (ss, tail)) :
    (readSort (n+1)).run (.word name :: .word "{" :: ts) = .ok (.app name ss, tail) := by
  rw [readSort, run_after (run_ident ok _), run_after (run_at_self "{" ts)]
  change (do
    return KSort.app name (← bracket (n+1) "{" "}" (readSort n)) : P KSort).run
      (.word "{" :: ts) = _
  rw [run_after args] <;> rfl

mutual
  theorem printed_sort (s : KSort) (ok : sortNamesOK s = true) :
      Printed readSort s (Printer.sortText s) := by
    cases s with
    | var name =>
      have good : identOK name = true := ok
      have chars := wordChars_ident good
      refine ⟨[.word name], chars.emits, chars.starts [], ?_⟩
      intro n enough tail stop
      cases n with
      | zero => simp at enough
      | succ n => exact readSort_var good n tail stop
    | app name ss =>
      obtain ⟨good, kids⟩ := (sortNamesOK_app name ss).mp ok
      have each := printed_sorts ss kids
      have openP : Punctuation "{" := Or.inl rfl
      have close : Closing "}" := Or.inl rfl
      obtain ⟨tokens, emit, parse⟩ :=
        printed_group readSort Printer.sortText ss each openP close
      have chars := wordChars_ident good
      have start : Begins (Printer.braces (ss.map Printer.sortText)) :=
        (openP.begins.append _).append _
      rw [sortText_app]
      refine ⟨.word name :: .word "{" :: tokens, (chars.emits.thenAll start emit).emits,
        chars.starts _, ?_⟩
      intro n enough tail _
      cases n with
      | zero => simp at enough
      | succ n =>
        exact readSort_app good n (parse n (Nat.le_of_succ_le_succ enough) tail)

  theorem printed_sorts (ss : List KSort) (ok : ∀ s ∈ ss, sortNamesOK s = true) :
      ∀ s ∈ ss, Printed readSort s (Printer.sortText s) := by
    cases ss with
    | nil => exact fun _ h => False.elim (List.not_mem_nil h)
    | cons s ss =>
      rw [List.forall_mem_cons]
      exact ⟨printed_sort s (ok s (.head _)),
        printed_sorts ss (fun t ht => ok t (.tail _ ht))⟩
end

theorem parse_sortText (s : KSort) (ok : sortNamesOK s = true) :
    parseAll readSort (Printer.sortText s) = .ok s :=
  (printed_sort s ok).parse

end KoreLean.Parser
