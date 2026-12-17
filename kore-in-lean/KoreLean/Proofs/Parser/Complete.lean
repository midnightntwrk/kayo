import KoreLean.Proofs.Parser.Sound

namespace KoreLean.Parser

/-- A grammar derivation requires at most one unit of recursive fuel per
    input token. A following token cannot turn a bare sort into an application. -/
def Accepts {α : Type} (parser : Nat → P α) (ts : List Token) (x : α) : Prop :=
  ∀ n, ts.length ≤ n → ∀ tail, SortEnd tail →
    (parser n).run (ts ++ tail) = .ok (x, tail)

theorem accepts_sort {s : KSort} (h : sortNamesOK s = true) :
    Accepts readSort (sortTokens s) s := by
  obtain ⟨tokens, emit, _, parse⟩ := printed_sort s h
  have eq := Except.ok.inj (emit.lex.symm.trans (lex_sortText s h))
  rw [← eq]
  exact parse

theorem accepts_sortGroup {ss : List KSort} (ok : ∀ s ∈ ss, sortNamesOK s = true)
    {n : Nat} (enough : (wrapped "{" "}" (ss.map sortTokens)).length ≤ n)
    (tail : List Token) :
    (bracket (n+1) "{" "}" (readSort n)).run
      (wrapped "{" "}" (ss.map sortTokens) ++ tail) = .ok (ss, tail) := by
  obtain ⟨ts, _, parse⟩ := printed_group readSort Printer.sortText ss
    (printed_sorts ss ok) (l := "{") (r := "}") (.inl rfl) (.inl rfl)
  have base := parse (ts.length + 1) (Nat.le_refl _) []
  rw [List.append_nil] at base
  have eq := ((readSort_sound (ts.length + 1)).bracket (ts.length + 2) "{" "}" _ _ _ base).2
  rw [List.append_nil] at eq
  dsimp only at eq
  rw [← eq] at enough ⊢
  exact parse n enough tail

private theorem accepts_items {α : Type} {parser : Nat → P α} {r : String} (close : Closing r)
    (x : Fragment α) (xs : List (Fragment α))
    (ok : ∀ v ∈ x :: xs, Accepts parser v.tokens v.value) (n k : Nat)
    (fuel : (separated ((x :: xs).map Fragment.tokens)).length ≤ n)
    (count : (separated ((x :: xs).map Fragment.tokens)).length < k)
    (acc : List α) (tail : List Token) :
    (more (parser n) r acc k).run
      (separated ((x :: xs).map Fragment.tokens) ++ .word r :: tail) =
        .ok (acc.reverse ++ (x :: xs).map Fragment.value, tail) := by
  induction xs generalizing x k acc with
  | nil =>
    change x.tokens.length ≤ n at fuel
    cases k with
    | zero => omega
    | succ k =>
      have first := ok x (.head _) n fuel (.word r :: tail) (close.endSort tail)
      change (more (parser n) r acc (k+1)).run (x.tokens ++ .word r :: tail) = _
      rw [more_last acc k first, List.reverse_cons] <;> rfl
  | cons y ys ih =>
    let rest := separated ((y :: ys).map Fragment.tokens)
    change (x.tokens ++ .word "," :: rest).length ≤ n at fuel
    change (x.tokens ++ .word "," :: rest).length < k at count
    simp only [List.length_append, List.length_cons] at fuel count
    cases k with
    | zero => omega
    | succ k =>
      change (more (parser n) r acc (k+1)).run
        ((x.tokens ++ .word "," :: rest) ++ .word r :: tail) = _
      rw [List.append_assoc, List.cons_append]
      have head := ok x (.head _) n (by omega) (.word "," :: (rest ++ .word r :: tail)) rfl
      have left : rest.length ≤ n := by omega
      have right : rest.length < k := by omega
      have others := ih y (fun v hv => ok v (.tail _ hv)) k left right (x.value :: acc)
      rw [more_next close acc k head, others]
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.cons_append,
        List.nil_append]

theorem accepts_group {α : Type} {parser : Nat → P α} {parts : List (Fragment α)}
    {l r : String} (close : Closing r)
    (valid : ∀ v ∈ parts, StartsItem v.tokens)
    (ok : ∀ v ∈ parts, Accepts parser v.tokens v.value)
    {n k : Nat} (fuel : (wrapped l r (parts.map Fragment.tokens)).length ≤ n)
    (count : (wrapped l r (parts.map Fragment.tokens)).length ≤ k) (tail : List Token) :
    (bracket k l r (parser n)).run (wrapped l r (parts.map Fragment.tokens) ++ tail) =
        .ok (parts.map Fragment.value, tail) := by
  cases parts with
  | nil => exact bracket_empty _ _ _ _ _
  | cons x xs =>
    have start := valid x (.head _) r close
    let ts := separated ((x :: xs).map Fragment.tokens)
    have first : (atWord r).run (ts ++ .word r :: tail) =
        .ok (false, ts ++ .word r :: tail) := by
      unfold ts
      rw [List.map_cons, separated]
      split
      · exact start _
      · rw [List.append_assoc]
        exact start _
    simp only [wrapped, List.length_cons, List.length_append, List.length_nil] at fuel count
    simp only [wrapped, List.cons_append, List.append_assoc, List.nil_append]
    rw [bracket_items l k (parser n) first]
    exact accepts_items close x xs ok n k (by omega) (by omega) [] tail

theorem accepts_args {parts : List (Fragment Pat)}
    (valid : ∀ v ∈ parts, PatternSyntax v.tokens v.value)
    (ok : ∀ v ∈ parts, Accepts readPat v.tokens v.value)
    {n : Nat} (fuel : (wrapped "(" ")" (parts.map Fragment.tokens)).length ≤ n)
    (tail : List Token) :
    (bracket (n+1) "(" ")" (readPat n)).run
      (wrapped "(" ")" (parts.map Fragment.tokens) ++ tail) =
        .ok (parts.map Fragment.value, tail) :=
  accepts_group (.inr (.inl rfl)) (fun v hv => (valid v hv).starts) ok fuel
    (Nat.le_succ_of_le fuel) tail

theorem PatternSyntax.accepts {ts : List Token} {p : Pat} (syntaxOK : PatternSyntax ts p) :
    Accepts readPat ts p := by
  induction syntaxOK with
  | literal s =>
    intro n enough tail _
    cases n with
    | zero => simp at enough
    | succ n => rfl
  | variablePat x name sort =>
    intro n enough tail stop
    cases n with
    | zero => simp at enough
    | succ n =>
      simp only [List.length_cons] at enough
      exact readPat_var name (accepts_sort sort n (by omega) tail stop)
  | call name ss parts p headOK sorts children shape form ih =>
    intro n enough tail _
    cases n with
    | zero => simp at enough
    | succ n =>
      simp only [List.length_cons, List.length_append] at enough
      let rest := wrapped "(" ")" (parts.map Fragment.tokens) ++ tail
      have readS := accepts_sortGroup sorts (n := n) (by omega) rest
      have readP := accepts_args children ih (n := n) (by omega) tail
      rw [List.cons_append, List.append_assoc]
      have parsed := readPat_application headOK n (sorts :=
        (separated (ss.map sortTokens) ++ [Token.word "}"]) ++ rest) readS (shape tail) readP
      exact parsed.trans (form.run tail)

theorem pattern_complete {text : String} {ts : List Token} {p : Pat}
    (tokens : lex text = .ok ts) (syntaxOK : PatternSyntax ts p) :
    pattern text = .ok p := by
  have parsed := syntaxOK.accepts (ts.length+1) (Nat.le_succ _) [] rfl
  rw [List.append_nil] at parsed
  exact parseAll_of_run tokens parsed

theorem parse_pattern_iff (text : String) (p : Pat) :
    pattern text = .ok p ↔ ∃ ts, lex text = .ok ts ∧ PatternSyntax ts p :=
  ⟨pattern_sound, fun ⟨_, scanned, syntaxOK⟩ => pattern_complete scanned syntaxOK⟩

end KoreLean.Parser
