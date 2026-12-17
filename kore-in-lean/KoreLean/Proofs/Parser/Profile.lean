import KoreLean.Proofs.Parser.ApplicationGrammar

namespace KoreLean.Parser

def paramTokens (ps : List String) := wrapped "{" "}" (ps.map fun s => [.word s])

def argTokens (ss : List KSort) := wrapped "(" ")" (ss.map sortTokens)

theorem symbol_ok {ts tail : List Token} {name : String}
    (ok : symbol.run ts = .ok (name, tail)) :
    ts = .word name :: tail ∧ symbolOK name = true := by
  rw [symbol] at ok
  obtain ⟨v, rest, got, after⟩ := bind_ok ok
  rw [word_ok got]
  cases h : symbolOK v with
  | false => rw [h] at after; contradiction
  | true =>
    rw [h] at after
    change (Except.ok (v,rest) : Except String _) = .ok (name, tail) at after
    have pair := Prod.mk.inj (Except.ok.inj after)
    rw [← pair.1, ← pair.2]
    exact ⟨rfl, h⟩

theorem params_sound (n : Nat) :
    Recognizes (bracket n "{" "}" ident) (fun ps => ps.all identOK = true) paramTokens := by
  have names : Recognizes ident (fun s => identOK s = true) (fun s => [.word s]) := by
    intro ts x tail ok
    exact ⟨(ident_ok ok).2, (ident_ok ok).1⟩
  intro ts xs tail ok
  obtain ⟨good, eq⟩ := names.bracket n "{" "}" ts xs tail ok
  exact ⟨List.all_eq_true.mpr good, eq⟩

theorem args_sound (n : Nat) :
    Recognizes (bracket n "(" ")" (readSort n))
      (fun ss => ss.all sortNamesOK = true) argTokens := by
  intro ts xs tail ok
  obtain ⟨good, eq⟩ := (readSort_sound n).bracket n "(" ")" ts xs tail ok
  exact ⟨List.all_eq_true.mpr good, eq⟩

theorem accepts_params {ps : List String} (ok : ps.all identOK = true)
    (n : Nat) (enough : (paramTokens ps).length ≤ n) (tail : List Token) :
    (bracket n "{" "}" ident).run (paramTokens ps ++ tail) = .ok (ps, tail) := by
  obtain ⟨ts, _, parse⟩ := printed_params ok
  have base := parse (ts.length + 1) (Nat.le_refl _) []
  rw [List.append_nil] at base
  have eq := (params_sound _ _ _ _ base).2
  rw [List.append_nil] at eq
  rw [← eq] at enough ⊢
  exact parse n enough tail

theorem accepts_profileArgs {ss : List KSort} (ok : ss.all sortNamesOK = true)
    (n : Nat) (enough : (argTokens ss).length ≤ n) (tail : List Token) :
    (bracket n "(" ")" (readSort n)).run (argTokens ss ++ tail) = .ok (ss, tail) := by
  obtain ⟨ts, _, parse⟩ := printed_args ok
  have base := parse (ts.length + 1) (Nat.le_refl _) []
  rw [List.append_nil] at base
  have eq := (args_sound _ _ _ _ base).2
  rw [List.append_nil] at eq
  rw [← eq] at enough ⊢
  exact parse n enough tail

def ProfileOK (d : SymbolDecl) : Prop :=
  symbolOK d.name = true ∧ d.params.all identOK = true ∧
    d.args.all sortNamesOK = true ∧ sortNamesOK d.result = true

def profileTokens (d : SymbolDecl) : List Token :=
  .word d.name :: (paramTokens d.params ++ argTokens d.args ++
    .word ":" :: sortTokens d.result)

/-- This formula makes no statement about the declaration's interpretation. -/
inductive SymbolSyntax : String → List Token → Sentence → Prop where
  | symbol (d : SymbolDecl) (ts : List Token) (good : ProfileOK d)
      (attrs : AttrSyntax ts d.attrs) :
      SymbolSyntax (if d.hooked then "hooked-symbol" else "symbol")
        (profileTokens d ++ ts) (.symbol d)
  | aliasDecl (d : SymbolDecl) (l r : Pat) (lhs rhs ts : List Token)
      (good : ProfileOK d) (regular : d.hooked = false)
      (left : ApplicationSyntax lhs l) (right : PatternSyntax rhs r)
      (attrs : AttrSyntax ts d.attrs) :
      SymbolSyntax "alias" (profileTokens d ++ .word "where" ::
        (lhs ++ .word ":" :: .word "=" :: (rhs ++ ts))) (.aliasDecl d l r)

theorem accepts_header {d : SymbolDecl} (ok : ProfileOK d)
    (n : Nat) (enough : (profileTokens d).length ≤ n)
    (tail : List Token) (endOfSort : SortEnd tail) :
    Header n (profileTokens d ++ tail) tail d := by
  intro k
  obtain ⟨name, params, args, sort⟩ := ok
  simp only [profileTokens, List.length_append, List.length_cons] at enough
  simp only [profileTokens, List.cons_append, List.append_assoc]
  have gotResult := accepts_sort sort n (by omega) tail endOfSort
  have gotArgs := accepts_profileArgs args n (by omega) (.word ":" :: (sortTokens d.result ++ tail))
  have gotParams := accepts_params params n (by omega)
    (argTokens d.args ++ .word ":" :: (sortTokens d.result ++ tail))
  rw [run_after (printed_symbol name _), run_after gotParams, run_after gotArgs,
    run_after (run_expect ":" _), run_after gotResult]

end KoreLean.Parser
