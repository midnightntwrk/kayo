import KoreLean.Proofs.Parser.Run

namespace KoreLean.Parser

variable {α β : Type} {x : α} {y : β} {ts tail : List Token}

theorem bind_ok {p : P α} {f : α → P β}
    (ok : (p >>= f).run ts = .ok (y, tail)) :
    ∃ x rest, p.run ts = .ok (x, rest) ∧ (f x).run rest = .ok (y, tail) := by
  rw [StateT.run_bind] at ok
  cases got : p.run ts with
  | error reason =>
    rw [got] at ok
    contradiction
  | ok pair =>
    obtain ⟨v, rest⟩ := pair
    rw [got] at ok
    exact ⟨v, rest, rfl, ok⟩

theorem next_ok {t : Token} (ok : nextToken.run ts = .ok (t, tail)) :
    ts = t :: tail := by
  cases ts with
  | nil => contradiction
  | cons x xs =>
    change Except.ok (x, xs) = (Except.ok (t, tail) : Except String _) at ok
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ok)
    rfl

theorem word_ok {s : String} (ok : word.run ts = .ok (s, tail)) :
    ts = .word s :: tail := by
  cases ts with
  | nil => contradiction
  | cons t ts =>
    cases t with
    | literal _ => contradiction
    | word n =>
      rw [run_word] at ok
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ok)
      rfl

theorem ident_ok {s : String} (ok : ident.run ts = .ok (s, tail)) :
    ts = .word s :: tail ∧ identOK s = true := by
  rw [ident] at ok
  obtain ⟨name, rest, got, success⟩ := bind_ok ok
  rw [word_ok got]
  cases allowed : identOK name with
  | false =>
    rw [allowed] at success
    contradiction
  | true =>
    rw [allowed] at success
    change (Except.ok (name, rest) : Except String _) = .ok (s, tail) at success
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj success)
    exact ⟨rfl, allowed⟩

theorem expect_ok {s : String} {u : Unit} (ok : (expect s).run ts = .ok (u, tail)) :
    ts = .word s :: tail := by
  rw [expect] at ok
  obtain ⟨actual, rest, got, success⟩ := bind_ok ok
  rw [word_ok got]
  by_cases eq : actual = s
  · subst actual
    rw [beq_self_eq_true] at success
    change (Except.ok ((), rest) : Except String _) = .ok (u, tail) at success
    rw [(Prod.mk.inj (Except.ok.inj success)).2]
  · rw [beq_eq_false_iff_ne.mpr eq] at success
    contradiction

theorem peek (s : String) (ts : List Token) :
    (atWord s).run ts = .ok (ts.head? == some (.word s), ts) := rfl

theorem peek_eq {s : String} (h : (ts.head? == some (.word s)) = true) :
    ∃ rest, ts = .word s :: rest := by
  cases ts with
  | nil => contradiction
  | cons t ts =>
    cases t with
    | literal _ => contradiction
    | word name =>
      change (name == s) = true at h
      rw [eq_of_beq h]
      exact ⟨ts, rfl⟩

theorem parseAll_ok {p : Nat → P α} {s : String} (ok : parseAll p s = .ok x) :
    ∃ tokens, lex s = .ok tokens ∧ (p (tokens.length+1)).run tokens = .ok (x, []) := by
  unfold parseAll at ok
  cases got : lex s with
  | error reason =>
    rw [got] at ok
    contradiction
  | ok tokens =>
    rw [got] at ok
    change (do
      let (v, rest) ← (p (tokens.length + 1)).run tokens
      unless rest.isEmpty do throw "unexpected trailing tokens"
      return v : Except String α) = .ok x at ok
    cases read : (p (tokens.length + 1)).run tokens with
    | error reason =>
      rw [read] at ok
      contradiction
    | ok pair =>
      obtain ⟨v, rest⟩ := pair
      rw [read] at ok
      cases rest with
      | nil =>
        change (Except.ok v : Except String α) = .ok x at ok
        have same := Except.ok.inj ok
        subst v
        exact ⟨tokens, rfl, read⟩
      | cons _ _ => contradiction

end KoreLean.Parser
