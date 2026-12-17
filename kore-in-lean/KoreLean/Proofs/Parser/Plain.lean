import KoreLean.Parser.Surface
import KoreLean.Proofs.Parser.DefinitionGrammar

namespace KoreLean.Parser.Surface

/-- A local invariant of streams, including the unconsumed suffix. -/
def Plain (ts : List Token) : Prop := ∀ t ∈ ts, isAssoc t = false

variable {α β : Type} {p q : P α} {ts tail : List Token}

/-- One-way simulation suffices for sharing. The normal parser supplies
    the result. Every success must be a success of the retained reader
    with the same value and the same remaining tokens. -/
def Agrees (p q : P α) : Prop :=
  ∀ input value rest, Plain input → p.run input = .ok (value, rest) →
    q.run input = .ok (value, rest) ∧ Plain rest

namespace Agrees

theorem bind {f g : α → P β} (first : Agrees p q)
    (thenRead : ∀ x, Agrees (f x) (g x)) : Agrees (p >>= f) (q >>= g) := by
  intro input y rest plain ok
  obtain ⟨x, middle, got, after⟩ := bind_ok ok
  obtain ⟨same, suffix⟩ := first _ _ _ plain got
  rw [run_after same]
  exact thenRead x _ _ _ suffix after

theorem returns (x : α) : Agrees (pure x) (pure x) := by
  intro input y rest plain ok
  change (Except.ok (x, input) : Except String _) = .ok (y, rest) at ok
  exact ⟨ok, (Prod.mk.inj (Except.ok.inj ok)).2 ▸ plain⟩

theorem rejects (e : String) : Agrees (throw e : P α) (throw e) := by
  intro input y rest plain ok
  contradiction

theorem unchanged (p : P α)
    (same : ∀ input x rest, p.run input = .ok (x, rest) → input = rest) : Agrees p p := by
  intro input x rest plain ok
  exact ⟨ok, same input x rest ok ▸ plain⟩

theorem getTokens : Agrees (get : P (List Token)) get := by
  apply unchanged
  intro input x rest ok
  change (Except.ok (input, input) : Except String _) = .ok (x, rest) at ok
  exact (Prod.mk.inj (Except.ok.inj ok)).2

theorem look (s : String) : Agrees (atWord s) (atWord s) := by
  apply unchanged
  intro input x rest ok
  rw [peek] at ok
  exact (Prod.mk.inj (Except.ok.inj ok)).2

theorem consumes (p : P α)
    (shorter : ∀ input x rest, p.run input = .ok (x, rest) → ∃ pre, input = pre ++ rest) :
    Agrees p p := by
  intro input x rest plain ok
  obtain ⟨pre, eq⟩ := shorter input x rest ok
  rw [eq] at plain
  exact ⟨ok, fun t h => plain t (List.mem_append_right _ h)⟩

theorem produces {R : List Token → α → Prop} (h : Produces p R) : Agrees p p := by
  apply consumes
  intro input x rest ok
  obtain ⟨pre, _, eq⟩ := h input x rest ok
  exact ⟨_, eq⟩

theorem wants (s : String) : Agrees (expect s) (expect s) :=
  consumes _ fun _ _ _ ok => ⟨[.word s], expect_ok ok⟩

theorem identifier : Agrees ident ident :=
  consumes _ fun _ x _ ok => ⟨[.word x], (ident_ok ok).1⟩

theorem symbolName : Agrees symbol symbol :=
  consumes _ fun _ x _ ok => ⟨[.word x], (symbol_ok ok).1⟩

theorem tag : Agrees word word :=
  consumes _ fun _ x _ ok => ⟨[.word x], word_ok ok⟩

theorem sort (n : Nat) : Agrees (readSort n) (readSort n) :=
  consumes _ fun input x rest ok => ⟨sortTokens x, (readSort_sound n input x rest ok).2⟩

theorem afterToken {f g : Token → P β}
    (thenRead : ∀ t, isAssoc t = false → Agrees (f t) (g t)) :
    Agrees (nextToken >>= f) (nextToken >>= g) := by
  intro input y rest plain ok
  obtain ⟨t, middle, got, after⟩ := bind_ok ok
  rw [next_ok got] at plain
  rw [run_after got]
  exact thenRead t (plain t (.head _)) _ _ _ (fun v h => plain v (.tail _ h)) after

theorem items (item : Agrees p q) (r : String) (acc : List α) (n : Nat) :
    Agrees (more p r acc n) (more q r acc n) := by
  induction n generalizing acc with
  | zero => exact rejects _
  | succ n ih =>
    unfold more
    apply item.bind
    intro x
    apply (look r).bind
    intro last
    cases last with
    | true =>
      apply (wants r).bind
      intro _
      exact returns _
    | false =>
      apply (wants ",").bind
      intro _
      exact ih (x :: acc)

theorem group (item : Agrees p q) (n : Nat) (l r : String) :
    Agrees (bracket n l r p) (bracket n l r q) := by
  unfold bracket
  apply (wants l).bind
  intro _
  apply (look r).bind
  intro empty
  cases empty with
  | true =>
    apply (wants r).bind
    intro _
    exact returns _
  | false => exact item.items r [] n

end Agrees
end KoreLean.Parser.Surface
