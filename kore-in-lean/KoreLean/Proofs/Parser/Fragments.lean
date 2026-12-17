import KoreLean.Proofs.Parser.Separated

/-! A pattern may have several spellings, for example a binary chain
written with associative sugar. Keep each child's actual tokens. -/

namespace KoreLean.Parser

structure Fragment (α : Type) where
  tokens : List Token
  value : α

def Produces {α : Type} (p : P α) (syntaxOf : List Token → α → Prop) : Prop :=
  ∀ ts x rest, p.run ts = .ok (x, rest) →
    ∃ consumed, syntaxOf consumed x ∧ ts = consumed ++ rest

variable {α : Type} {p : P α} {R : List Token → α → Prop} {r : String}

private theorem produces_items (item : Produces p R) (k : Nat) (acc : List α)
    (ts : List Token) (xs : List α) (tail : List Token)
    (ok : (more p r acc k).run ts = .ok (xs, tail)) :
    ∃ (a : Fragment α) (as' : List (Fragment α)),
      xs = acc.reverse ++ (a :: as').map Fragment.value ∧
      (∀ v ∈ a :: as', R v.tokens v.value) ∧
      ts = separated ((a :: as').map Fragment.tokens) ++ .word r :: tail := by
  induction k generalizing acc ts with
  | zero =>
    rw [more] at ok
    contradiction
  | succ k ih =>
    rw [more] at ok
    obtain ⟨y, rest, first, after⟩ := bind_ok ok
    obtain ⟨head, good, eq⟩ := item ts y rest first
    rw [run_after (peek r rest)] at after
    cases last : (rest.head? == some (.word r)) with
    | true =>
      obtain ⟨finalTail, rfl⟩ := peek_eq last
      rw [last] at after
      change (do expect r; return (y :: acc).reverse : P (List α)).run
        (.word r :: finalTail) = .ok (xs, tail) at after
      rw [run_after (run_expect r finalTail)] at after
      change (Except.ok ((y :: acc).reverse, finalTail) : Except String _) = .ok (xs, tail)
        at after
      obtain ⟨result, same⟩ := Prod.mk.inj (Except.ok.inj after)
      subst finalTail
      refine ⟨⟨head,y⟩, [], ?_, List.forall_mem_singleton.mpr good, eq⟩
      rw [← result, List.reverse_cons] <;> rfl
    | false =>
      rw [last] at after
      change (do expect ","; more p r (y :: acc) k : P (List α)).run rest =
        .ok (xs, tail) at after
      obtain ⟨u, post, comma, read⟩ := bind_ok after
      obtain ⟨z, zs, result, valid, parsed⟩ := ih (y :: acc) post read
      refine ⟨⟨head,y⟩, z :: zs, ?_, List.forall_mem_cons.mpr ⟨good, valid⟩, ?_⟩
      · rw [result, List.reverse_cons, List.append_assoc] <;> rfl
      · rw [eq, expect_ok comma, parsed]
        let next := separated ((z :: zs).map Fragment.tokens)
        change head ++ .word "," :: (next ++ .word r :: tail) =
          (head ++ .word "," :: next) ++ .word r :: tail
        rw [List.append_assoc, List.cons_append]

theorem Produces.bracket (item : Produces p R)
    (k : Nat) (l r : String) {ts tail : List Token} {xs : List α}
    (ok : (Parser.bracket k l r p).run ts = .ok (xs, tail)) :
    ∃ parts : List (Fragment α), xs = parts.map Fragment.value ∧
      (∀ v ∈ parts, R v.tokens v.value) ∧
      ts = wrapped l r (parts.map Fragment.tokens) ++ tail := by
  rw [Parser.bracket] at ok
  obtain ⟨u, rest, left, after⟩ := bind_ok ok
  rw [run_after (peek r rest)] at after
  cases empty : (rest.head? == some (.word r)) with
  | true =>
    rw [empty] at after
    change (do expect r; return [] : P (List α)).run rest = .ok (xs, tail) at after
    obtain ⟨_, post, right, result⟩ := bind_ok after
    change (Except.ok (([] : List α), post) : Except String _) = .ok (xs, tail) at result
    have pair := Prod.mk.inj (Except.ok.inj result)
    rw [← pair.1, ← pair.2, expect_ok left, expect_ok right]
    exact ⟨[], rfl, fun _ h => False.elim (List.not_mem_nil h), rfl⟩
  | false =>
    rw [empty] at after
    change (more p r [] k).run rest = .ok (xs, tail) at after
    obtain ⟨v, vs, result, good, consumed⟩ := produces_items item k [] rest xs tail after
    refine ⟨v :: vs, result, good, ?_⟩
    rw [expect_ok left, consumed, wrapped, List.cons_append, List.append_assoc] <;> rfl

theorem Recognizes.bracket {valid : α → Prop} {tokens : α → List Token}
    (item : Recognizes p valid tokens) (k : Nat) (l r : String) :
    Recognizes (Parser.bracket k l r p) (fun xs => ∀ x ∈ xs, valid x)
      (fun xs => wrapped l r (xs.map tokens)) := by
  have invert : Produces p (fun ts a => valid a ∧ ts = tokens a) := by
    intro ts a rest parse
    obtain ⟨good, consumed⟩ := item ts a rest parse
    exact ⟨tokens a, ⟨good, rfl⟩, consumed⟩
  intro ts xs tail ok
  obtain ⟨parts, rfl, validParts, eq⟩ := invert.bracket k l r ok
  constructor
  · intro x hx
    obtain ⟨part, hp, rfl⟩ := List.mem_map.mp hx
    exact (validParts part hp).1
  · have same : parts.map Fragment.tokens = (parts.map Fragment.value).map tokens := by
      rw [List.map_map]
      exact List.map_congr_left (fun v hv => (validParts v hv).2)
    rw [eq, same]

end KoreLean.Parser
