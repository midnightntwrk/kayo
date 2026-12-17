import KoreLean.Proofs.Parser.PlainDefinition

namespace KoreLean.Parser.Surface

theorem read_ok {α β : Type} {p : Except String α} {f : α → Except String β} {x : β}
    (ok : (p >>= f) = .ok x) : ∃ y, p = .ok y ∧ f y = .ok x := by
  cases p with
  | error _ => contradiction
  | ok y => exact ⟨y, rfl, ok⟩

theorem Agrees.parseTokens {α : Type} {p q : Nat → P α} (same : ∀ n, Agrees (p n) (q n))
    {ts : List Token} (plain : Plain ts) {x : α}
    (ok : Parser.parseTokens p ts = .ok x) :
    Parser.parseTokens q ts = .ok x := by
  unfold Parser.parseTokens at ok ⊢
  obtain ⟨pair, got, done⟩ := read_ok ok
  obtain ⟨value, tail⟩ := pair
  rw [(same _ _ _ _ plain got).1]
  exact done

/-- The optimized reader shares both the lexer and, on streams without
    either keyword, the full parse. Its projections still satisfy the
    two independent parser specifications. -/
theorem views_ok {α : Type} {p q : Nat → P α} (same : ∀ n, Agrees (p n) (q n))
    {text : String} {v : Views α} (ok : views p q text = .ok v) :
    parseAll q text = .ok v.written ∧ parseAll p text = v.normalized := by
  unfold views at ok
  obtain ⟨ts, scanned, after⟩ := read_ok ok
  unfold parseAll
  rw [scanned]
  change parseTokens q ts = .ok v.written ∧ parseTokens p ts = v.normalized
  cases assoc : ts.any isAssoc with
  | true =>
    rw [assoc] at after
    obtain ⟨y, parsed, done⟩ := read_ok (p := parseTokens q ts) after
    change (Except.ok (Views.mk y (parseTokens p ts)) : Except String _) = .ok v at done
    rw [← Except.ok.inj done]
    exact ⟨parsed, rfl⟩
  | false =>
    rw [assoc] at after
    obtain ⟨y, parsed, done⟩ := read_ok (p := parseTokens p ts) after
    change (Except.ok (Views.mk y (.ok y)) : Except String _) = .ok v at done
    rw [← Except.ok.inj done]
    have plain : Plain ts := fun t ht => Bool.eq_false_iff.mpr (List.any_eq_false.mp assoc t ht)
    exact ⟨Agrees.parseTokens same plain parsed, parsed⟩

theorem definitionViews_ok {text : String} {v : Views Definition}
    (ok : definitionViews text = .ok v) :
    readDefinition text = .ok v.written ∧ definition text = v.normalized :=
  views_ok Agrees.definition ok

theorem startViews_ok {text : String} {v : Views Pat}
    (ok : startViews text = .ok v) :
    readStart text = .ok v.written ∧ pattern text = v.normalized :=
  views_ok Agrees.pattern ok

end KoreLean.Parser.Surface
