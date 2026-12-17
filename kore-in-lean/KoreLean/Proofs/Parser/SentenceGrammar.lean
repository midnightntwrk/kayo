import KoreLean.Proofs.Parser.Symbol

namespace KoreLean.Parser

inductive SentenceSyntax : List Token → Sentence → Prop where
  | imports (name : String) (ts : List Token) (a : Attrs)
      (key : identOK name = true) (atts : AttrSyntax ts a) :
      SentenceSyntax (.word "import" :: .word name :: ts) (.imports name a)
  | sortDecl (d : SortDecl) (ts : List Token)
      (key : identOK d.name = true) (params : d.params.all identOK = true)
      (atts : AttrSyntax ts d.attrs) :
      SentenceSyntax (.word (if d.hooked then "hooked-sort" else "sort") ::
        .word d.name :: (paramTokens d.params ++ ts)) (.sortDecl d)
  | symbol (tag : String) (ts : List Token) (s : Sentence)
      (decl : SymbolSyntax tag ts s) : SentenceSyntax (.word tag :: ts) s
  | formula (claim : Bool) (f : Formula) (body ts : List Token)
      (params : f.params.all identOK = true)
      (pattern : PatternSyntax body f.body) (atts : AttrSyntax ts f.attrs) :
      SentenceSyntax (.word (if claim then "claim" else "axiom") ::
        (paramTokens f.params ++ (body ++ ts))) (if claim then .claim f else .ax f)

private def sortBody (n : Nat) (hooked : Bool) : P Sentence := do
  let name ← ident
  let params ← bracket n "{" "}" ident
  return .sortDecl ⟨name, params, hooked, ← attrs n⟩

private def formulaBody (n : Nat) (claim : Bool) : P Sentence := do
  let params ← bracket n "{" "}" ident
  let f : Formula := ⟨params, ← readPat n, ← attrs n⟩
  return if claim then .claim f else .ax f

private theorem sort_body_sound {n : Nat} {hooked : Bool} {rest tail : List Token}
    {s : Sentence} (ok : (sortBody n hooked).run rest = .ok (s, tail)) :
    ∃ consumed, SentenceSyntax consumed s ∧
      Token.word (if hooked then "hooked-sort" else "sort") :: rest = consumed ++ tail := by
  rw [sortBody] at ok
  obtain ⟨name, ts, got, after⟩ := bind_ok ok
  obtain ⟨ps, last, params, read⟩ := bind_ok after
  obtain ⟨a, post, atts, done⟩ := bind_ok read
  change (Except.ok (Sentence.sortDecl ⟨name, ps, hooked, a⟩, post) : Except String _) =
    .ok (s, tail) at done
  have pair := Prod.mk.inj (Except.ok.inj done)
  obtain ⟨first, key⟩ := ident_ok got
  obtain ⟨good, eq⟩ := params_sound n _ _ _ params
  obtain ⟨tokens, syntaxA, suffix⟩ := attrs_sound n _ _ _ atts
  rw [← pair.1, ← pair.2, first, eq, suffix]
  refine ⟨_, .sortDecl ⟨name, ps, hooked, a⟩ tokens key good syntaxA, ?_⟩
  rw [List.cons_append, List.cons_append, List.append_assoc]

private theorem formula_body_sound {n : Nat} {claim : Bool} {rest tail : List Token}
    {s : Sentence} (ok : (formulaBody n claim).run rest = .ok (s, tail)) :
    ∃ consumed, SentenceSyntax consumed s ∧
      Token.word (if claim then "claim" else "axiom") :: rest = consumed ++ tail := by
  rw [formulaBody] at ok
  obtain ⟨ps, ts, params, after⟩ := bind_ok ok
  obtain ⟨p, last, got, read⟩ := bind_ok after
  obtain ⟨a, post, atts, done⟩ := bind_ok read
  let f := Formula.mk ps p a
  change (Except.ok ((if claim then Sentence.claim f else .ax f), post) : Except String _) =
    .ok (s, tail) at done
  have pair := Prod.mk.inj (Except.ok.inj done)
  obtain ⟨good, eq⟩ := params_sound n _ _ _ params
  obtain ⟨body, patternOK, first⟩ := readPat_sound n _ _ _ got
  obtain ⟨tokens, syntaxA, suffix⟩ := attrs_sound n _ _ _ atts
  rw [← pair.1, ← pair.2, eq, first, suffix]
  refine ⟨_, .formula claim f body tokens good patternOK syntaxA, ?_⟩
  simp only [f, List.cons_append, List.append_assoc]

private theorem symbol_body_sound {n : Nat} {tag : String} {rest tail : List Token}
    {s : Sentence} (key : tag = "symbol" ∨ tag = "hooked-symbol" ∨ tag = "alias")
    (ok : (readSymbol n tag).run rest = .ok (s, tail)) :
    ∃ consumed, SentenceSyntax consumed s ∧ Token.word tag :: rest = consumed ++ tail := by
  obtain ⟨ts, decl, eq⟩ := symbol_sound n key _ _ _ ok
  exact ⟨_, .symbol tag ts s decl, by rw [eq, List.cons_append]⟩

theorem sentence_sound (n : Nat) : Produces (sentence n) SentenceSyntax := by
  intro ts s tail ok
  rw [sentence, sentenceWith] at ok
  obtain ⟨tag, rest, key, after⟩ := bind_ok ok
  rw [word_ok key]
  split at after <;> subst_vars
  · obtain ⟨name, last, first, read⟩ := bind_ok after
    obtain ⟨a, post, atts, done⟩ := bind_ok read
    change (Except.ok (Sentence.imports name a, post) : Except String _) = .ok (s, tail) at done
    have pair := Prod.mk.inj (Except.ok.inj done)
    obtain ⟨eq, idOK⟩ := ident_ok first
    obtain ⟨tokens, syntaxA, suffix⟩ := attrs_sound n _ _ _ atts
    rw [← pair.1, ← pair.2, eq, suffix]
    exact ⟨_, .imports name tokens a idOK syntaxA, rfl⟩
  · exact sort_body_sound (n := n) (hooked := false) after
  · exact sort_body_sound (n := n) (hooked := true) after
  · exact symbol_body_sound (n := n) (tag := "symbol") (.inl rfl) after
  · exact symbol_body_sound (n := n) (tag := "hooked-symbol") (.inr (.inl rfl)) after
  · exact symbol_body_sound (n := n) (tag := "alias") (.inr (.inr rfl)) after
  · exact formula_body_sound (n := n) (claim := false) after
  · exact formula_body_sound (n := n) (claim := true) after
  · contradiction

theorem SentenceSyntax.first {ts : List Token} {s : Sentence} (ok : SentenceSyntax ts s) :
    ∃ tag rest, ts = .word tag :: rest ∧ tag ≠ "endmodule" := by
  cases ok with
  | imports _ _ _ _ _ => exact ⟨_, _, rfl, by decide⟩
  | sortDecl d _ _ _ _ =>
    refine ⟨_, _, rfl, ?_⟩
    cases d.hooked <;> decide
  | symbol _ _ _ decl =>
    cases decl with
    | symbol d _ _ _ =>
      refine ⟨_, _, rfl, ?_⟩
      cases d.hooked <;> decide
    | aliasDecl _ _ _ _ _ _ _ _ _ _ _ => exact ⟨_, _, rfl, by decide⟩
  | formula claim _ _ _ _ _ _ =>
    refine ⟨_, _, rfl, ?_⟩
    cases claim <;> decide

theorem SentenceSyntax.accepts {ts : List Token} {s : Sentence}
    (ok : SentenceSyntax ts s) (n : Nat) (enough : ts.length ≤ n) (tail : List Token) :
    (sentence n).run (ts ++ tail) = .ok (s, tail) := by
  cases ok with
  | imports name ts a key atts =>
    simp only [List.length_cons] at enough
    change (do return Sentence.imports (← ident) (← attrs n) : P Sentence).run
      (.word name :: (ts ++ tail)) = _
    rw [run_after (run_ident key _), run_after (atts.accepts n (by omega) tail)] <;> rfl
  | sortDecl d ts key params atts =>
    simp only [List.length_cons, List.length_append] at enough
    simp only [List.cons_append, List.append_assoc]
    have step : (sentence n).run
        (.word (if d.hooked then "hooked-sort" else "sort") :: .word d.name ::
          (paramTokens d.params ++ (ts ++ tail))) =
        (sortBody n d.hooked).run (.word d.name :: (paramTokens d.params ++ (ts ++ tail))) := by
      cases d.hooked <;> rfl
    rw [step, sortBody, run_after (run_ident key _),
      run_after (accepts_params params n (by omega) (ts ++ tail)),
      run_after (atts.accepts n (by omega) tail)] <;> rfl
  | symbol tag ts s decl =>
    simp only [List.length_cons] at enough
    have read := decl.accepts n (by omega) tail
    cases decl with
    | symbol d _ _ _ =>
      cases h : d.hooked <;> rw [h] at read <;> exact read
    | aliasDecl _ _ _ _ _ _ _ _ _ _ _ => exact read
  | formula claim f body ts params patternOK atts =>
    simp only [List.length_cons, List.length_append] at enough
    simp only [List.cons_append, List.append_assoc]
    have step : (sentence n).run (.word (if claim then "claim" else "axiom") ::
        (paramTokens f.params ++ (body ++ (ts ++ tail)))) =
        (formulaBody n claim).run (paramTokens f.params ++ (body ++ (ts ++ tail))) := by
      cases claim <;> rfl
    rw [step, formulaBody, run_after (accepts_params params n (by omega) _),
      run_after (patternOK.accepts n (by omega) _ (atts.endSort tail)),
      run_after (atts.accepts n (by omega) tail)] <;> rfl

end KoreLean.Parser
