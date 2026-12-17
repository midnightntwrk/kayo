import KoreLean.Proofs.Parser.Profile

namespace KoreLean.Parser

theorem symbol_sound (n : Nat) {tag : String}
    (keyword : tag = "symbol" ∨ tag = "hooked-symbol" ∨ tag = "alias") :
    Produces (readSymbol n tag) (SymbolSyntax tag) := by
  intro ts sentence tail ok
  rw [readSymbol, readSymbolWith] at ok
  obtain ⟨name, afterName, key, step1⟩ := bind_ok ok
  obtain ⟨params, afterParams, paramsOK, step2⟩ := bind_ok step1
  obtain ⟨args, afterArgs, argsOK, step3⟩ := bind_ok step2
  obtain ⟨_, afterColon, colon, step4⟩ := bind_ok step3
  obtain ⟨out, rest, sortOK, step5⟩ := bind_ok step4
  obtain ⟨nameEq, validName⟩ := symbol_ok key
  obtain ⟨validParams, paramsEq⟩ := params_sound n _ _ _ paramsOK
  obtain ⟨validArgs, argsEq⟩ := args_sound n _ _ _ argsOK
  obtain ⟨validSort, resultEq⟩ := readSort_sound n _ _ _ sortOK
  have prefixOK : ∀ hooked attrs, ProfileOK ⟨name, params, args, out, hooked, attrs⟩ :=
    fun _ _ => ⟨validName, validParams, validArgs, validSort⟩
  rw [nameEq, paramsEq, argsEq, expect_ok colon, resultEq]
  by_cases aliasTag : tag = "alias"
  · subst tag
    change (do
      expect "where"
      let lhs ← applicationPattern n "kk:t419-alias-sentence"
      expect ":"
      expect "="
      let rhs ← readPat n
      return Sentence.aliasDecl ⟨name, params, args, out, false, ← attrs n⟩ lhs rhs
      : P Sentence).run rest = .ok (sentence, tail) at step5
    obtain ⟨_, leftStart, whereOK, more1⟩ := bind_ok step5
    obtain ⟨l, beforeAssign, leftOK, more2⟩ := bind_ok more1
    obtain ⟨_, beforeEq, colonOK, more3⟩ := bind_ok more2
    obtain ⟨_, rightStart, equalOK, more4⟩ := bind_ok more3
    obtain ⟨r, attrsStart, rightOK, more5⟩ := bind_ok more4
    obtain ⟨a, post, attsOK, done⟩ := bind_ok more5
    change (Except.ok (Sentence.aliasDecl ⟨name, params, args, out, false, a⟩ l r, post) :
        Except String _) = .ok (sentence, tail) at done
    have pair := Prod.mk.inj (Except.ok.inj done)
    obtain ⟨lhs, gl, eql⟩ := applicationPattern_sound n _ _ _ _ leftOK
    obtain ⟨rhs, gr, eqr⟩ := readPat_sound n _ _ _ rightOK
    obtain ⟨ats, ga, eqa⟩ := attrs_sound n _ _ _ attsOK
    rw [← pair.1, ← pair.2, expect_ok whereOK, eql, expect_ok colonOK, expect_ok equalOK,
      eqr, eqa]
    refine ⟨_, .aliasDecl _ l r lhs rhs ats (prefixOK false a) rfl gl gr ga, ?_⟩
    simp only [profileTokens, List.cons_append, List.append_assoc]
  · rw [beq_eq_false_iff_ne.mpr aliasTag] at step5
    change (do
      return Sentence.symbol ⟨name, params, args, out, tag == "hooked-symbol", ← attrs n⟩
      : P Sentence).run rest = .ok (sentence, tail) at step5
    obtain ⟨a, post, attsOK, done⟩ := bind_ok step5
    change (Except.ok (Sentence.symbol ⟨name, params, args, out, tag == "hooked-symbol", a⟩,
        post) : Except String _) = .ok (sentence, tail) at done
    have pair := Prod.mk.inj (Except.ok.inj done)
    obtain ⟨ats, ga, eqa⟩ := attrs_sound n _ _ _ attsOK
    rw [← pair.1, ← pair.2, eqa]
    rcases keyword with rfl | rfl | rfl
    · refine ⟨_, .symbol _ ats (prefixOK false a) ga, ?_⟩
      simp only [profileTokens, List.cons_append, List.append_assoc]
    · refine ⟨_, .symbol _ ats (prefixOK true a) ga, ?_⟩
      simp only [profileTokens, List.cons_append, List.append_assoc]
    · contradiction

theorem SymbolSyntax.accepts {tag : String} {ts : List Token} {s : Sentence}
    (ok : SymbolSyntax tag ts s) (n : Nat) (enough : ts.length ≤ n) (tail : List Token) :
    (readSymbol n tag).run (ts ++ tail) = .ok (s, tail) := by
  cases ok with
  | symbol d ts good attrsOK =>
    rw [List.length_append] at enough
    have header := accepts_header good n (by omega) (ts ++ tail) (attrsOK.endSort tail)
    have atts := attrsOK.accepts n (by omega) tail
    rw [List.append_assoc, run_readSymbol header]
    cases hd : d.hooked with
    | true =>
      change (do return Sentence.symbol ⟨d.name, d.params, d.args, d.result, true, ← attrs n⟩ :
        P Sentence).run (ts ++ tail) = _
      rw [run_after atts, ← hd] <;> rfl
    | false =>
      change (do return Sentence.symbol ⟨d.name, d.params, d.args, d.result, false, ← attrs n⟩ :
        P Sentence).run (ts ++ tail) = _
      rw [run_after atts, ← hd] <;> rfl
  | aliasDecl d l r lhs rhs ts good regular left right attrsOK =>
    simp only [List.length_append, List.length_cons] at enough
    let body := Token.word "where" :: (lhs ++ .word ":" :: .word "=" :: (rhs ++ (ts ++ tail)))
    have header := accepts_header good n (by omega) body rfl
    have leftOK := left.accepts "kk:t419-alias-sentence" n (by omega)
      (.word ":" :: .word "=" :: (rhs ++ (ts ++ tail)))
    have rightOK := right.accepts n (by omega) (ts ++ tail) (attrsOK.endSort tail)
    have atts := attrsOK.accepts n (by omega) tail
    simp only [List.append_assoc, List.cons_append]
    rw [run_readSymbol header]
    change (do
      expect "where"
      let x ← applicationPattern n "kk:t419-alias-sentence"
      expect ":"
      expect "="
      let y ← readPat n
      return Sentence.aliasDecl ⟨d.name, d.params, d.args, d.result, false, ← attrs n⟩ x y
      : P Sentence).run body = _
    unfold body
    rw [run_after (run_expect "where" _), run_after leftOK, run_after (run_expect ":" _),
      run_after (run_expect "=" _), run_after rightOK, run_after atts, ← regular] <;> rfl

end KoreLean.Parser
