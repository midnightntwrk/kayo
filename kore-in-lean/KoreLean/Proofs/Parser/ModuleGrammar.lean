import KoreLean.Proofs.Parser.SentenceGrammar

namespace KoreLean.Parser

/-- The terminating keyword belongs to the module body. A nonempty
    derivation always has room for the parser's final lookahead. -/
inductive BodySyntax : List Token → List Sentence → Prop where
  | done : BodySyntax [.word "endmodule"] []
  | cons {ts rest : List Token} {s : Sentence} {ss : List Sentence}
      (first : SentenceSyntax ts s) (others : BodySyntax rest ss) :
      BodySyntax (ts ++ rest) (s :: ss)

inductive ModuleSyntax : List Token → KModule → Prop where
  | moduleDecl (name : String) {ts rest : List Token} {ss : List Sentence} {a : Attrs}
      (key : identOK name = true) (body : BodySyntax ts ss) (attrs : AttrSyntax rest a) :
      ModuleSyntax (.word "module" :: .word name :: (ts ++ rest)) ⟨name, ss, a⟩

inductive ModulesSyntax : List Token → List KModule → Prop where
  | nil : ModulesSyntax [] []
  | cons {ts rest : List Token} {m : KModule} {ms : List KModule}
      (first : ModuleSyntax ts m) (others : ModulesSyntax rest ms) :
      ModulesSyntax (ts ++ rest) (m :: ms)

theorem sentences_sound (n : Nat) (acc : List Sentence) (ts : List Token)
    (ss : List Sentence) (tail : List Token)
    (ok : (sentences acc n).run ts = .ok (ss, tail)) :
    ∃ tokens items, BodySyntax tokens items ∧ ts = tokens ++ tail ∧ ss = acc.reverse ++ items := by
  induction n generalizing acc ts with
  | zero =>
    rw [sentences, sentencesWith] at ok
    contradiction
  | succ n ih =>
    rw [sentences, sentencesWith, run_after (peek "endmodule" ts)] at ok
    cases last : (ts.head? == some (.word "endmodule")) with
    | true =>
      obtain ⟨rest, rfl⟩ := peek_eq last
      rw [last] at ok
      change (do expect "endmodule"; return acc.reverse : P (List Sentence)).run
        (.word "endmodule" :: rest) = .ok (ss, tail) at ok
      rw [run_after (run_expect "endmodule" rest)] at ok
      change (Except.ok (acc.reverse, rest) : Except String _) = .ok (ss, tail) at ok
      have pair := Prod.mk.inj (Except.ok.inj ok)
      rw [← pair.1, ← pair.2]
      exact ⟨_, _, .done, rfl, (List.append_nil _).symm⟩
    | false =>
      rw [last] at ok
      change (do
        let s ← sentence n
        sentences (s :: acc) n : P (List Sentence)).run ts = .ok (ss, tail) at ok
      obtain ⟨s, mid, first, rest⟩ := bind_ok ok
      obtain ⟨tokens, one, eq⟩ := sentence_sound n ts s mid first
      obtain ⟨more, items, others, suffix, result⟩ := ih (s :: acc) mid rest
      refine ⟨_, _, .cons one others, ?_, ?_⟩
      · rw [eq, suffix, List.append_assoc]
      · rw [result, List.reverse_cons, List.append_assoc] <;> rfl

theorem BodySyntax.positive {ts : List Token} {ss : List Sentence} (h : BodySyntax ts ss) :
    0 < ts.length := by
  induction h with
  | done => decide
  | cons _ _ ih => rw [List.length_append]; omega

theorem BodySyntax.accepts {ts : List Token} {ss : List Sentence} (h : BodySyntax ts ss)
    (n : Nat) (enough : ts.length ≤ n) (acc : List Sentence) (tail : List Token) :
    (sentences acc n).run (ts ++ tail) = .ok (acc.reverse ++ ss, tail) := by
  induction h generalizing n acc with
  | done =>
    rw [List.append_nil]
    cases n with
    | zero => simp at enough
    | succ n => exact end_module n acc tail
  | @cons ts rest s ss first others ih =>
    obtain ⟨tag, tokens, rfl, different⟩ := first.first
    have positive := others.positive
    rw [List.length_append, List.length_cons] at enough
    cases n with
    | zero => omega
    | succ n =>
      have one := first.accepts n (by rw [List.length_cons]; omega) (rest ++ tail)
      rw [List.cons_append] at one
      rw [List.append_assoc, List.cons_append, sentence_cons different acc one,
        ih n (by omega) (s :: acc)]
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

private def readModuleStep (acc : List KModule) (n : Nat) : P (List KModule) := do
  expect "module"
  let name ← ident
  let ss ← sentences [] n
  let a ← attrs n
  modules (⟨name, ss, a⟩ :: acc) n

theorem modules_sound (n : Nat) (acc : List KModule) (ts : List Token)
    (ms : List KModule) (tail : List Token)
    (ok : (modules acc n).run ts = .ok (ms, tail)) :
    tail = [] ∧ ∃ items, ModulesSyntax ts items ∧ ms = acc.reverse ++ items := by
  induction n generalizing acc ts with
  | zero =>
    rw [modules, modulesWith] at ok
    contradiction
  | succ n ih =>
    cases ts with
    | nil =>
      change (Except.ok (acc.reverse, ([] : List Token)) : Except String _) = .ok (ms, tail) at ok
      have pair := Prod.mk.inj (Except.ok.inj ok)
      exact ⟨pair.2.symm, [], .nil, pair.1.symm.trans (List.append_nil _).symm⟩
    | cons t ts =>
      change (readModuleStep acc n).run (t :: ts) = .ok (ms, tail) at ok
      rw [readModuleStep] at ok
      obtain ⟨_, afterTag, first, step1⟩ := bind_ok ok
      obtain ⟨name, afterName, readName, step2⟩ := bind_ok step1
      obtain ⟨ss, last, readBody, step3⟩ := bind_ok step2
      obtain ⟨a, rest, readAttrs, more⟩ := bind_ok step3
      obtain ⟨eq, key⟩ := ident_ok readName
      obtain ⟨body, items, syntaxB, eqB, result⟩ := sentences_sound n [] _ _ _ readBody
      change ss = items at result
      subst items
      obtain ⟨ats, syntaxA, eqA⟩ := attrs_sound n _ _ _ readAttrs
      obtain ⟨empty, remain, others, answer⟩ := ih (KModule.mk name ss a :: acc) rest more
      rw [expect_ok first, eq, eqB, eqA]
      refine ⟨empty, ⟨name, ss, a⟩ :: remain, ?_, ?_⟩
      · have one := ModuleSyntax.moduleDecl name key syntaxB syntaxA
        simpa only [List.cons_append, List.append_assoc] using ModulesSyntax.cons one others
      · rw [answer, List.reverse_cons, List.append_assoc] <;> rfl

theorem ModulesSyntax.accepts {ts : List Token} {ms : List KModule} (h : ModulesSyntax ts ms)
    (n : Nat) (enough : ts.length < n) (acc : List KModule) :
    (modules acc n).run ts = .ok (acc.reverse ++ ms, []) := by
  induction h generalizing n acc with
  | nil =>
    rw [List.append_nil]
    cases n with
    | zero => omega
    | succ n => rfl
  | @cons ts rest m ms first others ih =>
    cases first with
    | @moduleDecl name body ats ss a key valid att =>
      simp only [List.length_append, List.length_cons] at enough
      cases n with
      | zero => omega
      | succ n =>
        have sentencesOK := valid.accepts n (by omega) [] (ats ++ rest)
        have attrsOK := att.accepts n (by omega) rest
        simp only [List.reverse_nil, List.nil_append] at sentencesOK
        simp only [List.cons_append, List.append_assoc]
        change (readModuleStep acc n).run
          (.word "module" :: .word name :: (body ++ (ats ++ rest))) = _
        rw [readModuleStep, run_after (run_expect "module" _), run_after (run_ident key _),
          run_after sentencesOK, run_after attrsOK, ih n (by omega)]
        simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

end KoreLean.Parser
